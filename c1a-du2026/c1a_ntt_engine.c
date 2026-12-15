/*
 * Clean-room zero-float C99 3-prime 59-bit NTT + 192-bit Garner CRT + 4th-prime check
 * + exact conservation law (sum c_k == S^2) + direct O(N) re-summation + SHA-256 digest
 * of all 2N-1 exact 192-bit autoconvolution coefficients.
 * Zero external libraries; optional OpenMP parallelism.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef unsigned __int128 u128;

typedef struct {
    uint64_t w[4]; /* little-endian 256-bit unsigned integer */
} u256;

static inline u256 u256_zero(void) {
    u256 r = {{0, 0, 0, 0}};
    return r;
}

static inline u256 u256_from_u128(u128 v) {
    u256 r;
    r.w[0] = (uint64_t)v;
    r.w[1] = (uint64_t)(v >> 64);
    r.w[2] = 0;
    r.w[3] = 0;
    return r;
}

static inline u256 u256_add(u256 a, u256 b) {
    u256 r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.w[i] + b.w[i] + carry;
        r.w[i] = (uint64_t)s;
        carry = s >> 64;
    }
    return r;
}

static inline u256 u256_add_u128(u256 a, u128 b) {
    return u256_add(a, u256_from_u128(b));
}

static inline u256 u256_mul_u128_u64(u128 a, uint64_t b) {
    u128 lo = (u128)(uint64_t)a * b;
    u128 hi = (u128)(uint64_t)(a >> 64) * b;
    u256 r;
    r.w[0] = (uint64_t)lo;
    u128 mid = (lo >> 64) + (uint64_t)hi;
    r.w[1] = (uint64_t)mid;
    u128 top = (mid >> 64) + (hi >> 64);
    r.w[2] = (uint64_t)top;
    r.w[3] = (uint64_t)(top >> 64);
    return r;
}

static inline u256 u256_mul_u128_u128(u128 a, u128 b) {
    u256 p0 = u256_mul_u128_u64(a, (uint64_t)b);
    u256 p1 = u256_mul_u128_u64(a, (uint64_t)(b >> 64));
    u256 p1s = {{0, p1.w[0], p1.w[1], p1.w[2]}};
    return u256_add(p0, p1s);
}

static inline int u256_cmp(u256 a, u256 b) {
    for (int i = 3; i >= 0; i--) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

static void u256_to_dec(u256 v, char *buf, size_t bufsz) {
    char tmp[100];
    int len = 0;
    while (v.w[0] || v.w[1] || v.w[2] || v.w[3]) {
        u128 rem = 0;
        for (int i = 3; i >= 0; i--) {
            u128 cur = (rem << 64) | v.w[i];
            v.w[i] = (uint64_t)(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        }
        uint64_t chunk = (uint64_t)rem;
        int more = (v.w[0] || v.w[1] || v.w[2] || v.w[3]);
        for (int d = 0; d < 9; d++) {
            tmp[len++] = (char)('0' + (chunk % 10));
            chunk /= 10;
            if (!more && chunk == 0) break;
        }
    }
    if (len == 0) tmp[len++] = '0';
    if ((size_t)(len + 1) > bufsz) { buf[0] = 0; return; }
    for (int i = 0; i < len; i++) buf[i] = tmp[len - 1 - i];
    buf[len] = 0;
}

/* Minimal FIPS 180-4 SHA-256 */
typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    size_t datalen;
} sha256_ctx;

static const uint32_t SHA_K[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static void sha256_transform(sha256_ctx *ctx, const uint8_t d[64]) {
    uint32_t m[64];
    for (int i = 0; i < 16; i++) {
        m[i] = ((uint32_t)d[4*i] << 24) | ((uint32_t)d[4*i+1] << 16) | ((uint32_t)d[4*i+2] << 8) | d[4*i+3];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(m[i-15], 7) ^ rotr32(m[i-15], 18) ^ (m[i-15] >> 3);
        uint32_t s1 = rotr32(m[i-2], 17) ^ rotr32(m[i-2], 19) ^ (m[i-2] >> 10);
        m[i] = m[i-16] + s0 + m[i-7] + s1;
    }
    uint32_t a=ctx->state[0], b=ctx->state[1], c=ctx->state[2], dd=ctx->state[3];
    uint32_t e=ctx->state[4], f=ctx->state[5], g=ctx->state[6], h=ctx->state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA_K[i] + m[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = dd + t1;
        dd = c; c = b; b = a; a = t1 + t2;
    }
    ctx->state[0]+=a; ctx->state[1]+=b; ctx->state[2]+=c; ctx->state[3]+=dd;
    ctx->state[4]+=e; ctx->state[5]+=f; ctx->state[6]+=g; ctx->state[7]+=h;
}

static void sha256_init(sha256_ctx *ctx) {
    ctx->datalen = 0; ctx->bitlen = 0;
    ctx->state[0]=0x6a09e667u; ctx->state[1]=0xbb67ae85u; ctx->state[2]=0x3c6ef372u; ctx->state[3]=0xa54ff53au;
    ctx->state[4]=0x510e527fu; ctx->state[5]=0x9b05688cu; ctx->state[6]=0x1f83d9abu; ctx->state[7]=0x5be0cd19u;
}

static void sha256_update(sha256_ctx *ctx, const uint8_t *in, size_t len) {
    for (size_t i = 0; i < len; i++) {
        ctx->data[ctx->datalen++] = in[i];
        if (ctx->datalen == 64) {
            sha256_transform(ctx, ctx->data);
            ctx->bitlen += 512;
            ctx->datalen = 0;
        }
    }
}

static void sha256_final_hex(sha256_ctx *ctx, char hex[65]) {
    size_t i = ctx->datalen;
    ctx->bitlen += (uint64_t)ctx->datalen * 8;
    ctx->data[i++] = 0x80;
    if (i > 56) {
        while (i < 64) ctx->data[i++] = 0;
        sha256_transform(ctx, ctx->data);
        i = 0;
    }
    while (i < 56) ctx->data[i++] = 0;
    for (int j = 0; j < 8; j++) ctx->data[56 + j] = (uint8_t)(ctx->bitlen >> (56 - 8*j));
    sha256_transform(ctx, ctx->data);
    static const char *H = "0123456789abcdef";
    for (int j = 0; j < 8; j++) {
        for (int k = 0; k < 4; k++) {
            uint8_t b = (uint8_t)(ctx->state[j] >> (24 - 8*k));
            hex[2*(4*j+k)] = H[b >> 4];
            hex[2*(4*j+k)+1] = H[b & 15];
        }
    }
    hex[64] = 0;
}

/* Modular arithmetic */
static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t p) {
    return (uint64_t)(((u128)a * b) % p);
}

static uint64_t pow_mod(uint64_t base, uint64_t exp, uint64_t p) {
    uint64_t res = 1 % p;
    base %= p;
    while (exp > 0) {
        if (exp & 1) res = mul_mod(res, base, p);
        base = mul_mod(base, base, p);
        exp >>= 1;
    }
    return res;
}

/* Deterministic 12-base Miller-Rabin for all uint64_t */
static int is_prime_u64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t bases[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) {
        if (n == bases[i]) return 1;
        if (n % bases[i] == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t x = pow_mod(bases[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mul_mod(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

static int verify_prim_root(uint64_t p, uint64_t g, size_t L) {
    if (!is_prime_u64(p)) return 0;
    if ((p - 1) % L != 0) return 0;
    if (pow_mod(g, p - 1, p) != 1) return 0;
    uint64_t phi = p - 1;
    uint64_t rem = phi;
    uint64_t facs[64];
    int nfac = 0;
    if ((rem & 1) == 0) {
        facs[nfac++] = 2;
        while ((rem & 1) == 0) rem >>= 1;
    }
    for (uint64_t d = 3; d * d <= rem; d += 2) {
        if (rem % d == 0) {
            facs[nfac++] = d;
            while (rem % d == 0) rem /= d;
        }
    }
    if (rem > 1) facs[nfac++] = rem;
    for (int i = 0; i < nfac; i++) {
        if (pow_mod(g, phi / facs[i], p) == 1) return 0;
    }
    return 1;
}

static void ntt_inplace(uint64_t *a, size_t L, int logL, uint64_t p, uint64_t g, int invert) {
    /* Bit-reversal permutation */
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < L; i++) {
        size_t rev = 0, x = i;
        for (int b = 0; b < logL; b++) {
            rev = (rev << 1) | (x & 1);
            x >>= 1;
        }
        if (i < rev) {
            uint64_t t = a[i];
            a[i] = a[rev];
            a[rev] = t;
        }
    }
    /* Root of unity of order L */
    uint64_t w_L = pow_mod(g, (p - 1) / L, p);
    if (invert) w_L = pow_mod(w_L, p - 2, p);

    /* Flat twiddle table of size L/2: tw[j] = w_L^j */
    size_t halfL = L >> 1;
    uint64_t *tw = (uint64_t *)malloc(halfL * sizeof(uint64_t));
    if (!tw) { fprintf(stderr, "OOM tw\n"); exit(2); }
    /* Compute tw in parallel blocks of 4096 */
    size_t blk = 4096;
    if (blk > halfL) blk = halfL;
    size_t nblk = (halfL + blk - 1) / blk;
    #pragma omp parallel for schedule(static)
    for (size_t b = 0; b < nblk; b++) {
        size_t start = b * blk;
        size_t end = start + blk;
        if (end > halfL) end = halfL;
        uint64_t cur = pow_mod(w_L, start, p);
        for (size_t j = start; j < end; j++) {
            tw[j] = cur;
            cur = mul_mod(cur, w_L, p);
        }
    }

    for (int s = 0; s < logL; s++) {
        size_t half = (size_t)1 << s;
        size_t mask = half - 1;
        int tw_shift = logL - 1 - s;
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < halfL; idx++) {
            size_t j = idx & mask;
            size_t block = idx >> s;
            size_t u_idx = (block << (s + 1)) + j;
            size_t v_idx = u_idx + half;
            uint64_t u = a[u_idx];
            uint64_t v = mul_mod(a[v_idx], tw[j << tw_shift], p);
            uint64_t sum = u + v;
            if (sum >= p) sum -= p;
            uint64_t diff = (u >= v) ? (u - v) : (u + p - v);
            a[u_idx] = sum;
            a[v_idx] = diff;
        }
    }
    free(tw);

    if (invert) {
        uint64_t invL = pow_mod(L, p - 2, p);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < L; i++) {
            a[i] = mul_mod(a[i], invL, p);
        }
    }
}

/* Direct O(N) exact schoolbook summation for a single lag k */
static u256 direct_lag(const uint64_t *w, size_t N, size_t k) {
    size_t i_lo = (k >= N) ? (k - N + 1) : 0;
    size_t i_hi = (k < N - 1) ? k : (N - 1);
    u256 acc = u256_zero();
    for (size_t i = i_lo; i <= i_hi; i++) {
        u128 prod = (u128)w[i] * w[k - i];
        acc = u256_add_u128(acc, prod);
    }
    return acc;
}

static int run_verification(const uint64_t *w, size_t N, int verbose_json, char out_sha[65], u256 *out_max, size_t *out_lag) {
    if (N == 0 || (N & (N - 1)) != 0) {
        fprintf(stderr, "ERROR: N must be power of 2\n");
        return 1;
    }
    size_t L = N << 1;
    int logL = 0;
    for (size_t t = L; t > 1; t >>= 1) logL++;

    /* Fresh 59-bit NTT primes with 2^24 | (p-1) */
    const uint64_t P[4] = {
        576460752118874113ULL, /* 34359738357 * 2^24 + 1, g=11 */
        576460752034988033ULL, /* 34359738352 * 2^24 + 1, g=3  */
        576460751716220929ULL, /* 34359738333 * 2^24 + 1, g=7  */
        576460751665889281ULL  /* 34359738330 * 2^24 + 1, g=19 (4th check prime) */
    };
    const uint64_t G[4] = {11, 3, 7, 19};

    for (int m = 0; m < 4; m++) {
        if (!verify_prim_root(P[m], G[m], L)) {
            fprintf(stderr, "ERROR: prime/root check failed for P[%d]\n", m);
            return 2;
        }
    }

    /* Basic height stats */
    u128 S = 0;
    uint64_t max_w = 0;
    size_t zeros = 0;
    for (size_t i = 0; i < N; i++) {
        S += w[i];
        if (w[i] > max_w) max_w = w[i];
        if (w[i] == 0) zeros++;
    }
    if (S == 0) { fprintf(stderr, "ERROR: zero mass\n"); return 3; }

    u256 S2 = u256_mul_u128_u128(S, S);
    /* Verify dynamic range: S^2 < P[0] * P[1] * P[2] */
    u128 p01 = (u128)P[0] * P[1];
    u256 p012 = u256_mul_u128_u64(p01, P[2]);
    if (u256_cmp(S2, p012) >= 0) {
        fprintf(stderr, "ERROR: S^2 >= P0*P1*P2 dynamic range overflow\n");
        return 4;
    }

    uint64_t *res[4];
    for (int m = 0; m < 4; m++) {
        res[m] = (uint64_t *)calloc(L, sizeof(uint64_t));
        if (!res[m]) { fprintf(stderr, "OOM res\n"); return 5; }
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < N; i++) {
            res[m][i] = w[i] % P[m];
        }
        ntt_inplace(res[m], L, logL, P[m], G[m], 0);
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < L; i++) {
            res[m][i] = mul_mod(res[m][i], res[m][i], P[m]);
        }
        ntt_inplace(res[m], L, logL, P[m], G[m], 1);
    }

    /* Garner CRT constants */
    uint64_t inv_p0_p1 = pow_mod(P[0] % P[1], P[1] - 2, P[1]);
    uint64_t p01_mod_p2 = (uint64_t)(p01 % P[2]);
    uint64_t inv_p01_p2 = pow_mod(p01_mod_p2, P[2] - 2, P[2]);
    uint64_t p01_mod_p3 = (uint64_t)(p01 % P[3]);

    /* Verify c_{2N-1} == 0 in all 4 primes */
    for (int m = 0; m < 4; m++) {
        if (res[m][L - 1] != 0) {
            fprintf(stderr, "ERROR: trailing convolution slot non-zero mod P[%d]\n", m);
            return 6;
        }
    }

    /* Parallel CRT reconstruction + 4th-prime verification + max + sum + buffer for SHA-256 */
    size_t n_lags = L - 1;
    uint64_t *c_lo = (uint64_t *)malloc(n_lags * sizeof(uint64_t));
    uint64_t *c_mi = (uint64_t *)malloc(n_lags * sizeof(uint64_t));
    uint64_t *c_hi = (uint64_t *)malloc(n_lags * sizeof(uint64_t));
    if (!c_lo || !c_mi || !c_hi) { fprintf(stderr, "OOM c_out\n"); return 7; }

    uint64_t p3_mismatches = 0;
    u256 global_max = u256_zero();
    size_t global_lag = 0;
    size_t global_ties = 0;
    u256 global_sum = u256_zero();

    #pragma omp parallel
    {
        u256 loc_max = u256_zero();
        size_t loc_lag = 0;
        size_t loc_ties = 0;
        u256 loc_sum = u256_zero();
        uint64_t loc_mm = 0;

        #pragma omp for schedule(static)
        for (size_t k = 0; k < n_lags; k++) {
            uint64_t r0 = res[0][k];
            uint64_t r1 = res[1][k];
            uint64_t r2 = res[2][k];
            uint64_t r3 = res[3][k];

            uint64_t x0 = r0;
            uint64_t d1 = (r1 >= x0 % P[1]) ? (r1 - x0 % P[1]) : (r1 + P[1] - x0 % P[1]);
            uint64_t t1 = mul_mod(d1, inv_p0_p1, P[1]);
            u128 x01 = (u128)x0 + (u128)t1 * P[0];
            uint64_t x01_m2 = (uint64_t)(x01 % P[2]);
            uint64_t d2 = (r2 >= x01_m2) ? (r2 - x01_m2) : (r2 + P[2] - x01_m2);
            uint64_t t2 = mul_mod(d2, inv_p01_p2, P[2]);

            /* 4th-prime check */
            uint64_t x01_m3 = (uint64_t)(x01 % P[3]);
            uint64_t check3 = (x01_m3 + mul_mod(t2 % P[3], p01_mod_p3, P[3])) % P[3];
            if (check3 != r3) loc_mm++;

            u256 ck = u256_add_u128(u256_mul_u128_u64(p01, t2), x01);
            c_lo[k] = ck.w[0];
            c_mi[k] = ck.w[1];
            c_hi[k] = ck.w[2];

            loc_sum = u256_add(loc_sum, ck);
            int cmp = u256_cmp(ck, loc_max);
            if (cmp > 0) {
                loc_max = ck;
                loc_lag = k;
                loc_ties = 1;
            } else if (cmp == 0) {
                loc_ties++;
                if (k < loc_lag) loc_lag = k;
            }
        }

        #pragma omp critical
        {
            p3_mismatches += loc_mm;
            global_sum = u256_add(global_sum, loc_sum);
            int cmp = u256_cmp(loc_max, global_max);
            if (cmp > 0) {
                global_max = loc_max;
                global_lag = loc_lag;
                global_ties = loc_ties;
            } else if (cmp == 0) {
                global_ties += loc_ties;
                if (loc_lag < global_lag) global_lag = loc_lag;
            }
        }
    }

    for (int m = 0; m < 4; m++) free(res[m]);

    if (p3_mismatches != 0) {
        fprintf(stderr, "ERROR: 4th-prime mismatches = %" PRIu64 "\n", p3_mismatches);
        return 8;
    }
    if (u256_cmp(global_sum, S2) != 0) {
        fprintf(stderr, "ERROR: conservation law sum(c_k) != S^2\n");
        return 9;
    }

    /* Streaming SHA-256 of all n_lags 192-bit little-endian coefficients */
    sha256_ctx sh;
    sha256_init(&sh);
    uint8_t blk24[24 * 256];
    for (size_t k = 0; k < n_lags; ) {
        size_t cnt = (n_lags - k > 256) ? 256 : (n_lags - k);
        for (size_t j = 0; j < cnt; j++) {
            uint64_t a0 = c_lo[k + j], a1 = c_mi[k + j], a2 = c_hi[k + j];
            uint8_t *p = blk24 + 24 * j;
            for (int b = 0; b < 8; b++) {
                p[b]      = (uint8_t)(a0 >> (8*b));
                p[8 + b]  = (uint8_t)(a1 >> (8*b));
                p[16 + b] = (uint8_t)(a2 >> (8*b));
            }
        }
        sha256_update(&sh, blk24, cnt * 24);
        k += cnt;
    }
    char conv_sha[65];
    sha256_final_hex(&sh, conv_sha);

    /* Direct O(N) re-summation spot checks (zero NTT) */
    size_t spot_lags[12];
    int n_spots = 0;
    spot_lags[n_spots++] = global_lag;
    if (global_lag > 0) spot_lags[n_spots++] = global_lag - 1;
    if (global_lag + 1 < n_lags) spot_lags[n_spots++] = global_lag + 1;
    spot_lags[n_spots++] = 0;
    if (n_lags > 1) spot_lags[n_spots++] = 1;
    if (N >= 2) spot_lags[n_spots++] = N - 2;
    spot_lags[n_spots++] = N - 1;
    if (N < n_lags) spot_lags[n_spots++] = N;
    if (n_lags >= 2) spot_lags[n_spots++] = n_lags - 2;
    spot_lags[n_spots++] = n_lags - 1;

    int direct_mismatches = 0;
    #pragma omp parallel for reduction(+:direct_mismatches)
    for (int s = 0; s < n_spots; s++) {
        size_t lag = spot_lags[s];
        u256 d = direct_lag(w, N, lag);
        if (d.w[0] != c_lo[lag] || d.w[1] != c_mi[lag] || d.w[2] != c_hi[lag] || d.w[3] != 0) {
            direct_mismatches++;
        }
    }

    free(c_lo); free(c_mi); free(c_hi);
    if (direct_mismatches != 0) {
        fprintf(stderr, "ERROR: direct O(N) spot-check mismatches = %d\n", direct_mismatches);
        return 10;
    }

    if (out_sha) memcpy(out_sha, conv_sha, 65);
    if (out_max) *out_max = global_max;
    if (out_lag) *out_lag = global_lag;
    if (verbose_json) {
        char s_buf[100], s2_buf[100], m_buf[100];
        u256_to_dec(u256_from_u128(S), s_buf, sizeof(s_buf));
        u256_to_dec(S2, s2_buf, sizeof(s2_buf));
        u256_to_dec(global_max, m_buf, sizeof(m_buf));
        printf("{\n");
        printf("  \"engine\": \"c99_4prime_59bit_ntt_crt\",\n");
        printf("  \"N\": %zu,\n", N);
        printf("  \"n_lags\": %zu,\n", n_lags);
        printf("  \"zeros\": %zu,\n", zeros);
        printf("  \"max_w\": %" PRIu64 ",\n", max_w);
        printf("  \"sum_S\": \"%s\",\n", s_buf);
        printf("  \"sum_S2\": \"%s\",\n", s2_buf);
        printf("  \"deciding_lag\": %zu,\n", global_lag);
        printf("  \"max_ck\": \"%s\",\n", m_buf);
        printf("  \"tie_count\": %zu,\n", global_ties);
        printf("  \"p4_mismatches\": %" PRIu64 ",\n", p3_mismatches);
        printf("  \"conservation_ok\": true,\n");
        printf("  \"direct_spots_checked\": %d,\n", n_spots);
        printf("  \"direct_mismatches\": %d,\n", direct_mismatches);
        printf("  \"conv192_sha256\": \"%s\"\n", conv_sha);
        printf("}\n");
    }
    return 0;
}

static int run_selftest(void) {
    /* 1. NIST FIPS 180-4 SHA-256 test vector for "abc" */
    sha256_ctx nist;
    sha256_init(&nist);
    sha256_update(&nist, (const uint8_t *)"abc", 3);
    char nist_hex[65];
    sha256_final_hex(&nist, nist_hex);
    if (strcmp(nist_hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") != 0) {
        fprintf(stderr, "SELFTEST FAIL: SHA-256 NIST vector mismatch: %s\n", nist_hex);
        return 1;
    }
    /* 2. Compare NTT+CRT against O(N^2) schoolbook bit-for-bit on N=1024 and N=2048 random 55-bit integers */
    size_t sizes[2] = {1024, 2048};
    uint64_t state = 0x9e3779b97f4a7c15ULL;
    for (int t = 0; t < 2; t++) {
        size_t N = sizes[t];
        uint64_t *w = (uint64_t *)malloc(N * sizeof(uint64_t));
        for (size_t i = 0; i < N; i++) {
            state ^= state >> 12; state ^= state << 25; state ^= state >> 27;
            uint64_t r = state * 2685821657736338717ULL;
            w[i] = (i % 7 == 0) ? 0 : (r & ((1ULL << 55) - 1));
        }
        size_t n_lags = 2 * N - 1;
        sha256_ctx sh;
        sha256_init(&sh);
        u256 sb_max = u256_zero();
        size_t sb_lag = 0;
        for (size_t k = 0; k < n_lags; k++) {
            u256 ck = direct_lag(w, N, k);
            uint8_t b24[24];
            for (int b = 0; b < 8; b++) {
                b24[b] = (uint8_t)(ck.w[0] >> (8*b));
                b24[8+b] = (uint8_t)(ck.w[1] >> (8*b));
                b24[16+b] = (uint8_t)(ck.w[2] >> (8*b));
            }
            sha256_update(&sh, b24, 24);
            if (u256_cmp(ck, sb_max) > 0) { sb_max = ck; sb_lag = k; }
        }
        char sb_sha[65], ntt_sha[65];
        u256 ntt_max = u256_zero();
        size_t ntt_lag = 0;
        sha256_final_hex(&sh, sb_sha);
        if (run_verification(w, N, 0, ntt_sha, &ntt_max, &ntt_lag) != 0) {
            fprintf(stderr, "SELFTEST FAIL N=%zu\n", N);
            free(w); return 1;
        }
        if (strcmp(sb_sha, ntt_sha) != 0 || u256_cmp(sb_max, ntt_max) != 0 || sb_lag != ntt_lag) {
            fprintf(stderr, "SELFTEST MISMATCH N=%zu sb=%s ntt=%s\n", N, sb_sha, ntt_sha);
            free(w); return 1;
        }
        fprintf(stderr, "SELFTEST PASS N=%zu exact_sha=%s\n", N, ntt_sha);
        free(w);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    if (argc != 3) {
        fprintf(stderr, "Usage: %s <raw_i64le_file> <N>\n       %s --selftest\n", argv[0], argv[0]);
        return 1;
    }
    const char *path = argv[1];
    size_t N = (size_t)strtoull(argv[2], NULL, 10);
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror("fopen"); return 1; }
    if (fseek(fp, 0, SEEK_END) != 0) { perror("fseek"); fclose(fp); return 1; }
    long fsz = ftell(fp);
    if (fsz < 0 || (size_t)fsz != N * sizeof(int64_t)) {
        fprintf(stderr, "ERROR: file size %ld != expected %zu\n", fsz, N * sizeof(int64_t));
        fclose(fp);
        return 1;
    }
    rewind(fp);
    int64_t *raw = (int64_t *)malloc(N * sizeof(int64_t));
    if (!raw) { fprintf(stderr, "OOM raw\n"); fclose(fp); return 1; }
    if (fread(raw, sizeof(int64_t), N, fp) != N) {
        fprintf(stderr, "ERROR: short fread\n");
        free(raw); fclose(fp); return 1;
    }
    fclose(fp);
    uint64_t *w = (uint64_t *)malloc(N * sizeof(uint64_t));
    if (!w) { fprintf(stderr, "OOM w\n"); free(raw); return 1; }
    for (size_t i = 0; i < N; i++) {
        if (raw[i] < 0) {
            fprintf(stderr, "ERROR: negative height at index %zu: %" PRId64 "\n", i, raw[i]);
            free(raw); free(w); return 11;
        }
        w[i] = (uint64_t)raw[i];
    }
    free(raw);
    int rc = run_verification(w, N, 1, NULL, NULL, NULL);
    free(w);
    return rc;
}
