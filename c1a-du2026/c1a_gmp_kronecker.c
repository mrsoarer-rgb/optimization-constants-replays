/*
 * Clean-room Engine 3 (NON-NTT ORTHOGONAL ROUTE):
 * Carry-free base-2^144 Kronecker substitution using libgmp mpz_mul.
 * Zero NTT, zero floating point. Computes exact sum_S, sum_S2, max_ck, deciding_lag,
 * conservation check, and exact SHA-256 of all 2N-1 192-bit little-endian coefficients.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <gmp.h>

typedef unsigned __int128 u128;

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
    for (int i = 0; i < 16; i++)
        m[i] = ((uint32_t)d[4*i] << 24) | ((uint32_t)d[4*i+1] << 16) | ((uint32_t)d[4*i+2] << 8) | d[4*i+3];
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
    if (i > 56) { while (i < 64) ctx->data[i++] = 0; sha256_transform(ctx, ctx->data); i = 0; }
    while (i < 56) ctx->data[i++] = 0;
    for (int j = 0; j < 8; j++) ctx->data[56 + j] = (uint8_t)(ctx->bitlen >> (56 - 8*j));
    sha256_transform(ctx, ctx->data);
    static const char *H = "0123456789abcdef";
    for (int j = 0; j < 8; j++)
        for (int k = 0; k < 4; k++) {
            uint8_t b = (uint8_t)(ctx->state[j] >> (24 - 8*k));
            hex[2*(4*j+k)] = H[b >> 4];
            hex[2*(4*j+k)+1] = H[b & 15];
        }
    hex[64] = 0;
}

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "Usage: %s <raw_i64le> <N>\n", argv[0]); return 1; }
    size_t N = (size_t)strtoull(argv[2], NULL, 10);
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) { perror("fopen"); return 1; }
    int64_t *raw = (int64_t *)malloc(N * sizeof(int64_t));
    if (!raw || fread(raw, sizeof(int64_t), N, fp) != N) { fprintf(stderr, "read err\n"); return 1; }
    fclose(fp);

    /* Stride = 192 bits = 3 uint64_t limbs per coefficient!
     * Strictly carry-free whenever S^2 < 2^192 (actual S^2 < 2^137, >55 bits spare!).
     * And each unpacked coefficient is already 24 little-endian bytes = exact u192 format! */
    mpz_t S, S2, limit;
    mpz_init_set_ui(S, 0);
    mpz_init(S2);
    mpz_init(limit);
    mpz_ui_pow_ui(limit, 2, 192);

    uint64_t *pack = (uint64_t *)calloc(N * 3, sizeof(uint64_t));
    if (!pack) { fprintf(stderr, "OOM pack\n"); return 1; }
    size_t zeros = 0;
    uint64_t max_w = 0;
    for (size_t i = 0; i < N; i++) {
        if (raw[i] < 0) { fprintf(stderr, "ERROR: negative weight\n"); return 2; }
        uint64_t v = (uint64_t)raw[i];
        pack[3 * i] = v;
        if (v == 0) zeros++;
        if (v > max_w) max_w = v;
        mpz_add_ui(S, S, v);
    }
    free(raw);
    mpz_mul(S2, S, S);
    if (mpz_cmp(S2, limit) >= 0) { fprintf(stderr, "ERROR: S^2 >= 2^192\n"); return 3; }

    mpz_t P, Q;
    mpz_init(P);
    mpz_init(Q);
    mpz_import(P, N * 3, -1, sizeof(uint64_t), -1, 0, pack);
    free(pack);

    mpz_mul(Q, P, P);
    mpz_clear(P);

    size_t n_lags = 2 * N - 1;
    size_t n_words = n_lags * 3 + 4;
    uint64_t *out = (uint64_t *)calloc(n_words, sizeof(uint64_t));
    if (!out) { fprintf(stderr, "OOM out\n"); return 1; }
    size_t exported = 0;
    mpz_export(out, &exported, -1, sizeof(uint64_t), -1, 0, Q);
    mpz_clear(Q);
    if (exported > n_lags * 3) { fprintf(stderr, "ERROR: unexpected extra limbs %zu\n", exported); return 4; }

    sha256_ctx sh;
    sha256_init(&sh);
    uint64_t best0 = 0, best1 = 0, best2 = 0;
    size_t best_lag = 0, ties = 0;

    mpz_t sum_c, tmp;
    mpz_init_set_ui(sum_c, 0);
    mpz_init(tmp);

    /* Hash all 2N-1 24-byte LE coefficients directly from out (little-endian x86_64/arm64) */
    uint8_t blk[24 * 256];
    for (size_t k = 0; k < n_lags; ) {
        size_t cnt = (n_lags - k > 256) ? 256 : (n_lags - k);
        for (size_t j = 0; j < cnt; j++) {
            size_t idx = k + j;
            uint64_t a0 = out[3 * idx], a1 = out[3 * idx + 1], a2 = out[3 * idx + 2];
            uint8_t *p = blk + 24 * j;
            for (int b = 0; b < 8; b++) {
                p[b]      = (uint8_t)(a0 >> (8*b));
                p[8 + b]  = (uint8_t)(a1 >> (8*b));
                p[16 + b] = (uint8_t)(a2 >> (8*b));
            }
            int cmp = 0;
            if (a2 != best2) cmp = (a2 > best2) ? 1 : -1;
            else if (a1 != best1) cmp = (a1 > best1) ? 1 : -1;
            else if (a0 != best0) cmp = (a0 > best0) ? 1 : -1;
            if (cmp > 0) { best0 = a0; best1 = a1; best2 = a2; best_lag = idx; ties = 1; }
            else if (cmp == 0) ties++;
        }
        sha256_update(&sh, blk, cnt * 24);
        k += cnt;
    }

    /* Conservation check in exact u256 */
    uint64_t sw[4] = {0, 0, 0, 0};
    for (size_t k = 0; k < n_lags; k++) {
        u128 c = (u128)sw[0] + out[3*k];
        sw[0] = (uint64_t)c; c >>= 64;
        c += (u128)sw[1] + out[3*k + 1];
        sw[1] = (uint64_t)c; c >>= 64;
        c += (u128)sw[2] + out[3*k + 2];
        sw[2] = (uint64_t)c; c >>= 64;
        sw[3] += (uint64_t)c;
    }
    mpz_import(sum_c, 4, -1, sizeof(uint64_t), -1, 0, sw);
    int cons_ok = (mpz_cmp(sum_c, S2) == 0);

    uint64_t best_arr[3] = {best0, best1, best2};
    mpz_import(tmp, 3, -1, sizeof(uint64_t), -1, 0, best_arr);

    char conv_sha[65];
    sha256_final_hex(&sh, conv_sha);

    char *s_str = mpz_get_str(NULL, 10, S);
    char *s2_str = mpz_get_str(NULL, 10, S2);
    char *m_str = mpz_get_str(NULL, 10, tmp);

    printf("{\n");
    printf("  \"engine\": \"c99_gmp_kronecker_base2pow192\",\n");
    printf("  \"N\": %zu,\n", N);
    printf("  \"n_lags\": %zu,\n", n_lags);
    printf("  \"zeros\": %zu,\n", zeros);
    printf("  \"max_w\": %" PRIu64 ",\n", max_w);
    printf("  \"sum_S\": \"%s\",\n", s_str);
    printf("  \"sum_S2\": \"%s\",\n", s2_str);
    printf("  \"deciding_lag\": %zu,\n", best_lag);
    printf("  \"max_ck\": \"%s\",\n", m_str);
    printf("  \"tie_count\": %zu,\n", ties);
    printf("  \"conservation_ok\": %s,\n", cons_ok ? "true" : "false");
    printf("  \"conv192_sha256\": \"%s\"\n", conv_sha);
    printf("}\n");

    free(s_str); free(s2_str); free(m_str); free(out);
    mpz_clears(S, S2, limit, sum_c, tmp, NULL);
    return cons_ok ? 0 : 5;
}
