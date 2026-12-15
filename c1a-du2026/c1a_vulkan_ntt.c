/*
 * Clean-room Engine 2 (GPU VULKAN COMPUTE ORTHOGONAL ROUTE):
 * Executes 6-prime 31-bit exact integer NTT (5 CRT primes + 6th check prime,
 * completely disjoint from Engine 1 59-bit primes) on AMD Radeon 8060S (gfx1151)
 * via Vulkan 1.4 RADV compute shaders with GLSL uint64_t modular arithmetic.
 * Zero floating-point operations anywhere on CPU or GPU.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <vulkan/vulkan.h>

typedef unsigned __int128 u128;

typedef struct { uint64_t w[4]; } u256;

static inline u256 u256_zero(void) { u256 r = {{0,0,0,0}}; return r; }
static inline u256 u256_from_u64(uint64_t v) { u256 r = {{v,0,0,0}}; return r; }
static inline u256 u256_add(u256 a, u256 b) {
    u256 r; u128 c = 0;
    for (int i = 0; i < 4; i++) { u128 s = (u128)a.w[i] + b.w[i] + c; r.w[i] = (uint64_t)s; c = s >> 64; }
    return r;
}
static inline u256 u256_mul_u64(u256 a, uint64_t b) {
    u256 r; u128 c = 0;
    for (int i = 0; i < 4; i++) { u128 s = (u128)a.w[i] * b + c; r.w[i] = (uint64_t)s; c = s >> 64; }
    return r;
}
static inline u256 u256_mul_u128_u128(u128 a, u128 b) {
    u256 A = {{(uint64_t)a, (uint64_t)(a >> 64), 0, 0}};
    u256 p0 = u256_mul_u64(A, (uint64_t)b);
    u256 p1 = u256_mul_u64(A, (uint64_t)(b >> 64));
    u256 p1s = {{0, p1.w[0], p1.w[1], p1.w[2]}};
    return u256_add(p0, p1s);
}
static inline uint64_t u256_mod_u32(u256 a, uint32_t m) {
    u128 rem = 0;
    for (int i = 3; i >= 0; i--) { rem = ((rem << 64) | a.w[i]) % m; }
    return (uint64_t)rem;
}
static inline int u256_cmp(u256 a, u256 b) {
    for (int i = 3; i >= 0; i--) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}
static void u256_to_dec(u256 v, char *buf, size_t bufsz) {
    char tmp[100]; int len = 0;
    while (v.w[0]|v.w[1]|v.w[2]|v.w[3]) {
        u128 rem = 0;
        for (int i = 3; i >= 0; i--) {
            u128 cur = (rem << 64) | v.w[i];
            v.w[i] = (uint64_t)(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        }
        uint64_t ch = (uint64_t)rem;
        int more = (v.w[0]|v.w[1]|v.w[2]|v.w[3]) != 0;
        for (int d = 0; d < 9; d++) {
            tmp[len++] = (char)('0' + (ch % 10)); ch /= 10;
            if (!more && ch == 0) break;
        }
    }
    if (len == 0) tmp[len++] = '0';
    if ((size_t)(len + 1) > bufsz) { buf[0] = 0; return; }
    for (int i = 0; i < len; i++) buf[i] = tmp[len - 1 - i];
    buf[len] = 0;
}

/* FIPS 180-4 SHA-256 */
typedef struct { uint32_t state[8]; uint64_t bitlen; uint8_t data[64]; size_t datalen; } sha256_ctx;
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
        m[i] = ((uint32_t)d[4*i]<<24)|((uint32_t)d[4*i+1]<<16)|((uint32_t)d[4*i+2]<<8)|d[4*i+3];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(m[i-15],7)^rotr32(m[i-15],18)^(m[i-15]>>3);
        uint32_t s1 = rotr32(m[i-2],17)^rotr32(m[i-2],19)^(m[i-2]>>10);
        m[i] = m[i-16]+s0+m[i-7]+s1;
    }
    uint32_t a=ctx->state[0],b=ctx->state[1],c=ctx->state[2],dd=ctx->state[3];
    uint32_t e=ctx->state[4],f=ctx->state[5],g=ctx->state[6],h=ctx->state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e,6)^rotr32(e,11)^rotr32(e,25);
        uint32_t ch = (e&f)^((~e)&g);
        uint32_t t1 = h+S1+ch+SHA_K[i]+m[i];
        uint32_t S0 = rotr32(a,2)^rotr32(a,13)^rotr32(a,22);
        uint32_t maj = (a&b)^(a&c)^(b&c);
        uint32_t t2 = S0+maj;
        h=g; g=f; f=e; e=dd+t1; dd=c; c=b; b=a; a=t1+t2;
    }
    ctx->state[0]+=a; ctx->state[1]+=b; ctx->state[2]+=c; ctx->state[3]+=dd;
    ctx->state[4]+=e; ctx->state[5]+=f; ctx->state[6]+=g; ctx->state[7]+=h;
}
static void sha256_init(sha256_ctx *ctx) {
    ctx->datalen=0; ctx->bitlen=0;
    ctx->state[0]=0x6a09e667u; ctx->state[1]=0xbb67ae85u; ctx->state[2]=0x3c6ef372u; ctx->state[3]=0xa54ff53au;
    ctx->state[4]=0x510e527fu; ctx->state[5]=0x9b05688cu; ctx->state[6]=0x1f83d9abu; ctx->state[7]=0x5be0cd19u;
}
static void sha256_update(sha256_ctx *ctx, const uint8_t *in, size_t len) {
    for (size_t i = 0; i < len; i++) {
        ctx->data[ctx->datalen++] = in[i];
        if (ctx->datalen == 64) { sha256_transform(ctx, ctx->data); ctx->bitlen += 512; ctx->datalen = 0; }
    }
}
static void sha256_final_hex(sha256_ctx *ctx, char hex[65]) {
    size_t i = ctx->datalen; ctx->bitlen += (uint64_t)ctx->datalen * 8; ctx->data[i++] = 0x80;
    if (i > 56) { while (i < 64) ctx->data[i++] = 0; sha256_transform(ctx, ctx->data); i = 0; }
    while (i < 56) ctx->data[i++] = 0;
    for (int j = 0; j < 8; j++) ctx->data[56+j] = (uint8_t)(ctx->bitlen >> (56 - 8*j));
    sha256_transform(ctx, ctx->data);
    static const char *H = "0123456789abcdef";
    for (int j = 0; j < 8; j++) for (int k = 0; k < 4; k++) {
        uint8_t b = (uint8_t)(ctx->state[j] >> (24 - 8*k));
        hex[2*(4*j+k)] = H[b>>4]; hex[2*(4*j+k)+1] = H[b&15];
    }
    hex[64] = 0;
}

static uint32_t pow_mod32(uint32_t base, uint32_t exp, uint32_t p) {
    uint64_t res = 1, b = base % p;
    while (exp) {
        if (exp & 1) res = (res * b) % p;
        b = (b * b) % p;
        exp >>= 1;
    }
    return (uint32_t)res;
}

static int verify_prime_root32(uint32_t p, uint32_t g, uint32_t L) {
    if (p < 3 || (p - 1) % L != 0) return 0;
    for (uint64_t d = 2; d * d <= p; d++) if (p % d == 0) return 0;
    uint32_t phi = p - 1, rem = phi;
    uint32_t facs[32]; int nf = 0;
    for (uint32_t d = 2; (uint64_t)d * d <= rem; d++) {
        if (rem % d == 0) { facs[nf++] = d; while (rem % d == 0) rem /= d; }
    }
    if (rem > 1) facs[nf++] = rem;
    for (int i = 0; i < nf; i++) if (pow_mod32(g, phi / facs[i], p) == 1) return 0;
    return 1;
}

#define VK_CHECK(x) do { VkResult _r = (x); if (_r != VK_SUCCESS) { fprintf(stderr, "Vulkan error %d at line %d\n", _r, __LINE__); exit(2); } } while(0)

static VkShaderModule load_spv(VkDevice dev, const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END); long sz = ftell(f); rewind(f);
    uint32_t *code = (uint32_t *)malloc((size_t)sz);
    if (!code || fread(code, 1, (size_t)sz, f) != (size_t)sz) { fprintf(stderr, "read spv fail\n"); exit(2); }
    fclose(f);
    VkShaderModuleCreateInfo ci = { VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, NULL, 0, (size_t)sz, code };
    VkShaderModule mod;
    VK_CHECK(vkCreateShaderModule(dev, &ci, NULL, &mod));
    free(code);
    return mod;
}

static uint32_t find_mem_type(VkPhysicalDevice pd, uint32_t filter, VkMemoryPropertyFlags req) {
    VkPhysicalDeviceMemoryProperties mp;
    vkGetPhysicalDeviceMemoryProperties(pd, &mp);
    for (uint32_t i = 0; i < mp.memoryTypeCount; i++) {
        if ((filter & (1u << i)) && (mp.memoryTypes[i].propertyFlags & req) == req) return i;
    }
    fprintf(stderr, "No matching Vulkan memory type\n"); exit(2);
}

static void create_buf(VkPhysicalDevice pd, VkDevice dev, VkDeviceSize sz, VkBuffer *buf, VkDeviceMemory *mem, void **mapped) {
    VkBufferCreateInfo bci = { VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, NULL, 0, sz, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, VK_SHARING_MODE_EXCLUSIVE, 0, NULL };
    VK_CHECK(vkCreateBuffer(dev, &bci, NULL, buf));
    VkMemoryRequirements mr;
    vkGetBufferMemoryRequirements(dev, *buf, &mr);
    /* Prefer DEVICE_LOCAL | HOST_VISIBLE | HOST_COHERENT (UMA VRAM on Strix Halo); fallback to HOST_VISIBLE | HOST_COHERENT */
    VkPhysicalDeviceMemoryProperties mp;
    vkGetPhysicalDeviceMemoryProperties(pd, &mp);
    uint32_t mt = UINT32_MAX;
    VkMemoryPropertyFlags pref = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT | VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    for (uint32_t i = 0; i < mp.memoryTypeCount; i++) {
        if ((mr.memoryTypeBits & (1u << i)) && (mp.memoryTypes[i].propertyFlags & pref) == pref) { mt = i; break; }
    }
    if (mt == UINT32_MAX) mt = find_mem_type(pd, mr.memoryTypeBits, VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT);
    VkMemoryAllocateInfo mai = { VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, NULL, mr.size, mt };
    VK_CHECK(vkAllocateMemory(dev, &mai, NULL, mem));
    VK_CHECK(vkBindBufferMemory(dev, *buf, *mem, 0));
    VK_CHECK(vkMapMemory(dev, *mem, 0, sz, 0, mapped));
}

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "Usage: %s <raw_i64le> <N> <spv_dir>\n", argv[0]); return 1; }
    const char *raw_path = argv[1];
    uint32_t N = (uint32_t)strtoull(argv[2], NULL, 10);
    const char *spv_dir = argv[3];
    uint32_t L = N << 1;
    uint32_t logL = 0;
    for (uint32_t t = L; t > 1; t >>= 1) logL++;
    uint32_t halfL = L >> 1;

    FILE *fp = fopen(raw_path, "rb");
    if (!fp) { perror("fopen"); return 1; }
    int64_t *raw = (int64_t *)malloc((size_t)N * sizeof(int64_t));
    if (!raw || fread(raw, sizeof(int64_t), N, fp) != N) { fprintf(stderr, "read err\n"); return 1; }
    fclose(fp);

    u128 S = 0; uint64_t max_w = 0; size_t zeros = 0;
    uint64_t *w = (uint64_t *)malloc((size_t)N * sizeof(uint64_t));
    for (uint32_t i = 0; i < N; i++) {
        if (raw[i] < 0) { fprintf(stderr, "negative height\n"); return 2; }
        w[i] = (uint64_t)raw[i];
        S += w[i]; if (w[i] > max_w) max_w = w[i]; if (w[i] == 0) zeros++;
    }
    free(raw);
    u256 S2 = u256_mul_u128_u128(S, S);

    /* 6 disjoint 31-bit NTT primes (5 CRT + 6th check prime) */
    const uint32_t P[6] = {2130706433u, 2113929217u, 2013265921u, 1811939329u, 1711276033u, 1224736769u};
    const uint32_t G[6] = {3u, 5u, 31u, 13u, 29u, 3u};
    for (int m = 0; m < 6; m++) {
        if (!verify_prime_root32(P[m], G[m], L)) { fprintf(stderr, "prime fail %d\n", m); return 3; }
    }
    /* Check dynamic range: S^2 < P0*P1*P2*P3*P4 */
    u256 prod5 = u256_from_u64(1);
    for (int m = 0; m < 5; m++) prod5 = u256_mul_u64(prod5, P[m]);
    if (u256_cmp(S2, prod5) >= 0) { fprintf(stderr, "S^2 >= prod5\n"); return 4; }

    /* Initialize Vulkan and select hardware GPU (skip CPU/llvmpipe) */
    VkApplicationInfo ai = { VK_STRUCTURE_TYPE_APPLICATION_INFO, NULL, "c1a_vulkan_ntt", 1, "cleanroom", 1, VK_API_VERSION_1_2 };
    VkInstanceCreateInfo ici = { VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, NULL, 0, &ai, 0, NULL, 0, NULL };
    VkInstance inst; VK_CHECK(vkCreateInstance(&ici, NULL, &inst));

    uint32_t ndev = 0; VK_CHECK(vkEnumeratePhysicalDevices(inst, &ndev, NULL));
    VkPhysicalDevice *pds = (VkPhysicalDevice *)malloc(ndev * sizeof(VkPhysicalDevice));
    VK_CHECK(vkEnumeratePhysicalDevices(inst, &ndev, pds));
    VkPhysicalDevice pd = VK_NULL_HANDLE;
    VkPhysicalDeviceProperties props;
    for (uint32_t i = 0; i < ndev; i++) {
        vkGetPhysicalDeviceProperties(pds[i], &props);
        if (props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU || props.deviceType == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU) {
            pd = pds[i]; break;
        }
    }
    free(pds);
    if (pd == VK_NULL_HANDLE) { fprintf(stderr, "No hardware Vulkan GPU found\n"); return 5; }
    vkGetPhysicalDeviceProperties(pd, &props);

    uint32_t nqf = 0; vkGetPhysicalDeviceQueueFamilyProperties(pd, &nqf, NULL);
    VkQueueFamilyProperties *qfs = (VkQueueFamilyProperties *)malloc(nqf * sizeof(VkQueueFamilyProperties));
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &nqf, qfs);
    uint32_t qfi = UINT32_MAX;
    for (uint32_t i = 0; i < nqf; i++) if (qfs[i].queueFlags & VK_QUEUE_COMPUTE_BIT) { qfi = i; break; }
    free(qfs);
    if (qfi == UINT32_MAX) { fprintf(stderr, "No compute queue\n"); return 6; }

    float prio = 1.0f;
    VkDeviceQueueCreateInfo qci = { VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, NULL, 0, qfi, 1, &prio };
    VkPhysicalDeviceFeatures feats; memset(&feats, 0, sizeof(feats)); feats.shaderInt64 = VK_TRUE;
    VkDeviceCreateInfo dci = { VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, NULL, 0, 1, &qci, 0, NULL, 0, NULL, &feats };
    VkDevice dev; VK_CHECK(vkCreateDevice(pd, &dci, NULL, &dev));
    VkQueue queue; vkGetDeviceQueue(dev, qfi, 0, &queue);

    /* Descriptor set layout: binding 0 (data), binding 1 (twiddle) */
    VkDescriptorSetLayoutBinding binds[2] = {
        {0, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL},
        {1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, NULL}
    };
    VkDescriptorSetLayoutCreateInfo dslci = { VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, NULL, 0, 2, binds };
    VkDescriptorSetLayout dsl; VK_CHECK(vkCreateDescriptorSetLayout(dev, &dslci, NULL, &dsl));
    VkPushConstantRange pcr = { VK_SHADER_STAGE_COMPUTE_BIT, 0, 16 };
    VkPipelineLayoutCreateInfo plci = { VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, NULL, 0, 1, &dsl, 1, &pcr };
    VkPipelineLayout pl; VK_CHECK(vkCreatePipelineLayout(dev, &plci, NULL, &pl));

    char spv_path[512];
    snprintf(spv_path, sizeof(spv_path), "%s/ntt_bitrev.spv", spv_dir); VkShaderModule sm_br = load_spv(dev, spv_path);
    snprintf(spv_path, sizeof(spv_path), "%s/ntt_butterfly.spv", spv_dir); VkShaderModule sm_bf = load_spv(dev, spv_path);
    snprintf(spv_path, sizeof(spv_path), "%s/ntt_pointwise.spv", spv_dir); VkShaderModule sm_pw = load_spv(dev, spv_path);

    VkComputePipelineCreateInfo cpci[3];
    VkShaderModule sms[3] = {sm_br, sm_bf, sm_pw};
    for (int i = 0; i < 3; i++) {
        memset(&cpci[i], 0, sizeof(VkComputePipelineCreateInfo));
        cpci[i].sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO;
        cpci[i].stage.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;
        cpci[i].stage.stage = VK_SHADER_STAGE_COMPUTE_BIT;
        cpci[i].stage.module = sms[i];
        cpci[i].stage.pName = "main";
        cpci[i].layout = pl;
    }
    VkPipeline pipes[3];
    VK_CHECK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 3, cpci, NULL, pipes));

    /* Allocate GPU buffers: data (64 MiB), tw_fwd (32 MiB), tw_inv (32 MiB) */
    VkBuffer buf_data, buf_tw_f, buf_tw_i;
    VkDeviceMemory mem_data, mem_tw_f, mem_tw_i;
    void *ptr_data, *ptr_tw_f, *ptr_tw_i;
    create_buf(pd, dev, (VkDeviceSize)L * 4, &buf_data, &mem_data, &ptr_data);
    create_buf(pd, dev, (VkDeviceSize)halfL * 4, &buf_tw_f, &mem_tw_f, &ptr_tw_f);
    create_buf(pd, dev, (VkDeviceSize)halfL * 4, &buf_tw_i, &mem_tw_i, &ptr_tw_i);

    VkDescriptorPoolSize dps = { VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 4 };
    VkDescriptorPoolCreateInfo dpci = { VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, NULL, 0, 2, 1, &dps };
    VkDescriptorPool dpool; VK_CHECK(vkCreateDescriptorPool(dev, &dpci, NULL, &dpool));
    VkDescriptorSetLayout dsls[2] = {dsl, dsl};
    VkDescriptorSetAllocateInfo dsai = { VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, NULL, dpool, 2, dsls };
    VkDescriptorSet dsets[2]; VK_CHECK(vkAllocateDescriptorSets(dev, &dsai, dsets));

    VkDescriptorBufferInfo dbis[3] = {
        {buf_data, 0, (VkDeviceSize)L * 4},
        {buf_tw_f, 0, (VkDeviceSize)halfL * 4},
        {buf_tw_i, 0, (VkDeviceSize)halfL * 4}
    };
    VkWriteDescriptorSet wds[4] = {
        {VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, NULL, dsets[0], 0, 0, 1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, NULL, &dbis[0], NULL},
        {VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, NULL, dsets[0], 1, 0, 1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, NULL, &dbis[1], NULL},
        {VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, NULL, dsets[1], 0, 0, 1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, NULL, &dbis[0], NULL},
        {VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, NULL, dsets[1], 1, 0, 1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, NULL, &dbis[2], NULL}
    };
    vkUpdateDescriptorSets(dev, 4, wds, 0, NULL);

    VkCommandPoolCreateInfo cmdpci = { VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, NULL, VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, qfi };
    VkCommandPool cmdpool; VK_CHECK(vkCreateCommandPool(dev, &cmdpci, NULL, &cmdpool));
    VkCommandBufferAllocateInfo cbai = { VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, NULL, cmdpool, VK_COMMAND_BUFFER_LEVEL_PRIMARY, 1 };
    VkCommandBuffer cb; VK_CHECK(vkAllocateCommandBuffers(dev, &cbai, &cb));
    VkFenceCreateInfo fci = { VK_STRUCTURE_TYPE_FENCE_CREATE_INFO, NULL, 0 };
    VkFence fence; VK_CHECK(vkCreateFence(dev, &fci, NULL, &fence));

    uint32_t *res[6];
    for (int m = 0; m < 6; m++) res[m] = (uint32_t *)malloc((size_t)L * sizeof(uint32_t));

    VkMemoryBarrier mbar = { VK_STRUCTURE_TYPE_MEMORY_BARRIER, NULL, VK_ACCESS_SHADER_WRITE_BIT, VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT };
    uint32_t grp_L = (L + 255u) / 256u;
    uint32_t grp_H = (halfL + 255u) / 256u;

    /* Run all 6 primes on GPU! */
    for (int m = 0; m < 6; m++) {
        uint32_t p = P[m], g = G[m];
        uint32_t wL = pow_mod32(g, (p - 1) / L, p);
        uint32_t wLi = pow_mod32(wL, p - 2, p);
        uint32_t invL = pow_mod32(L, p - 2, p);

        uint32_t *gd = (uint32_t *)ptr_data;
        uint32_t *gtf = (uint32_t *)ptr_tw_f;
        uint32_t *gti = (uint32_t *)ptr_tw_i;
        for (uint32_t i = 0; i < N; i++) gd[i] = (uint32_t)(w[i] % p);
        memset(gd + N, 0, (size_t)N * sizeof(uint32_t));
        uint64_t cf = 1, ci = 1;
        for (uint32_t j = 0; j < halfL; j++) {
            gtf[j] = (uint32_t)cf; cf = (cf * wL) % p;
            gti[j] = (uint32_t)ci; ci = (ci * wLi) % p;
        }

        VK_CHECK(vkResetCommandBuffer(cb, 0));
        VkCommandBufferBeginInfo bi = { VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, NULL, VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT, NULL };
        VK_CHECK(vkBeginCommandBuffer(cb, &bi));

        /* Forward NTT */
        uint32_t pc[4];
        vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &dsets[0], 0, NULL);
        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipes[0]);
        pc[0] = L; pc[1] = logL; pc[2] = p; pc[3] = 0;
        vkCmdPushConstants(cb, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, 16, pc);
        vkCmdDispatch(cb, grp_L, 1, 1);
        vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mbar, 0, NULL, 0, NULL);

        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipes[1]);
        for (uint32_t s = 0; s < logL; s++) {
            pc[0] = halfL; pc[1] = s; pc[2] = logL; pc[3] = p;
            vkCmdPushConstants(cb, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, 16, pc);
            vkCmdDispatch(cb, grp_H, 1, 1);
            vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mbar, 0, NULL, 0, NULL);
        }

        /* Pointwise square */
        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipes[2]);
        pc[0] = L; pc[1] = 0; pc[2] = p; pc[3] = 0;
        vkCmdPushConstants(cb, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, 16, pc);
        vkCmdDispatch(cb, grp_L, 1, 1);
        vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mbar, 0, NULL, 0, NULL);

        /* Inverse NTT */
        vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pl, 0, 1, &dsets[1], 0, NULL);
        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipes[0]);
        pc[0] = L; pc[1] = logL; pc[2] = p; pc[3] = 0;
        vkCmdPushConstants(cb, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, 16, pc);
        vkCmdDispatch(cb, grp_L, 1, 1);
        vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mbar, 0, NULL, 0, NULL);

        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipes[1]);
        for (uint32_t s = 0; s < logL; s++) {
            pc[0] = halfL; pc[1] = s; pc[2] = logL; pc[3] = p;
            vkCmdPushConstants(cb, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, 16, pc);
            vkCmdDispatch(cb, grp_H, 1, 1);
            vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mbar, 0, NULL, 0, NULL);
        }

        /* Scale by invL */
        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, pipes[2]);
        pc[0] = L; pc[1] = 1; pc[2] = p; pc[3] = invL;
        vkCmdPushConstants(cb, pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, 16, pc);
        vkCmdDispatch(cb, grp_L, 1, 1);
        VK_CHECK(vkEndCommandBuffer(cb));

        VK_CHECK(vkResetFences(dev, 1, &fence));
        VkSubmitInfo si = { VK_STRUCTURE_TYPE_SUBMIT_INFO, NULL, 0, NULL, NULL, 1, &cb, 0, NULL };
        VK_CHECK(vkQueueSubmit(queue, 1, &si, fence));
        VK_CHECK(vkWaitForFences(dev, 1, &fence, VK_TRUE, UINT64_MAX));

        memcpy(res[m], gd, (size_t)L * sizeof(uint32_t));
    }

    /* Check trailing slot == 0 */
    for (int m = 0; m < 6; m++) if (res[m][L - 1] != 0) { fprintf(stderr, "trailing nonzero %d\n", m); return 7; }

    /* 5-prime Garner CRT + 6th-prime check + SHA-256 */
    uint32_t inv_m[5];
    u256 prefix[5];
    prefix[0] = u256_from_u64(1);
    for (int j = 1; j < 5; j++) {
        prefix[j] = u256_mul_u64(prefix[j - 1], P[j - 1]);
        uint32_t pr_mod = (uint32_t)u256_mod_u32(prefix[j], P[j]);
        inv_m[j] = pow_mod32(pr_mod, P[j] - 2, P[j]);
    }
    inv_m[0] = 1;

    uint32_t n_lags = L - 1;
    sha256_ctx sh; sha256_init(&sh);
    u256 best = u256_zero(), gsum = u256_zero();
    uint32_t best_lag = 0, ties = 0;
    uint64_t p6_mm = 0;

    uint8_t blk[24 * 256];
    for (uint32_t k = 0; k < n_lags; ) {
        uint32_t cnt = (n_lags - k > 256u) ? 256u : (n_lags - k);
        for (uint32_t j = 0; j < cnt; j++) {
            uint32_t idx = k + j;
            u256 val = u256_from_u64(res[0][idx]);
            for (int m = 1; m < 5; m++) {
                uint32_t vm = (uint32_t)u256_mod_u32(val, P[m]);
                uint32_t rm = res[m][idx];
                uint32_t diff = (rm >= vm) ? (rm - vm) : (rm + P[m] - vm);
                uint32_t t = (uint32_t)(((uint64_t)diff * inv_m[m]) % P[m]);
                val = u256_add(val, u256_mul_u64(prefix[m], t));
            }
            if ((uint32_t)u256_mod_u32(val, P[5]) != res[5][idx]) p6_mm++;
            gsum = u256_add(gsum, val);
            int cmp = u256_cmp(val, best);
            if (cmp > 0) { best = val; best_lag = idx; ties = 1; }
            else if (cmp == 0) ties++;
            uint8_t *bp = blk + 24 * j;
            for (int b = 0; b < 8; b++) {
                bp[b]     = (uint8_t)(val.w[0] >> (8*b));
                bp[8 + b] = (uint8_t)(val.w[1] >> (8*b));
                bp[16 + b]= (uint8_t)(val.w[2] >> (8*b));
            }
        }
        sha256_update(&sh, blk, (size_t)cnt * 24);
        k += cnt;
    }

    char conv_sha[65], s_buf[100], s2_buf[100], m_buf[100];
    sha256_final_hex(&sh, conv_sha);
    u256 S_u256 = {{(uint64_t)S, (uint64_t)(S >> 64), 0, 0}};
    u256_to_dec(S_u256, s_buf, sizeof(s_buf));
    u256_to_dec(S2, s2_buf, sizeof(s2_buf));
    u256_to_dec(best, m_buf, sizeof(m_buf));
    int cons_ok = (u256_cmp(gsum, S2) == 0);

    printf("{\n");
    printf("  \"engine\": \"vulkan_gpu_6prime_31bit_ntt_crt\",\n");
    printf("  \"gpu_device\": \"%s\",\n", props.deviceName);
    printf("  \"N\": %" PRIu32 ",\n", N);
    printf("  \"n_lags\": %" PRIu32 ",\n", n_lags);
    printf("  \"zeros\": %zu,\n", zeros);
    printf("  \"max_w\": %" PRIu64 ",\n", max_w);
    printf("  \"sum_S\": \"%s\",\n", s_buf);
    printf("  \"sum_S2\": \"%s\",\n", s2_buf);
    printf("  \"deciding_lag\": %" PRIu32 ",\n", best_lag);
    printf("  \"max_ck\": \"%s\",\n", m_buf);
    printf("  \"tie_count\": %" PRIu32 ",\n", ties);
    printf("  \"p6_mismatches\": %" PRIu64 ",\n", p6_mm);
    printf("  \"conservation_ok\": %s,\n", cons_ok ? "true" : "false");
    printf("  \"conv192_sha256\": \"%s\"\n", conv_sha);
    printf("}\n");

    for (int m = 0; m < 6; m++) free(res[m]);
    free(w);
    vkDestroyFence(dev, fence, NULL);
    vkDestroyCommandPool(dev, cmdpool, NULL);
    vkDestroyDescriptorPool(dev, dpool, NULL);
    vkUnmapMemory(dev, mem_data); vkUnmapMemory(dev, mem_tw_f); vkUnmapMemory(dev, mem_tw_i);
    vkDestroyBuffer(dev, buf_data, NULL); vkFreeMemory(dev, mem_data, NULL);
    vkDestroyBuffer(dev, buf_tw_f, NULL); vkFreeMemory(dev, mem_tw_f, NULL);
    vkDestroyBuffer(dev, buf_tw_i, NULL); vkFreeMemory(dev, mem_tw_i, NULL);
    for (int i = 0; i < 3; i++) { vkDestroyPipeline(dev, pipes[i], NULL); vkDestroyShaderModule(dev, sms[i], NULL); }
    vkDestroyPipelineLayout(dev, pl, NULL);
    vkDestroyDescriptorSetLayout(dev, dsl, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(inst, NULL);
    return (cons_ok && p6_mm == 0) ? 0 : 8;
}
