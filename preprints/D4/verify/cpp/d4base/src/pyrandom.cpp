#include "pyrandom.hpp"

namespace d4 {

void PyRandom::init_genrand(uint32_t s) {
    mt_[0] = s;
    for (int j = 1; j < 624; j++) mt_[j] = 1812433253U * (mt_[j - 1] ^ (mt_[j - 1] >> 30)) + (uint32_t)j;
    index_ = 624;
}

void PyRandom::init_by_array(const uint32_t* key, int len) {
    init_genrand(19650218U);
    int i = 1, j = 0;
    int k = 624 > len ? 624 : len;
    for (; k; k--) {
        mt_[i] = (mt_[i] ^ ((mt_[i - 1] ^ (mt_[i - 1] >> 30)) * 1664525U)) + key[j] + (uint32_t)j;
        i++;
        j++;
        if (i >= 624) { mt_[0] = mt_[623]; i = 1; }
        if (j >= len) j = 0;
    }
    for (k = 623; k; k--) {
        mt_[i] = (mt_[i] ^ ((mt_[i - 1] ^ (mt_[i - 1] >> 30)) * 1566083941U)) - (uint32_t)i;
        i++;
        if (i >= 624) { mt_[0] = mt_[623]; i = 1; }
    }
    mt_[0] = 0x80000000U;
    index_ = 624;
}

PyRandom::PyRandom(uint32_t seed) {
    // random.seed(int): the key is the absolute value as 32-bit words, least significant first
    uint32_t key[1] = {seed};
    init_by_array(key, 1);
}

uint32_t PyRandom::genrand_uint32() {
    static const uint32_t mag01[2] = {0x0U, 0x9908b0dfU};
    if (index_ >= 624) {
        int kk;
        for (kk = 0; kk < 624 - 397; kk++) {
            uint32_t y = (mt_[kk] & 0x80000000U) | (mt_[kk + 1] & 0x7fffffffU);
            mt_[kk] = mt_[kk + 397] ^ (y >> 1) ^ mag01[y & 1U];
        }
        for (; kk < 623; kk++) {
            uint32_t y = (mt_[kk] & 0x80000000U) | (mt_[kk + 1] & 0x7fffffffU);
            mt_[kk] = mt_[kk + (397 - 624)] ^ (y >> 1) ^ mag01[y & 1U];
        }
        uint32_t y = (mt_[623] & 0x80000000U) | (mt_[0] & 0x7fffffffU);
        mt_[623] = mt_[396] ^ (y >> 1) ^ mag01[y & 1U];
        index_ = 0;
    }
    uint32_t y = mt_[index_++];
    y ^= (y >> 11);
    y ^= (y << 7) & 0x9d2c5680U;
    y ^= (y << 15) & 0xefc60000U;
    y ^= (y >> 18);
    return y;
}

double PyRandom::random() {
    uint32_t a = genrand_uint32() >> 5, b = genrand_uint32() >> 6;
    return (a * 67108864.0 + b) * (1.0 / 9007199254740992.0);
}

uint32_t PyRandom::getrandbits(int k) { return genrand_uint32() >> (32 - k); }

int PyRandom::randbelow(int n) {
    int k = 0;
    for (int v = n; v; v >>= 1) k++;            // n.bit_length()
    uint32_t r = getrandbits(k);
    while (r >= (uint32_t)n) r = getrandbits(k);
    return (int)r;
}

}  // namespace d4
