// CPython's random.Random (Mersenne Twister MT19937) for the seeded sampling control of
// test_controls.py: Random(int seed), random(), getrandbits(k <= 32), uniform(a, b), choice(n).
#pragma once
#include <cstdint>

namespace d4 {

class PyRandom {
public:
    explicit PyRandom(uint32_t seed);          // random.Random(seed) for a small non-negative int
    double random();                           // 53-bit float in [0, 1)
    uint32_t getrandbits(int k);               // 1 <= k <= 32
    double uniform(double a, double b) { return a + (b - a) * random(); }
    int randbelow(int n);                      // Random._randbelow_with_getrandbits
    // random.choice(seq) for a sequence of n items: the index
    int choice_index(int n) { return randbelow(n); }

private:
    uint32_t mt_[624];
    int index_ = 625;
    void init_genrand(uint32_t s);
    void init_by_array(const uint32_t* key, int len);
    uint32_t genrand_uint32();
};

}  // namespace d4
