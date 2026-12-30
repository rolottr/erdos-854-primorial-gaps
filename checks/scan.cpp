#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr int primes[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31};

// Bit j in block i represents the odd integer 128*i + 2*j + 1.
// Each odd modulus m gives a pattern repeating after m blocks.
std::vector<Word> pattern(int m) {
    std::vector<Word> masks(m);
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < 64; ++j)
            if (std::gcd(128*i + 2*j + 1, m) == 1)
                masks[i] |= Word{1} << j;
    return masks;
}

void scan(int k) {
    int moduli[] = {1, 1, 1};
    Word period = 2, phi = 1;
    for (int i = 1; i < k; ++i) {
        period *= primes[i];
        phi *= primes[i] - 1;
        moduli[i <= 5 ? 0 : i <= 7 ? 1 : 2] *= primes[i];
    }
    const auto a = pattern(moduli[0]), b = pattern(moduli[1]), c = pattern(moduli[2]);
    Word prev = 1, largest = 0, witness = 0, seen = 0, count = 0;
    auto visit = [&](Word x) {
        Word gap = x - prev;
        if (gap == 0 || gap % 2 || gap >= 128)
            throw std::runtime_error("gap outside bitmask range");
        seen |= Word{1} << (gap / 2);
        if (gap > largest) {
            largest = gap;
            witness = prev;
        }
        prev = x;
    };

    // Reflection sends the lower half onto the upper half in reverse order.
    // The central pair is adjacent. There is no wraparound pair.
    const Word half = period / 2;
    for (Word i = 0; i * 128 < half; ++i) {
        Word mask = a[i % a.size()] & b[i % b.size()] & c[i % c.size()];
        while (mask) {
            Word x = i * 128 + 2 * std::countr_zero(mask) + 1;
            if (x >= half) break;
            if (x != 1) visit(x);
            ++count;
            mask &= mask - 1;
        }
    }
    if (count * 2 != phi) throw std::runtime_error("totient mismatch");
    visit(period - prev);
    std::cout << k << ' ' << largest << ' ' << witness << ' ' << seen << std::endl;
}

int main() {
    for (int k = 2; k <= 11; ++k) scan(k);
}
