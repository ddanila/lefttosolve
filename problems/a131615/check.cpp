#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>

// Keep the lowest 256 decimal digits in base 10^8.
constexpr uint32_t base = 100000000;
constexpr int limbs = 32;
using Digits = std::array<uint32_t, limbs>;

void multiply_by_three(Digits& value) {
    uint32_t carry = 0;
    for (auto& block : value) {
        const auto next = 3 * block + carry;
        carry = next / base;
        block = next % base;
    }
}

Digits multiply(const Digits& a, const Digits& b) {
    Digits result{};
    for (int i = 0; i < limbs; ++i) {
        uint64_t carry = 0;
        for (int j = 0; i + j < limbs; ++j) {
            const uint64_t next = uint64_t(a[i]) * b[j] + result[i + j] + carry;
            result[i + j] = next % base;
            carry = next / base;
        }
    }
    return result;
}

Digits power(uint32_t exponent) {
    Digits result{1}, factor{3};
    for (; exponent; exponent >>= 1) {
        if (exponent & 1) result = multiply(result, factor);
        factor = multiply(factor, factor);
    }
    return result;
}

int main(int argc, char** argv) {
    const uint32_t upper = argc > 1 ? std::stoul(argv[1]) : 1000000000;
    std::array<bool, 10000> has_seven{};
    for (unsigned n = 0; n < has_seven.size(); ++n)
        for (unsigned digits = n; digits; digits /= 10)
            has_seven[n] = has_seven[n] || digits % 10 == 7;

    uint32_t checked = 0, failures = 0, first_failure = UINT32_MAX;
    int max_limb = 0;
    constexpr uint32_t grain = 1000000;
    #pragma omp parallel for schedule(dynamic) reduction(+:checked,failures) reduction(min:first_failure) reduction(max:max_limb)
    for (uint32_t start = 40000; start <= upper; start += grain) {
        auto value = power(start);
        const uint32_t stop = std::min(upper, start + grain - 1);
        for (uint32_t k = start; k <= stop; ++k) {
            ++checked;
            int index = 0;
            while (index < limbs && !has_seven[value[index] % 10000] && !has_seven[value[index] / 10000])
                ++index;
            if (index == limbs) {
                ++failures;
                first_failure = std::min(first_failure, k);
            } else {
                max_limb = std::max(max_limb, index);
            }
            multiply_by_three(value);
        }
    }
    std::cout << "upper=" << upper << " checked=" << checked << " failures=" << failures
              << " max_digits_checked=" << 8 * (max_limb + 1) << '\n';
    if (failures != 0) std::cout << "first_failure=" << first_failure << '\n';
    return failures != 0;
}
