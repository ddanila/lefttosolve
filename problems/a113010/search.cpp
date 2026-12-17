// Search OeisA113010.conjecture.R1.H1. Build with -lgmpxx -lgmp.
#include <cmath>
#include <gmpxx.h>
#include <iostream>

int main() {
  mpz_class lo = 10, a;
  unsigned tested = 0, passed = 0;
  for (unsigned k = 3; k <= 100000; ++k) {
    lo *= 10;
    // The logarithm is only a starting guess. Find the first power in
    // [10^(k-1), infinity) using exact comparisons in both directions.
    unsigned s = (k - 1) / std::log10(double(k));
    mpz_ui_pow_ui(a.get_mpz_t(), k, s);
    while (a >= lo) {
      a /= k;
      --s;
    }
    while (a < lo) {
      a *= k;
      ++s;
    }
    for (; a < 10 * lo; a *= k, ++s) {
      ++tested;
      if (a % 9 != s % 9) continue;
      ++passed;
      unsigned sum = 0;
      for (char c : a.get_str()) sum += c - '0';
      if (sum == s) std::cout << "match " << k << " " << s << '\n';
    }
  }
  std::cout << tested << " candidates " << passed << " survived mod 9\n";
}
