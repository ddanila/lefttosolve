// Build with -lgmpxx -lgmp. Leaves store generations in chronological order.
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <vector>

constexpr unsigned count = 4096;
std::vector<mpz_class> tree(2 * count);

// prefix is congruent to the product of all earlier leaves modulo tree[i].
bool check(unsigned i, const mpz_class& prefix) {
  if (i < count) {
    if (!check(2*i, prefix % tree[2*i])) return false;
    return check(2*i+1, (prefix * tree[2*i]) % tree[2*i+1]);
  }
  mpz_class x = tree[i], d;
  while (x > 1) {
    mpz_gcd(d.get_mpz_t(), x.get_mpz_t(), prefix.get_mpz_t());
    if (d == 1) return true;
    x /= d;
  }
  std::cout << "No new prime at generation " << i-count << '\n';
  return false;
}

int main() {
  mpz_class x = 15;
  for (unsigned n = 0; n < count; ++n) {
    assert(mpz_sizeinbase(x.get_mpz_t(), 2) == 4 + 2*n);
    if (n == 17) assert(x == mpz_class("143881404513"));
    tree[count+n] = x;
    mpz_class y = x << 1, z = x << 2;
    // Exactly one live row. Exclude triples from odd parity.
    x = (x ^ y ^ z) & ~(x & y & z);
  }
  for (unsigned i = count-1; i > 0; --i)
    tree[i] = tree[2*i] * tree[2*i+1];
  if (!check(1, 1)) return 1;
  std::cout << "New prime at every generation from 0 through " << count-1 << '\n';
}
