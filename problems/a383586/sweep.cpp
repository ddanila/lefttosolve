// Independent computational check of the decreasing-minimum scheme in Sweep.lean.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using State = std::array<unsigned,4>;
using Word = std::uint64_t;

struct Slice {
  std::vector<unsigned> base;
  std::vector<Word> words;

  // For odd a,b the first stored c is b+1, then b+3, ...
  void allocate(unsigned s, unsigned a) {
    unsigned size = 0;
    for (unsigned b=a; a+3*b<=s; ++b) {
      base.push_back(size);
      size += ((s-a-b)/2-b+1) >> (a & b & 1);
    }
    words.resize((size+63)/64);
  }
  unsigned rank(unsigned a, unsigned b, unsigned c) const {
    assert(!((a & b & c) & 1));
    return base[b-a] + ((c-b) >> (a & b & 1));
  }
  bool get(unsigned a, unsigned b, unsigned c) const {
    auto i = rank(a,b,c);
    return (words[i/64] >> (i%64)) & 1;
  }
  void set(unsigned a, unsigned b, unsigned c) {
    auto i = rank(a,b,c);
    words[i/64] |= Word(1) << (i%64);
  }
};

// Independent labeled recursion. No sorting, pruning by parity or table lookup.
bool direct(State v, unsigned d) {
  for (auto x : v) if (!x) return true;
  if (!d) return false;
  for (unsigned i=0; i<4; ++i)
    for (unsigned j=0; j<4; ++j)
      if (i!=j && v[i]<=v[j]) {
        State w = v;
        w[j] -= v[i];
        w[i] *= 2;
        if (direct(w,d-1)) return true;
      }
  return false;
}

bool reachable(const std::vector<Slice>& old, State v) {
  if (!v[0] || v[0]==v[1] || v[1]==v[2] || v[2]==v[3]) return true;
  for (unsigned i=0; i<3; ++i)
    for (unsigned j=i+1; j<4; ++j) {
      State w = v;
      w[j] -= v[i];
      w[i] *= 2;
      if (w[1]<w[0]) std::swap(w[1],w[0]);
      if (w[3]<w[2]) std::swap(w[3],w[2]);
      if (w[2]<w[0]) std::swap(w[2],w[0]);
      if (w[3]<w[1]) std::swap(w[3],w[1]);
      if (w[2]<w[1]) std::swap(w[2],w[1]);
      assert(w[0]<=2*v[0]);
      if (old[w[0]].get(w[0],w[1],w[2])) return true;
    }
  return false;
}

bool verify(unsigned s, unsigned depth, bool test=false) {
  std::vector<Slice> old;
  for (unsigned d=0; d<=depth; ++d) {
    std::vector<Slice> next;
    if (d<depth) next.resize(s/4+1);
    Word reached=0, total=0;
    State missing{};
    for (int first=int(s/4); first>=0; --first) {
      unsigned a=first;
      while (old.size()>2*a+1) old.pop_back();
      if (d<depth) next[a].allocate(s,a);
      for (unsigned b=a; a+3*b<=s; ++b) {
        for (unsigned c=b; a+b+2*c<=s; ++c) {
          State v{a,b,c,s-a-b-c};
          bool yes = d ? reachable(old,v) : a==0;
          if (test && yes!=direct(v,d)) {
            std::cerr << "Mismatch at " << s << " depth " << d << '\n';
            return false;
          }
          ++total;
          if (yes) {
            ++reached;
            if (d<depth && !(a & b & c & 1)) next[a].set(a,b,c);
          } else missing=v;
        }
      }
    }
    if (!test) {
      std::cout << s << " depth " << d << " reached " << reached << "/" << total;
      if (reached<total) {
        std::cout << " missing";
        for (auto x : missing) std::cout << ' ' << x;
      }
      std::cout << std::endl;
      if ((d==depth)!=(reached==total)) return false;
    }
    old=std::move(next);
  }
  return true;
}

int main(int argc, char** argv) {
  if (argc!=2) return 2;
  std::string arg=argv[1];
  if (arg=="test") {
    for (unsigned s=2; s<=64; s+=2) if (!verify(s,5,true)) return 1;
    return 0;
  }
  for (auto [s,d] : {std::pair{1180,7}, {2876,8}, {6880,9}, {17496,10}})
    if (arg==std::to_string(s)) return verify(s,d) ? 0 : 1;
  return 2;
}
