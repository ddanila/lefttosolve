#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
// Enumerate the full-rank positive circuits that could compete with
// the 153-side Gaussian polygon at radius 5^3 * 17^3 * 181^2.
// Lower-rank circuits have at most 54 entries and are excluded analytically.
using V=std::array<int,3>;
long long norm(V v) {
    long long n=1;
    const int primes[]={5,17,181};
    for(int j=0;j<3;++j) for(int i=0;i<std::abs(v[j]);++i) n*=primes[j];
    return n;
}
int det(V a,V b,V c) {
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);
}
int main() {
    std::vector<V> vs;
    for(int x=-3;x<=3;++x) for(int y=-3;y<=3;++y) for(int z=-2;z<=2;++z)
        if(x||y||z) vs.push_back({x,y,z});
    std::vector<std::pair<long long, V>> short_vectors;
    for (int x = -7; x <= 7; ++x)
        for (int y = -4; y <= 4; ++y)
            for (int z = -2; z <= 2; ++z) {
                V v{x, y, z};
                const auto denominator = norm(v);
                if (denominator > 1 && denominator <= 265625)
                    short_vectors.emplace_back(denominator, v);
            }
    std::sort(short_vectors.begin(), short_vectors.end());
    std::set<long long> candidates;
    long long count=0;
    int longest=0;
    for(unsigned a=0;a<vs.size();++a) for(unsigned b=a+1;b<vs.size();++b)
      for(unsigned c=b+1;c<vs.size();++c) {
        const int outer=-det(vs[a],vs[b],vs[c]);
        if(!outer) continue;
        for(unsigned d=c+1;d<vs.size();++d) {
          const int s=outer>0?1:-1;
          int u=s*det(vs[b],vs[c],vs[d]);
          if(u<=0) continue;
          int v=-s*det(vs[a],vs[c],vs[d]);
          if(v<=0) continue;
          int w=s*det(vs[a],vs[b],vs[d]);
          if(w<=0) continue;
          const int q=std::abs(outer);
          const int index = std::gcd(std::gcd(u, v), std::gcd(w, q));
          int m = (u + v + w + q) / index;
          longest=std::max(longest,m);
          // The winding in quadrants has the same parity as the length.
          // To compete requires density at least 153/2.
          if(m < (m%2?77:154)) continue;
          ++count;
          const std::array<V,4> cols={vs[a],vs[b],vs[c],vs[d]};
          bool found = false;
          for (const auto& [denominator, vector] : short_vectors) {
            bool in_lattice = true;
            for (int i = 0; i < 4; ++i)
              for (int j = i + 1; j < 4; ++j)
                if (det(vector, cols[i], cols[j]) % index)
                    in_lattice = false;
            if (in_lattice) {
                candidates.insert(denominator);
                found = true;
                break;
            }
          }
          if (!found) {
              std::cerr << "Missing lattice vector for a qualifying circuit\n";
              return 1;
          }
        }
      }
    std::cout<<"longest "<<longest<<" qualifying "<<count<<" distinct "<<candidates.size()<<" largest "<<*candidates.rbegin()<<"\n";
    for(auto v:candidates) std::cout<<v<<" ";
    std::cout<<"\n";
}
