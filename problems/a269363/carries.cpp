// Reachability check for A269363.Carry.UpperTest. Encode (c,i,j) as 4*c+2*i+j.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

int main(int argc, char **argv) {
  const int limit = argc == 2 ? std::atoi(argv[1]) : 65536;
  if (limit < 4 || limit > 10000000) return 2;
  std::vector<int> seen(4*limit), todo;
  int tested=0, hardest=0, maxVisited=0;
  for (int base=2; base<limit; base*=2) {
    for (int q=3*base/2; q<2*base && q<=limit; ++q) {
      if (q%4 != 1) continue;
      ++tested;
      todo.clear();
      todo.push_back(q-1);
      seen[q-1]=q;
      bool hit=false;
      for (size_t pos=0; pos<todo.size() && !hit; ++pos) {
        const int state=todo[pos], c=state/4, i=state/2%2, j=state%2;
        for (int a=0; a+i<=1; ++a) {
          const int t=c+q*a, b=t%2;
          if (j+b>1) continue;
          if (t/2==0) {hit=true; break;}
          const int next=4*(t/2)+2*a+b;
          if (seen[next]!=q) {seen[next]=q;todo.push_back(next);}
        }
      }
      if (!hit) {std::cout << "No quotient at " << q << '\n';return 1;}
      if (int(todo.size())>maxVisited) {maxVisited=int(todo.size());hardest=q;}
    }
  }
  std::cout << "Through " << limit << ": " << tested << " passed, largest search "
            << maxVisited << " states at q=" << hardest << '\n';
}
