// Read the planar_code duals of plantri -m4 triangulations.
// For each graph recover a Hamiltonian cycle, then check it against the input.
#include <array>
#include <bit>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <string>

using Mask = std::uint32_t;
using Rows = std::array<Mask,32>;
using Path = std::array<unsigned,32>;

static Mask one(unsigned i) { return Mask(1) << i; }
static Mask all(unsigned n) { return ~Mask(0) >> (32-n); }
static void require(bool good, const char* why) {
    if (!good) throw std::runtime_error(why);
}

static bool verify(const Rows& adj, unsigned n, const Path& p) {
    Mask seen = 0;
    for (unsigned j = 0; j < n; ++j) {
        unsigned v = p[j], w = p[(j+1)%n];
        if (v >= n || w >= n || (seen & one(v)) || !(adj[v] & one(w)))
            return false;
        seen |= one(v);
    }
    return seen == all(n);
}

// The unvisited neighbours of internal path vertices have lost edges.
// In a cubic graph an unvisited vertex cannot afford to lose two.
static bool search(const Rows& adj, Path& p, unsigned len, Mask unused, Mask lost) {
    unsigned v = p[len-1];
    if (!unused) return adj[v] & one(0);
    if (!(unused & adj[0])) return false;
    Mask choices = adj[v] & unused;
    while (choices) {
        auto w = unsigned(std::countr_zero(choices));
        choices &= choices-1;
        Mask rest = unused ^ one(w);
        Mask drop = len > 1 ? adj[v] & rest : 0;
        if (drop & lost) continue;
        p[len] = w;
        if (search(adj,p,len+1,rest,lost | drop)) return true;
    }
    return false;
}

static void controls() {
    // The pentagonal prism and the Petersen graph differ in the inner step.
    for (int step : {1,2}) {
        Rows a{};
        auto edge = [&](unsigned i, unsigned j) { a[i] |= one(j); a[j] |= one(i); };
        for (int i=0; i<5; ++i) {
            edge(i,(i+1)%5);
            edge(5+i,5+(i+step)%5);
            edge(i,5+i);
        }
        Path p{};
        bool ok = search(a,p,1,all(10)^1,0);
        require(ok == (step == 1),"control graph");
        if (ok) {
            require(verify(a,10,p),"control cycle");
            p[3] = p[2];
            require(!verify(a,10,p),"accepted a repeated vertex");
        }
    }
}

int main(int argc, char** argv) try {
    constexpr unsigned counts[] = {1,2,5,12,34,130,525,2472,12400,65619,357504,1992985};
    require(argc == 2,"supply dual order (10,12,...,32)");
    const unsigned n = std::stoul(argv[1]);
    require(10 <= n && n <= 32 && n%2 == 0,"wrong order");
    controls();
    std::ios::sync_with_stdio(false);
    constexpr char header[] = ">>planar_code<<";
    char h[sizeof(header)-1];
    require(std::cin.read(h,sizeof h) && !std::memcmp(h,header,sizeof h),"header");
    unsigned total = 0;
    while (true) {
        const int size = std::cin.get();
        if (size == EOF) break;
        require(unsigned(size) == n,"wrong dual order");
        unsigned char data[4*32];
        require(bool(std::cin.read(reinterpret_cast<char*>(data),4*n)),"short record");
        Rows adj{};
        for (unsigned v=0; v<n; ++v) {
            for (unsigned j=0; j<3; ++j) {
                unsigned w = unsigned(data[4*v+j])-1;
                require(w < n && w != v && !(adj[v] & one(w)),"edge");
                adj[v] |= one(w);
            }
            require(data[4*v+3] == 0,"degree");
        }
        for (unsigned v=0; v<n; ++v) {
            for (unsigned j=0; j<3; ++j) {
                unsigned w = data[4*v+j]-1;
                require(adj[w] & one(v),"asymmetry");
                require(!(adj[w] & adj[v]),"triangle");
            }
        }
        Path path{};
        require(search(adj,path,1,all(n)^1,0),"no cycle");
        require(verify(adj,n,path),"invalid cycle");
        ++total;
    }
    require(std::cin.eof() && !std::cin.bad(),"stream failure");
    require(total == counts[(n-10)/2],"wrong number of graphs");
    std::cout << n << " vertices: " << total << " cycles checked\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "error: " << e.what() << '\n';
    return 1;
}
