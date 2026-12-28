// Print the score and four strict changes, followed by search counts.
#include "six.hpp"
int main() {
    static delacorte::SixBoard board;
    int side;
    while (std::cin >> side) {
        if (side<2 || side>delacorte::limit) return 2;
        std::vector<int> grid(side*side);
        for (int& v : grid) if (!(std::cin >> v)) return 2;
        board.load(side,grid);
        auto base=board.score(grid);
        auto results=board.six();
        std::cout << side << ' ' << base;
        for (const auto& r : results) std::cout << ' ' << r.best;
        for (const auto& r : results) std::cout << ' ' << r.count;
        std::cout << std::endl;
        for (const auto& r : results) if (r.best<0) {
            auto out=r.apply(grid);
            if (board.score(out)!=base+r.best) throw std::logic_error("bad cost");
            std::cout << "improved " << side;
            for (int i : out) std::cout << ' ' << i;
            std::cout << std::endl;
        }
    }
    return std::cin.eof() ? 0 : 2;
}
