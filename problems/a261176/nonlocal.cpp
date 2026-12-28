// Minimum change over permutations moving at most five cells of a Delacorte board.
// Input is one row per board, side length followed by the labels in row order.
// Output is side, score, minimum changes for 2, 3, 4-cycles and pairs of swaps,
// then best strict 5-label change (zero when absent) and two search counts.
#include "nonlocal.hpp"

int main() {
    static delacorte::Board problem;
    int n;
    while (std::cin >> n) {
        if (n<2 || n>delacorte::limit) return 2;
        std::vector<int> grid(n*n);
        for (int& v : grid) if (!(std::cin >> v)) return 2;
        problem.load(n,grid);
        auto vals=problem.minima();
        auto base=problem.score(grid);
        std::cout << n << ' ' << base;
        for (int v : vals) std::cout << ' ' << v;
        auto five=problem.five();
        std::cout << ' ' << five.best << ' ' << five.five_paths << ' ' << five.mixed_paths << std::endl;
        int best=*std::min_element(vals.begin(),vals.end());
        if (int delta=std::min(best,five.best); delta<0) {
            auto out=best<=five.best ? problem.witness(best) : five.apply(grid);
            if (problem.score(out)!=base+delta) throw std::logic_error("bad cost");
            std::cout << "improved " << n;
            for (int i : out) std::cout << ' ' << i;
            std::cout << std::endl;
        }
    }
    return std::cin.eof() ? 0 : 2;
}
