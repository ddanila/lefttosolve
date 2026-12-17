#define main run_boards
#include "blocks.cpp"
#undef main
#include <cassert>
#include <random>

int main() {
    mt19937 gen(261176);
    for(int n=1;n<=8;++n) for(int sample=0;sample<50;++sample) {
        Row id{};
        Matrix linear{};
        for(int i=0;i<n;++i) {
            id[i]=i;
            for(int j=0;j<n;++j) linear[i][j]=gen()%40;
            for(int j=0;j<i;++j) {
                weight[i][j]=weight[j][i]=gen()%9;
                dist2[i][j]=dist2[j][i]=gen()%19;
            }
        }
        auto score=[&](Row p) {
            int value=0;
            for(int i=0;i<n;++i) {
                value+=linear[i][p[i]];
                for(int j=0;j<i;++j) value+=weight[i][j]*dist2[p[i]][p[j]];
            }
            return value;
        };
        Row p=id;
        int best=score(p);
        while(next_permutation(p.begin(),p.begin()+n)) best=min(best,score(p));
        assert(!search(n,id,id,linear,best));
        assert(search(n,id,id,linear,best+1));
        assert(score(perm)==best);
        p=perm;
        sort(p.begin(),p.begin()+n);
        assert(equal(p.begin(),p.begin()+n,id.begin()));
    }
    cout<<"400 cases passed"<<endl;
}
