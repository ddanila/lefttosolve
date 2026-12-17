// Exact search over all permutations inside one square on a fixed board.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

constexpr int M = 16;
using Row = array<int,M>;
using Matrix = array<Row,M>;
Matrix dist2, weight;
Row perm;
long long nodes;

// Hungarian algorithm. Labels and positions in the subproblem are indexed from 1.
int assignment(int n, const Matrix &cost, Row &match) {
    int u[M+1]{},v[M+1]{},p[M+1]{},way[M+1]{};
    for (int i=1;i<=n;++i) {
        p[0]=i;
        int j=0, slack[M+1];
        fill_n(slack,M+1,1000000000);
        bool seen[M+1]{};
        do {
            seen[j]=true;
            int k=p[j], delta=1000000000, next=0;
            for (int l=1;l<=n;++l) if (!seen[l]) {
                int t=cost[k-1][l-1]-u[k]-v[l];
                if (t<slack[l]) slack[l]=t, way[l]=j;
                if (slack[l]<delta) delta=slack[l], next=l;
            }
            for (int l=0;l<=n;++l) {
                if (seen[l]) u[p[l]]+=delta,v[l]-=delta;
                else slack[l]-=delta;
            }
            j=next;
        } while(p[j]);
        while(j) { p[j]=p[way[j]]; j=way[j]; }
    }
    for (int j=1;j<=n;++j) match[p[j]-1]=j-1;
    return -v[0];
}

// Linear costs include interactions with all positions already fixed.
// The remaining pair costs are counted twice in the lower bound.
bool search(int n, Row labels, Row cells, const Matrix &linear, int budget) {
    ++nodes;
    if (budget<=0) return false;
    if (!n) return true;
    Matrix cost{},w{},d{};
    for (int i=0;i<n;++i) {
        int k=0;
        for (int j=0;j<n;++j) if(i!=j) {
            w[i][k]=weight[labels[i]][labels[j]];
            d[i][k++]=dist2[cells[i]][cells[j]];
        }
        sort(w[i].begin(),w[i].begin()+k,greater<int>());
        sort(d[i].begin(),d[i].begin()+k);
    }
    for (int i=0;i<n;++i) for(int j=0;j<n;++j)
        cost[i][j]=inner_product(w[i].begin(),w[i].begin()+n-1,d[j].begin(),
                                  2*linear[labels[i]][cells[j]]);
    Row match;
    if (assignment(n,cost,match)>=2*budget) return false;
    int worst=-1, branch=0, total=0;
    for (int i=0;i<n;++i) {
        int a=labels[i], x=cells[match[i]];
        perm[a]=x;
        int value=2*linear[a][x];
        for(int j=0;j<n;++j) value+=weight[a][labels[j]]*dist2[x][cells[match[j]]];
        total+=value;
        int gap=value-cost[i][match[i]];
        if (gap>worst) worst=gap, branch=i;
    }
    if(total<2*budget) return true;
    int a=labels[branch];
    swap(labels[branch],labels[n-1]);
    for (int j=0;j<n;++j) {
        int x=cells[j];
        perm[a]=x;
        swap(cells[j],cells[n-1]);
        Matrix updated=linear;
        for(int k=0;k<n-1;++k) for(int l=0;l<n-1;++l)
            updated[labels[k]][cells[l]]+=weight[a][labels[k]]*dist2[x][cells[l]];
        if(search(n-1,labels,cells,updated,budget-linear[a][x])) return true;
        swap(cells[j],cells[n-1]);
    }
    return false;
}

int main() {
    int n;
    while(cin>>n) {
        vector<int> a(n*n);
        for(int &x:a) cin>>x;
        auto distance=[n](int i,int j) {
            int r=i/n-j/n,c=i%n-j%n;
            return r*r+c*c;
        };
        nodes=0;
        for(int r=0;r<=n-4;++r) for(int c=0;c<=n-4;++c) {
            Row seat,id;
            vector<bool> inside(n*n);
            for(int i=0;i<M;++i) {
                id[i]=i;
                seat[i]=(r+i/4)*n+c+i%4;
                inside[seat[i]]=true;
            }
            Matrix linear{};
            int target=0;
            // Subtracting one from every gcd removes a permutation invariant.
            for(int i=0;i<M;++i) {
                for(int j=0;j<M;++j) {
                    dist2[i][j]=distance(seat[i],seat[j]);
                    weight[i][j]=gcd(a[seat[i]],a[seat[j]])-1;
                    if(i<j) target+=dist2[i][j]*weight[i][j];
                }
                for(int k=0;k<n*n;++k) if(!inside[k]) {
                    int w=gcd(a[seat[i]],a[k])-1;
                    if(w) for(int j=0;j<M;++j) linear[i][j]+=w*distance(seat[j],k);
                }
                target+=linear[i][i];
            }
            if(search(M,id,id,linear,target)) {
                vector<int> result=a;
                for(int i=0;i<M;++i) result[seat[perm[i]]]=a[seat[i]];
                cout<<"candidate "<<n;
                for(int x:result) cout<<" "<<x;
                cout<<endl;
                return 0;
            }
        }
        cout<<n<<" "<<(n-3)*(n-3)<<" "<<nodes<<endl;
    }
    return 0;
}
