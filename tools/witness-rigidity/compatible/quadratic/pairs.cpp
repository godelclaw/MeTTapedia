// Exact enumeration with the derivative at the all-(1,0) sign centre fixed.
// Compile with a C++17 compiler. All coordinates in this program are ternary.
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <utility>
#include <cstdint>

namespace {
using namespace std;
using Line = array<int,9>;
using Quad = array<int,3>;
using Pair = pair<int,int>;
int plus3[9][9], scale[3][9];
int add(int u,int v) { return plus3[u][v]; }
int sm(int v,int a) { return scale[a%3][v]; }

// Each site's (x,y) is encoded by 3*(x-1)+y, with x-1 taken modulo three.
struct Row {
    Quad q;
    Line p;
    int legal=0, illegal=0;
};
vector<Row> rows(int r,int v) {
    vector<Row> out;
    for(int a=0;a<9;++a)for(int b=0;b<9;++b)for(int c=0;c<9;++c) {
        Row u{{a,b,c},{}};
        for(int i=0;i<9;++i) {
            int x=i/3,y=i%3;
            u.p[i]=add(add(sm(r,x),sm(v,y)),add(sm(a,x*x),add(sm(b,x*y),sm(c,y*y))));
            (i<7?u.legal:u.illegal)|=1<<u.p[i];
        }
        if(!(u.legal & u.illegal))out.push_back(u);
    }
    return out;
}
struct Term {int i,j; array<int,6561> mix;};
vector<Term> terms;
void init() {
    for(int i=0;i<9;++i)for(int j=0;j<9;++j)
        plus3[i][j]=(i/3+j/3)%3*3+(i%3+j%3)%3;
    for(int j=0;j<9;++j){ scale[0][j]=0;scale[1][j]=j;scale[2][j]=add(j,j); }
    for(int pass=0;pass<2;++pass)for(int i=1;i<9;++i)for(int j=1;j<9;++j) {
        if(int(i<7&&j<7)!=pass)continue;
        terms.emplace_back();
        auto &t=terms.back();t.i=i;t.j=j;
        for(int m=0;m<6561;++m) {
            int x=i/3,y=i%3,u=j/3,v=j%3;
            t.mix[m]=add(add(sm(m%9,x*u),sm(m/9%9,x*v)),
                         add(sm(m/81%9,y*u),sm(m/729,y*v)));
        }
    }
}
int search(Pair a,Pair b) {
    int found=0, mixed=0;
    uint64_t tries=0;
    const auto left=rows(a.first,a.second),right=rows(b.first,b.second);
    for(const auto &p:left)for(const auto &q:right){
        int good=p.legal|q.legal,bad=p.illegal|q.illegal;
        if(good&bad)continue;
        for(int m=0;m<6561;++m) {
            ++tries;
            int g=good,d=bad;
            for(const auto &t:terms) {
                int bit=1<<add(add(p.p[t.i],q.p[t.j]),t.mix[m]);
                (t.i<7 && t.j<7 ? g : d)|=bit;
                if(g&d)break;
            }
            if(g&d)continue;
            ++found;
            if(m)++mixed;
            if(found<=5) {
                cout<<"  model";
                for(int i:p.q)cout<<' '<<i;
                for(int i:q.q)cout<<' '<<i;
                cout<<" mixed "<<m<<" good mask "<<g<<" bad mask "<<d<<'\n';
            }
        }
    }
    cout<<"columns "<<a.first<<','<<a.second<<" and "<<b.first<<','<<b.second
        <<" checked "<<tries<<" separated "<<found<<" mixed "<<mixed<<'\n';
    assert(mixed==0);
    return found;
}
}
int main() {
    init();
    const int rr=search({1,0},{3,0});
    const int vr=search({0,1},{3,0});
    const int vv=search({0,1},{0,3});
    const int paired=search({1,3},{1,3});
    return rr==1 && vr==2 && vv==4 && paired==0 ? 0 : 1;
}
