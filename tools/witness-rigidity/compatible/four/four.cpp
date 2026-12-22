// Normalized maps x -> x + Q(x) on four trits with at most 16 values.
// The four digits, least significant first, are basis coordinates.
// See README for the active-direction reduction and the 90 profiles.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>

constexpr int D=81;
int plusTable[D][D],neg[D];

int add(int a,int b){return plusTable[a][b];}
int sub(int a,int b){return add(a,neg[b]);}
int scale(int t,int a){return t==0 ? 0 : t==1 ? a : neg[a];}
int digit(int x, int w){return x/w%3;}

using Map=std::array<int,4>;

int evaluate(const Map& m,int x){
    int u=0;
    for (int i=0;i<4;i++,x/=3) u=add(u,scale(x%3,m[i]));
    return u;
}

struct Mask {
    uint64_t lo, hi;
    void put(int x){
        if (x<64) lo|=uint64_t(1)<<x; else hi|=uint64_t(1)<<(x-64);
    }
    int size() const { return __builtin_popcountll(lo)+__builtin_popcountll(hi); }
    Mask operator|(Mask b)const{return {lo|b.lo,hi|b.hi};}
};

Mask C[D][D];
constexpr int limit=16;
uint64_t total=0, rankOne=0, rankTwo=0, cases=0;
constexpr int i=3, j=9, k=27;

// Recover the multiplication matrices from six square values.
// In characteristic three, xy = x^2 + y^2 - (x+y)^2.

bool associates(Map m,int a,int b,int c,int d,int e,int f){
    int basis[]={1,i,j,k};
    Map L[4];
    L[0]=m;
    for(int r=1;r<4;r++) L[r][0]=evaluate(m,basis[r]);
    L[1][1]=a;
    L[1][2]=L[2][1]=sub(add(a,b),c);
    L[1][3]=L[3][1]=sub(add(a,d),e);
    L[2][2]=b;
    L[2][3]=L[3][2]=sub(add(b,d),f);
    L[3][3]=d;
    for(int x=0;x<4;x++)for(int y=0;y<x;y++)for(int z=0;z<4;z++){
        if(evaluate(L[x],L[y][z])!=evaluate(L[y],L[x][z])) return false;
    }
    return true;
}
uint64_t visits[7];

void test(Map m, int rank, int weight) {
    ++cases;
    // M is the multiplication by the first basis vector.
    // The points ±x + t e0 have f-value Q(x) ±x + t e0 + t^2 M(e0) ± 2t M(x).
    for (int x=0;x<D;x+=3) {
        int y=evaluate(m,x);
        for (int q=0;q<D;q++) {
            Mask w{};
            for(int s:{1,2})for(int t=0;t<3;t++){
                int z=add(q,scale(s,x));
                z=add(z,add(t,scale(t*t%3,m[0])));
                w.put(add(z,scale(2*s*t%3,y)));
            }
            C[x][q]=w;
        }
    }
    std::fill_n(visits,7,0);
    Mask init=C[0][0];
    int ij=add(i,j), i_j=sub(i,j), ki=add(k,i), k_i=sub(k,i), kj=add(k,j), k_j=sub(k,j);
    // a,b,c,d,e,f are Q at i,j,i+j,k,k+i,k+j respectively.
    // Once a set of input points is determined its colors cannot be lost.
    for(int a=0;a<D;a++){
        Mask A=init|C[i][a];
        if(A.size()>limit) continue;
        visits[0]++;
        for(int b=0;b<D;b++){
            Mask B=A|C[j][b];
            if(B.size()>limit) continue;
            visits[1]++;
            for(int c=0;c<D;c++){
                Mask H=B|C[ij][c]|C[i_j][neg[add(add(a,b),c)]];
                if(H.size()>limit) continue;
                visits[2]++;
                for(int d=0;d<D;d++){
                    Mask I=H|C[k][d];
                    if(I.size()>limit) continue;
                    visits[3]++;
                    for(int e=0;e<D;e++){
                        Mask J=I|C[ki][e]|C[k_i][neg[add(add(a,d),e)]];
                        if(J.size()>limit) continue;
                        visits[4]++;
                        for(int f=0;f<D;f++){
                            Mask K=J|C[kj][f]|C[k_j][neg[add(add(b,d),f)]];
                            if(K.size()>limit) continue;
                            visits[5]++;
                            // The last four lines are represented by k ± i ± j.
                            for(int s:{1,2})for(int t:{1,2}){
                                int x=add(k,add(scale(s,i),scale(t,j)));
                                int q=add(d,add(a,b));
                                q=add(q,scale(s,sub(e,add(a,d))));
                                q=add(q,scale(t,sub(f,add(b,d))));
                                q=add(q,scale(s*t%3,sub(c,add(a,b))));
                                K=K|C[x][q];
                            }
                            if(K.size()<=limit){
                                visits[6]++;
                                total++;
                                if(K.size()!=16 || !associates(m,a,b,c,d,e,f)){
                                    std::cerr << "Unexpected image or product in case " << cases
                                              << " with coefficients " << a << " " << b << " "
                                              << c << " " << d << " " << e << " " << f << "\n";
                                    std::exit(1);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    (rank==1 ? rankOne : rankTwo) += weight*visits[6];
}

int main(){
    for(int a=0;a<D;a++){
        for(int b=0;b<D;b++){
            for(int w=1;w<D;w*=3)plusTable[a][b]+=w*((digit(a,w)+digit(b,w))%3);
        }
        neg[a]=add(a,a);
    }
    // Rank two. Choose e0,e1 spanning the range and adapt e2,e3
    // to the map modulo the span of the first two columns.
    for(int a=0;a<9;a++)for(int b=0;b<9;b++){
        if(a==0 && b==0) {
            test({0,0,1,3},2,48);
        } else if(a==0 || b==0 || a==b || a==neg[b]){
            test({a,b,(std::max(a,b)<3 ? 3 : 1),0},2,72);
        } else {
            test({a,b,0,0},2,81);
        }
    }
    // Rank one. The range is the line of e0.
    for(int a=0;a<3;a++)for(int b=0;b<3;b++){
        if(a==0 && b==0) test({0,0,1,0},1,8);
        else test({a,b,0,0},1,9);
    }
    // 80 choices for the marked direction, then 13 possible planes.
    uint64_t one=80*rankOne, two=80*13*rankTwo;
    std::cout << cases << " profiles, " << total << " normalized minima\n"
              << one << " rank-one and " << two << " rank-two marked minima\n";
    constexpr uint64_t group=80*78*72*54;
    if(cases!=90 || total!=82251) return 2;
    if(one!=8*(group/24)+6*(group/4)+4*(group/8)) return 3;
    if(two!=24*(group/24)+18*(group/4)+16*(group/8)) return 4;
    return 0;
}
