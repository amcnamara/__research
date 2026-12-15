// Exhaust simple doubled visit words through order 12. Each chord occurs at
// one even and one odd position. Relabel the even positions 0,...,n-1.
// Build with clang++ -O3 -std=c++17; assertions are part of the replay.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdint>

using Mask = std::uint64_t;
constexpr int limit=12;
constexpr Mask bit(int i) { return Mask(1)<<i; }
int n, word[2*limit];
Mask adj[limit], used;
int generated, unsplit, strong, pairs, real;

bool strict_cuts(){
    // Only invoked on a surviving tour. Inspect every vertex partition.
    for(Mask side=2; side<bit(n); side+=2){
        int k=__builtin_popcountll(side);
        if(k<2 || n-k<2) continue;
        int cut=0;
        for(Mask x=side; x; x&=x-1)
            cut+=__builtin_popcountll(adj[__builtin_ctzll(x)]&~side);
        if(cut<6) return false;
    }
    return true;
}

struct Truth {
    int ask, other;
    int jump[limit], equal[limit];
    bool walk(int i,int y,int first){
        if(i==2*n) return y==0;
        int c=word[i];
        bool opening=jump[c]<0;
        for(int t=0;t<(opening?3:1);++t){
            int v=(y+(opening?t:3-jump[c]))%3;
            int x=(i%2?3-v:v)%3;
            if(i==other && x==first) continue;
            if(!opening && !equal[c] && (y+v)%3) continue;
            if(opening){
                jump[c]=t;
                equal[c]=((y+v)%3==0);
            }
            bool ok=walk(i+1,v,i==ask?x:first);
            if(opening) jump[c]=-1;
            if(ok) return true;
        }
        return false;
    }
    bool exists(){
        std::fill_n(jump,n,-1);
        return walk(0,0,-1);
    }
};

// Return the sets of still indistinguishable wire positions for every wire.
// The default pulse is zero. At the exceptional opening the pulse is one.
void sweep(Mask *same){
    int N=2*n;
    std::fill_n(same,N,bit(N)-1);
    for(int dir : {1,-1}) for(int p=0;p<N;++p){
        for(int exception=0;exception<n;++exception){
            int jump[limit],x[2*limit];
            std::fill_n(jump,n,-1);
            Mask rows[3]={};
            int y=0;
            bool ok=true;
            for(int i=0,j=p;i<N;++i,j=(j+dir+N)%N){
                int c=word[j];
                int d;
                if(jump[c]<0){
                    d=c==exception?1:y;
                    jump[c]=d;
                }else{
                    if(c==exception && (y+jump[c])%3){
                        ok=false;
                        break;
                    }
                    d=3-jump[c];
                }
                y=(y+d)%3;
                int u=dir==1?j:(j+N-1)%N;
                x[u]=(i%2?3-y:y)%3;
                rows[x[u]]|=bit(u);
            }
            if(!ok) continue;
            assert(y==0);
            for(int j=0;j<N;++j) same[j]&=rows[x[j]];
        }
        bool done=true;
        for(int i=0;i<N;++i) if(same[i]!=bit(i)){done=false;break;}
        if(done) return;
    }
}

void test(){
    ++generated;
    Mask same[2*limit];
    sweep(same);
    bool miss=false;
    for(int i=0;i<2*n;++i) if(same[i]!=bit(i)) miss=true;
    if(!miss) return;
    ++unsplit;
    bool high=strict_cuts();
    strong+=high;
    for(int i=0;i<2*n;++i) for(int j=i+1;j<2*n;++j) if(same[i]&bit(j)){
        ++pairs;
        Truth T{i,j,{},{}};
        if(!T.exists()) continue;
        ++real;
        std::printf("actual %d %d %d",i,j,int(high));
        for(int k=0;k<n;++k) std::printf(" %d",word[2*k+1]);
        std::printf("\n");
    }
}

void generate(int i,int shortest){
    if(i==n){test();return;}
    int j=(i+1)%n;
    Mask avoid=adj[i]|adj[j]|used|bit(i)|bit(j);
    for(int d=2;d<n;++d){
        if(d<shortest || n+1-d<shortest) continue;
        if(!i && 2*d>n+1) continue;
        int u=(i+d)%n;
        if(avoid&bit(u)) continue;
        word[2*i]=i;
        word[2*i+1]=u;
        adj[u]|=bit(i)|bit(j);
        adj[i]|=bit(u);
        adj[j]|=bit(u);
        used|=bit(u);
        generate(i+1,i?shortest:d);
        adj[u]^=bit(i)|bit(j);
        adj[i]^=bit(u);
        adj[j]^=bit(u);
        used^=bit(u);
    }
}

int main(){
    constexpr int target[]={0,0,0,0,0,1,2,12,75,656,6078,61909,693508};
    for(n=5;n<=limit;++n){
        generated=unsplit=strong=pairs=real=0;
        generate(0,0);
        assert(generated==target[n]);
        assert(strong==(n==12?2:0) && real==(n==12?4:0));
        std::printf("%d %d %d %d %d %d\n",n,generated,unsplit,strong,pairs,real);
        std::fflush(stdout);
    }
}
