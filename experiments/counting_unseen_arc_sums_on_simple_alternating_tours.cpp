// Additional census on the same tour representatives as the prefix test.
// Build with clang++ -std=c++17 -O3; assertions must remain enabled.
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <algorithm>

using U=std::uint64_t;
constexpr int L=13;
constexpr U bit(int i){return U(1)<<i;}
int word[2*L],n;
U adj[L],used;
int total,partial,partial2,gaps,gaps2,strict,strict2;

struct Row{U a,b;};
Row plus3(Row x,Row y){
    return {(x.a&~(y.a|y.b))|(y.a&~(x.a|x.b))|(x.b&y.b),
            (x.b&~(y.a|y.b))|(y.b&~(x.a|x.b))|(x.a&y.a)};
}
int entry(Row r,int i){return int((r.a>>i)&1)-int((r.b>>i)&1);}
struct Space{
    int rank=0;
    Row rows[2*L]{};
    bool add(Row r){
        while(U a=r.a|r.b){
            int i=__builtin_ctzll(a);
            Row u=rows[i];
            if(!u.a){rows[i]=(r.a>>i&1)?r:Row{r.b,r.a};++rank;return true;}
            r=plus3(r,(r.a>>i&1)?Row{u.b,u.a}:u);
        }
        return false;
    }
    int count() const{
        int ans=0;
        for(int i=0;i<2*n;++i) for(int j=0;j<i;++j) for(int k=0;k<j;++k){
            bool gap=true;
            for(Row r:rows)
                if((entry(r,i)+entry(r,j)+entry(r,k))%3){gap=false;break;}
            ans+=gap;
        }
        return ans;
    }
};

bool strict_cuts(){
    for(U s=2;s<bit(n);s+=2){
        int k=__builtin_popcountll(s);
        if(k<2||n-k<2)continue;
        int d=0;
        for(U x=s;x;x&=x-1)d+=__builtin_popcountll(adj[__builtin_ctzll(x)]&~s);
        if(d<6)return false;
    }
    return true;
}

// Use signs of first residuals, not a test on interlacement alone.
void collect(Space &V,bool doubles){
    int N=2*n;
    for(int dir:{1,-1})for(int p=0;p<N;++p){
        Row delta[L]{},Y{},last[L]{},arc[2*L]{};
        U seen=0;
        for(int i=0,j=p;i<N;++i,j=(j+dir+N)%N){
            int c=word[j];
            if(!(seen&bit(c))){
                seen|=bit(c);
                delta[c]=plus3(Y,Row{bit(c),0});
                Y=plus3(Y,delta[c]);
            }else{
                last[c]=plus3(Y,delta[c]);
                Y=plus3(Y,Row{delta[c].b,delta[c].a});
            }
            arc[dir==1?j:(j+N-1)%N]=(i&1)?Row{Y.b,Y.a}:Y;
        }
        assert(!Y.a&&!Y.b);
        auto keep=[&](int a,int b,int t){
            Row R{};
            for(int j=0;j<N;++j){
                int x=(6+entry(arc[j],a)+t*entry(arc[j],b))%3;
                if(x==1)R.a|=bit(j);
                if(x==2)R.b|=bit(j);
            }
            V.add(R);
        };
        for(int i=0;i<n;++i){
            if(!doubles){
                if(!entry(last[i],i)) keep(i,0,0);
            }else for(int j=0;j<i;++j)for(int t:{-1,1}){
                if(!(entry(last[i],i)+t*entry(last[i],j))&&
                   !(entry(last[j],i)+t*entry(last[j],j))) keep(i,j,t);
            }
        }
        if(V.rank==n+1) return;
    }
}

struct Truth {
    int jump[L],ok[L];
    Row val{};
    Space V;
    void walk(int i,int y){
        if(V.rank==n+1)return;
        if(i==2*n){assert(y==0);V.add(val);return;}
        int c=word[i];
        bool enter=jump[c]<0;
        for(int k=0;k<(enter?3:1);++k){
            int z=(y+(enter?k:3-jump[c]))%3;
            if(enter){
                jump[c]=k;
                ok[c]=(z+y)%3==0;
            }else if(!ok[c]&&(z+y)%3)continue;
            auto old=val;
            int x=(i%2?3-z:z)%3;
            if(x==1) val.a|=bit(i);
            if(x==2) val.b|=bit(i);
            walk(i+1,z);
            val=old;
            if(enter)jump[c]=-1;
        }
    }
    int count(){
        std::fill_n(jump,n,-1);
        V.add(Row{bit(2*n)-1,0});
        walk(0,0);
        return V.count();
    }
};

void test(){
    ++total;
    Space V;
    V.add(Row{bit(2*n)-1,0}); // Common translation.
    collect(V,false);
    if(V.rank==n+1)return;
    ++partial;
    int a=V.count();
    gaps+=a;
    if(a&&strict_cuts())++strict;
    collect(V,true);
    if(V.rank==n+1)return;
    ++partial2;
    int b=V.count();
    gaps2+=b;
    if(b&&strict_cuts())++strict2;
    if(b&&strict_cuts()){
        for(int i=0;i<n;++i) assert(word[2*i+1]==(i+2)%n);
        assert(n%3 && b==n);
    }
    Truth R;
    int remain=R.count();
    // Every generated column is a genuine solution. Equality of ranks
    // after including the common translation suffices for all linear probes.
    assert(V.rank==R.V.rank && b==remain);
}

void generate(int i,int shortest){
    if(i==n){test();return;}
    int j=(i+1)%n;
    U avoid=adj[i]|adj[j]|used|bit(i)|bit(j);
    for(int d=2;d<n;++d){
        if(d<shortest||n+1-d<shortest||(!i&&2*d>n+1))continue;
        int u=(i+d)%n;
        if(avoid&bit(u))continue;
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
    constexpr int target[]={0,0,0,0,0,1,2,12,75,656,6078,61909,693508,8454971};
    for(n=5;n<=L;++n){
        total=partial=partial2=gaps=gaps2=strict=strict2=0;
        generate(0,0);
        assert(total==target[n]);
        std::printf("%d %d %d %d %d %d %d %d\n",n,total,partial,gaps,strict,partial2,gaps2,strict2);
        std::fflush(stdout);
    }
}
