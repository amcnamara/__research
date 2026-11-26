// Finite local certificates for Schur elimination of three exceptional six-bit quadratic orbits.
// Compile with c++ -O2 -std=c++17 experiments/quadratic_orbit_cycles.cpp -o /tmp/pnp-orbit-cycles
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <vector>

using Words = std::vector<int>;
using Triple = std::array<int, 3>;

int parity(int x) { return __builtin_parity(unsigned(x)); }
int bit(int x, int i) { return (x >> i) & 1; }

struct Basis {
    std::array<int, 18> pivots{};
    int size = 0;

    bool add(int v) {
        while (v) {
            int j = 31 - __builtin_clz(unsigned(v));
            if (!pivots[j]) { pivots[j] = v; ++size; return true; }
            v ^= pivots[j];
        }
        return false;
    }

    Words kernel() const {
        Words cols;
        for (int j = 0; j < 18; ++j) if (!pivots[j]) {
            int x = 1 << j;
            for (int i = j+1; i < 18; ++i) if (parity(pivots[i] & x)) x |= 1 << i;
            cols.push_back(x);
        }
        return cols;
    }
};

Words span(const Words &basis) {
    Words out{0};
    for (int v : basis) {
        int size = int(out.size());
        for (int j = 0; j < size; ++j) out.push_back(out[j] ^ v);
    }
    return out;
}

// Each linear map from six physical coordinates to three outputs is stored as three six-bit rows.
int evaluate(int map, int x) {
    return parity(map & x) | (parity((map >> 6) & x) << 1) | (parity((map >> 12) & x) << 2);
}
int transpose(int map, int h) {
    int result = 0;
    for (int i = 0; i < 3; ++i) if (bit(h, i)) result ^= (map >> (6*i)) & 63;
    return result;
}
int outer(int h, int v) {
    int result = 0;
    for (int i = 0; i < 3; ++i) if (bit(h, i)) result |= v << (6*i);
    return result;
}
int map_rank(int map) {
    Basis basis;
    for (int i = 0; i < 3; ++i) basis.add((map >> (6*i)) & 63);
    return basis.size;
}
int image_word(int map) {
    for (int i = 0; i < 6; ++i) if (int v = evaluate(map, 1<<i)) return v;
    return 0;
}
int rank3(Triple m) {
    Basis b;
    for (int x : m) b.add(x);
    return b.size;
}

struct Chart {
    Triple domain, derivative;
    int kernel = 0, cokernel = 0;
};

struct Model {
    int label;
    std::vector<Chart> charts;
    std::array<Words, 8> kernel_directions;
    std::array<int, 64> bad{};  // Bit b tests failure of all pure evaluations at (a,b).
    std::array<Words, 64> annihilator;

    Model(int name, Triple coefficients, std::array<int, 6> exceptional_cols) : label(name) {
        std::array<int, 64> f{};
        int exceptional = 0;
        for (int i = 0; i < 6; ++i) exceptional ^= outer(exceptional_cols[i], 1<<i);
        for (int x = 0; x < 64; ++x) {
            int monomials = 0, k = 0;
            for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j, ++k)
                if (bit(x,i) && bit(x,j)) monomials |= 1<<k;
            for (int j = 0; j < 3; ++j) f[x] |= parity(monomials & coefficients[j]) << j;
        }
        // A unique echelon-free enumeration: a,b,c are successively the smallest span elements
        // outside the previous span.
        std::vector<Triple> planes;
        for (int a = 1; a < 64; ++a) for (int b = a+1; b < 64; ++b) {
            if ((a^b) < b || (f[a]^f[b]^f[a^b])) continue;
            for (int c = b+1; c < 64; ++c) {
                if (std::min({a^c,b^c,a^b^c}) < c) continue;
                if (!(f[a]^f[c]^f[a^c]) && !(f[b]^f[c]^f[b^c])) planes.push_back({a,b,c});
            }
        }
        assert(planes.size()==3);
        std::array<std::array<bool, 512>, 3> local_bad{};
        for (int i = 0; i < 3; ++i) {
            Triple u = planes[i];
            Basis partial;
            for (int v : u) partial.add(v);
            Words complement;
            for (int j = 0; j < 6; ++j) if (partial.add(1<<j)) complement.push_back(1<<j);
            Words directions = span({u[0],u[1],u[2]});
            for (int x : span(complement)) {
                Chart c{u,{}};
                for (int j=0; j<3; ++j) c.derivative[j]=f[x^u[j]]^f[x]^evaluate(exceptional,u[j]);
                int r = rank3(c.derivative);
                assert(r < 3);
                if (r == 2) {
                    Words y = span({c.derivative[0],c.derivative[1],c.derivative[2]});
                    for (int k=1; k<8; ++k) if (!y[k]) c.kernel=directions[k];
                    for (int h=1; h<8; ++h)
                        if (!(parity(h&c.derivative[0])|parity(h&c.derivative[1])|parity(h&c.derivative[2])))
                            c.cokernel=h;
                    assert(c.kernel && c.cokernel);
                    kernel_directions[c.cokernel].push_back(c.kernel);
                }
                charts.push_back(c);
            }
            for (int d=0; d<512; ++d) {
                bool singular = true;
                for (int j=0; j<8; ++j) {
                    Triple cols = charts[8*i+j].derivative;
                    for (int k=0; k<3; ++k) cols[k] ^= (d>>(3*k)) & 7;
                    if (rank3(cols)==3) { singular=false; break; }
                }
                local_bad[i][d]=singular;
            }
        }
        // Differences from the reference exceptional self term are precisely input polar shifts.
        std::vector<bool> shifts(1<<18);
        for (int x=0; x<64; ++x) {
            int map=0;
            for (int j=0; j<6; ++j) map ^= outer(f[x] ^ f[1<<j] ^ f[x^(1<<j)], 1<<j);
            shifts[map]=true;
        }
        assert(std::count(shifts.begin(),shifts.end(),true)==64);
        for (int map=0; map<(1<<18); ++map) {
            bool blocked=true;
            for (int j=0; j<3; ++j) {
                int local=0;
                for(int k=0;k<3;++k) local |= evaluate(map,planes[j][k]) << (3*k);
                if (!local_bad[j][local]) { blocked=false; break; }
            }
            assert(blocked == shifts[map]);
        }
        for (int a=0; a<64; ++a) {
            for(int b=0; b<8; ++b) {
                bool raw=false, nonaffine=false;
                for (int i=0; i<3; ++i) {
                    int table[8];
                    for (int j=0; j<8; ++j) {
                        const auto &c=charts[8*i+j];
                        table[j]=parity(c.kernel&a) & parity(c.cokernel&b);
                        raw |= table[j];
                    }
                    for(int j=0; j<8; ++j) {
                        int linear=table[0];
                        for(int k=0;k<3;++k) if(bit(j,k)) linear ^= table[1<<k]^table[0];
                        nonaffine |= table[j]!=linear;
                    }
                }
                if(a && b) assert(raw);
                if(!nonaffine) bad[a] |= 1<<b;
            }
            Basis ann;
            for(int h=1; h<8; ++h) {
                bool ok=true;
                for(int b=1;b<8;++b) if(bit(bad[a],b) && parity(h&b)) ok=false;
                if(ok && ann.add(h)) annihilator[a].push_back(h);
            }
            if(a) assert(__builtin_popcount(unsigned(bad[a]))<=2);
        }
        for(int b=1;b<8;++b) {
            int nonzero=0;
            for(int a=1;a<64;++a) nonzero+=bit(bad[a],b);
            assert(nonzero<=3);
        }
        for(int h=1;h<8;++h) {
            Words reduced; Basis independent;
            for(int v:kernel_directions[h]) if(independent.add(v)) reduced.push_back(v);
            kernel_directions[h]=reduced;
            assert(reduced.size()==2);
        }
    }

    int select(int a,int b) const {
        for(int i=0;i<24;++i)
            if(parity(a&charts[i].kernel) && parity(b&charts[i].cokernel)) return i;
        assert(false);return -1;
    }
};

bool pair_pivot(const Model &left,const Model &right,int a,int b) {
    for(const auto &x:left.charts) for(const auto &y:right.charts) {
        Basis m;
        for(int j=0;j<3;++j) {
            m.add(x.derivative[j] | (evaluate(a,x.domain[j])<<3));
            m.add(evaluate(b,y.domain[j]) | (y.derivative[j]<<3));
        }
        if(m.size==6) return true;
    }
    return false;
}

long long verify_pairs(const Model &left,const Model &right) {
    int processed=0, maxdim=0;
    long long candidates=0;
    for(int a=1;a<(1<<18);++a) {
        if(map_rank(a)<2)continue;
        ++processed;
        Basis constraints;
        for(int h=1;h<8;++h) {
            int functional=transpose(a,h);
            for(int v:right.kernel_directions[h]) for(int u:left.annihilator[functional])
                constraints.add(outer(u,v));
        }
        maxdim=std::max(maxdim,18-constraints.size);
        if(constraints.size==18)continue;
        for(int b:span(constraints.kernel())) if(map_rank(b)>=2) {
            ++candidates;
            assert(pair_pivot(left,right,a,b));
        }
    }
    assert(processed==261702 && maxdim==6);
    return candidates;
}

// Independent determinant check on a selected cycle of k <= 20 sites.
bool whole_rank(const std::vector<const Model*> &models,const Words &edges,const Words &selected) {
    const int n=int(models.size());
    std::array<std::uint64_t,60> pivots{};
    for(int i=0;i<n;++i) {
        const auto &c=models[i]->charts[selected[i]];
        int prev=(i+n-1)%n;
        for(int j=0;j<3;++j){
            auto col=std::uint64_t(c.derivative[j])<<(3*i);
            col ^= std::uint64_t(evaluate(edges[prev],c.domain[j]))<<(3*prev);
            while(col) {
                int k=63-__builtin_clzll(col);
                if(!pivots[k]) { pivots[k]=col; break; }
                col ^= pivots[k];
            }
            if(!col)return false;
        }
    }
    return true;
}

void path_check(const std::vector<const Model*> &m,const Words &e) {
    int n=int(m.size()); Words z(n);
    auto simple=std::find_if(e.begin(),e.end(),[](int a){return map_rank(a)==1;});
    if(simple!=e.end()) {
        int start=int(simple-e.begin()), a=0;
        for(int h : {1,2,4}) if((a=transpose(e[start],h))) break;
        for(int k=1;k<=n;++k) {
            int j=(start+k)%n;
            z[j]=m[j]->select(a,image_word(e[j]));
            a=transpose(e[j],m[j]->charts[z[j]].cokernel);
        }
        assert(whole_rank(m,e,z)); return;
    }
    int excluded=0;
    for(int b=1;b<8;++b) {
        bool contained=true;
        for(int h:{1,2,4}) contained &= bit(m[0]->bad[transpose(e.back(),h)],b);
        if(contained) { assert(!excluded); excluded=b; }
    }
    int first=0;
    for(int h=1;h<8;++h) if(!parity(h&excluded) && (first=transpose(e[0],h))) break;
    assert(first);
    z[1]=m[1]->select(first,image_word(e[1]));
    int b=evaluate(e[0],m[1]->charts[z[1]].kernel);
    for(int j=2;j<n-1;++j) {
        int a=transpose(e[j-1],m[j-1]->charts[z[j-1]].cokernel);
        z[j]=m[j]->select(a,image_word(e[j]));
    }
    int test=0;
    for(int v=1;v<64;++v) {
        bool annihilates=true;
        for(int a=1;a<64;++a) if(bit(m[0]->bad[a],b) && parity(v&a)) annihilates=false;
        if(annihilates && (test=evaluate(e.back(),v)))break;
    }
    assert(test);
    int last=transpose(e[n-2],m[n-2]->charts[z[n-2]].cokernel);
    z[n-1]=m[n-1]->select(last,test);
    for(z[0]=0;z[0]<24;++z[0])if(whole_rank(m,e,z))return;
    assert(false);
}

int main() {
    const Model cross(0,{513,1040,8320},{});
    const Model middle(4,{16897,40,260},{1,1,0,0,0,0});
    const Model last(6,{1284,3400,152},{3,1,0,2,5,0});
    std::array<const Model*,3> models{&cross,&middle,&last};
    long long total=0;
    for(auto l:models) for(auto r:models) {
        auto candidates=verify_pairs(*l,*r);total+=candidates;
        std::cout<<l->label<<","<<r->label<<": "<<candidates<<" residual pairs, all invertible on a chart\n";
    }
    assert(total==23058);
    std::mt19937 rng(172041);
    int paths=0;
    for(int n=3;n<=16;++n) for(int trial=0;trial<24;++trial) {
        std::vector<const Model*> sites; Words edges;
        for(int j=0;j<n;++j) {
            sites.push_back(models[rng()%3]);
            int e; do { e=int(rng()%262144); } while(map_rank(e)<2);
            edges.push_back(e);
        }
        if(trial%2) edges[rng()%n]=outer(1+rng()%7,1+rng()%63);
        path_check(sites,edges);++paths;
    }
    std::cout<<total<<" residual two-cycle pairs and "<<paths<<" longer mixed cycles verified\n";
}
