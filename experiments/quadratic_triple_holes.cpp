// Binary quadratic triples. Compile with c++ -O2 -std=c++17 quadratic_triple_holes.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

using Mask = std::uint64_t;
using Space = std::vector<int>;
using Rows = std::array<Mask, 3>;

int ones(Mask mask) { return __builtin_popcountll(mask); }
int parity(Mask mask) { return ones(mask) & 1; }

Space span(const Space &basis) {
    Space result{0};
    for (int v : basis) {
        int n = static_cast<int>(result.size());
        for (int i = 0; i < n; ++i) result.push_back(result[i] ^ v);
    }
    return result;
}

Space complement(const Space &given, int dimension) {
    Space known = span(given), result;
    for (int j = 0; j < dimension; ++j) {
        int v = 1 << j;
        if (std::find(known.begin(), known.end(), v) != known.end()) continue;
        result.push_back(v);
        int n = static_cast<int>(known.size());
        for (int i = 0; i < n; ++i) known.push_back(known[i] ^ v);
    }
    return result;
}

int rank(Space words) {
    std::array<int, 6> pivots{};
    int r = 0;
    for (int v : words) {
        for (int i = 5; i >= 0; --i) {
            if (!(v & (1 << i))) continue;
            if (pivots[i]) v ^= pivots[i];
            else { pivots[i] = v; ++r; break; }
        }
    }
    return r;
}

int combination(const int coefficients[3], int v) {
    int result = 0;
    for (int j = 0; j < 3; ++j) if (v & (1 << j)) result ^= coefficients[j];
    return result;
}

Mask row_combination(Rows forms, int v) {
    Mask result = 0;
    for (int j = 0; j < 3; ++j) if (v & (1 << j)) result ^= forms[j];
    return result;
}

std::array<int, 6> matrix(int quadratic) {
    std::array<int, 6> result{};
    int k = 0;
    for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j, ++k) {
        if (quadratic & (1 << k)) { result[i] |= 1 << j; result[j] |= 1 << i; }
    }
    return result;
}

std::vector<Space> spaces(int dimension) {
    std::vector<Space> result;
    // Require the first (numerically smallest) independent vectors in every span.
    for (int a = 1; a < 64; ++a) for (int b = a+1; b < 64; ++b) {
        if ((a ^ b) < b) continue;
        if (dimension == 2) { result.push_back({a, b}); continue; }
        for (int c = b+1; c < 64; ++c) {
            if ((a ^ c) < c || (b ^ c) < c || (a ^ b ^ c) < c) continue;
            result.push_back({a, b, c});
        }
    }
    return result;
}

std::vector<Mask> slices(const Space &projection, const std::array<Mask, 64> &linear) {
    std::vector<Mask> out{~Mask(0)};
    for (int v : projection) {
        const int n = static_cast<int>(out.size());
        for (int i = 0; i < n; ++i) {
            out.push_back(out[i] & linear[v]);
            out[i] &= ~linear[v];
        }
    }
    return out;
}

std::array<Mask, 4> cells(Mask a, Mask b) {
    return {~a & ~b, a & ~b, ~a & b, a & b};
}

struct Projected {
    int least = 65;
    unsigned count = 0;
    std::vector<Mask> balanced, small;
};

Projected full_projection(int outgoing, const Rows &q, const std::array<Mask, 64> &linear, bool keep_small=false) {
    Projected result;
    const auto bases = spaces(outgoing);
    for (const auto &basis : bases) {
        const auto buckets = slices(basis, linear);
        const Space other = span(complement(basis, 6));
        for (int l1 : other) for (int l2 : other) {
            const auto partitions = cells(q[1] ^ linear[l1], q[2] ^ linear[l2]);
            Mask signature = 0;
            for (int k = 0; k < int(buckets.size()); ++k) for (int v = 0; v < 4; ++v) {
                const Mask cell = buckets[k] & partitions[v];
                if (cell & ~q[0]) signature |= Mask(1) << (8*k + 2*v);
                if (cell & q[0]) signature |= Mask(1) << (8*k + 2*v+1);
            }
            const int size = ones(signature);
            result.least = std::min(result.least, size);
            ++result.count;
            if (outgoing == 3 && size == 32) result.balanced.push_back(signature);
            if (keep_small && size <= 35) result.small.push_back(signature);
        }
    }
    return result;
}

// Three outgoing bits and an incoming target confined to an affine two-plane.
Projected sliced_projection(const int masks[3], const Rows &q, const std::array<Mask, 64> &linear) {
    Projected result;
    const auto bases = spaces(3);
    for (int normal = 1; normal < 8; ++normal) {
        const auto num = matrix(combination(masks, normal));
        Space pivot_basis;
        for (int v : num) {
            Space with = pivot_basis;
            with.push_back(v);
            if (rank(with) > int(pivot_basis.size())) pivot_basis.push_back(v);
        }
        const Space shifts = span(complement(pivot_basis, 6));
        const Space output = complement({normal}, 3);
        const Mask first = row_combination(q, output[0]), second = row_combination(q, output[1]);
        for (const auto &basis : bases) {
            const auto buckets = slices(basis, linear);
            const Space other = span(complement(basis, 6));
            for (int a : other) for (int b : other) {
                const auto partition = cells(first ^ linear[a], second ^ linear[b]);
                for (int l : shifts) {
                    const Mask level = row_combination(q, normal) ^ linear[l];
                    int sizes[2]{};
                    for (Mask bucket : buckets) for (Mask p : partition) {
                        const Mask row = bucket & p;
                        sizes[0] += (row & ~level) != 0;
                        sizes[1] += (row & level) != 0;
                    }
                    result.least = std::min({result.least, sizes[0], sizes[1]});
                    result.count += 2;
                }
            }
        }
    }
    return result;
}

struct LocalTables {
    std::vector<Mask> truth;
    Space ranks;
    std::array<Mask, 64> linear;
    int edge[6][6]{};
    LocalTables() : truth(32768), ranks(32768), linear{} {
        int k = 0;
        for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j, ++k) {
            edge[i][j] = edge[j][i] = 1 << k;
            for (int x = 0; x < 64; ++x) if ((x >> i & 1) && (x >> j & 1)) truth[1 << k] |= Mask(1) << x;
        }
        for (int b = 1; b < 32768; ++b) {
            if ((b & (b-1)) != 0) truth[b] = truth[b & -b] ^ truth[b ^ (b & -b)];
            const auto m = matrix(b);
            ranks[b] = rank(Space(m.begin(), m.end()));
        }
        for (int l = 0; l < 64; ++l) for (int x = 0; x < 64; ++x) linear[l] |= Mask(parity(l & x)) << x;
    }

    int pullback_unit(const Space &map, int i, int j) const {
        int out = 0;
        for (int a = 0; a < 6; ++a) for (int b = a+1; b < 6; ++b) {
            int z = ((map[a] >> i) & (map[b] >> j)) ^ ((map[a] >> j) & (map[b] >> i));
            if (z & 1) out |= edge[a][b];
        }
        return out;
    }

    int pullback(const Space &map, int b) const {
        int out = 0;
        for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j) {
            if (b & edge[i][j]) out ^= pullback_unit(map, i, j);
        }
        return out;
    }

    Space second_representatives(int first, int r) const {
        Space identity{1,2,4,8,16,32};
        std::vector<Space> generators;
        const auto rows = matrix(first);
        // Residue symplectic transvections, radical shears, and radical basis changes.
        for (int u = 1; u < (1 << r); ++u) {
            Space m = identity;
            for (int i = 0; i < r; ++i) if (parity(rows[i] & u)) m[i] ^= u;
            generators.push_back(m);
        }
        for (int i = r; i < 6; ++i) for (int j = 0; j < 6; ++j) if (i != j) {
            Space m = identity; m[j] ^= 1 << i; generators.push_back(m);
        }
        std::vector<Space> actions;
        for (const Space &g : generators) {
            assert(pullback(g, first) == first);
            Space action(32768);
            for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j) {
                action[edge[i][j]] = pullback_unit(g, i, j);
            }
            for (int b = 1; b < 32768; ++b) if ((b & (b-1)) != 0) {
                action[b] = action[b & -b] ^ action[b ^ (b & -b)];
            }
            actions.push_back(std::move(action));
        }
        Space reps;
        std::vector<bool> seen(32768);
        for (int b = 0; b < 32768; ++b) if (!seen[b]) {
            seen[b] = true; reps.push_back(b); Space todo{b};
            for (std::size_t pos = 0; pos < todo.size(); ++pos) for (const auto &g : actions) {
                int y = g[todo[pos]];
                if (!seen[y]) { seen[y]=true; todo.push_back(y); }
            }
        }
        return reps;
    }

    bool robust(int a, int b, int c, const Space &residual) const {
        for (int first : residual) {
            Mask q = truth[a] ^ linear[first];
            for (Mask l : linear) for (Mask m : linear) {
                for (Mask cell : cells(truth[b] ^ l, truth[c] ^ m)) if (!(cell & q) || !(cell & ~q)) return false;
            }
        }
        return true;
    }
};

int fieldmul(int x, int y) {
    int z = 0;
    for (; y; y >>= 1) {
        if (y & 1) z ^= x;
        x <<= 1; if (x & 8) x ^= 11;
    }
    return z;
}

struct VectorPolar {
    unsigned char bilinear[64][64]{};
    unsigned char types[64]{};
    Space masks;
    VectorPolar(Space f, const LocalTables &t) : masks(std::move(f)) {
        for (int x=0;x<64;++x) {
            for (int y=0;y<64;++y) {
                int v=0;
                for (int j=0;j<3;++j) {
                    Mask q=t.truth[masks[j]];
                    v|=((q>>x ^ q>>y ^ q>>(x^y)) & 1) <<j;
                }
                bilinear[x][y]=v;types[x]|=1<<v;
            }
        }
    }
};

// Search for an actual pair of invertible basis changes; a successful leaf has checked every pair.
bool basis_search(const VectorPolar &source, const VectorPolar &dest, const unsigned char rec[8],
                  const unsigned char type[64], int d, unsigned char mapped[64]) {
    if(d==6)return true;
    const int n=1<<d;
    Mask occupied=0;
    for(int j=0;j<n;++j)occupied |= Mask(1)<<mapped[j];
    for (int w=1;w<64;++w) {
        if ((occupied>>w&1) || dest.types[w]!=type[n])continue;
        bool ok=true;
        for(int i=0;i<n;++i){
            const int y=mapped[i];
            if(dest.types[y^w]!=type[n+i] || dest.bilinear[y][w]!=rec[source.bilinear[i][n]]){ok=false;break;}
            mapped[n+i]=y^w;
        }
        if(ok && basis_search(source,dest,rec,type,d+1,mapped))return true;
    }
    return false;
}

bool equivalent(const VectorPolar &source,const VectorPolar &dest,const LocalTables &t) {
    const int *sm=source.masks.data(), *dm=dest.masks.data();
    for(int i=1;i<8;++i)for(int j=1;j<8;++j)for(int k=1;k<8;++k) {
        if(i==j || k==i || k==j || k==(i^j))continue;
        unsigned char rec[8]; int col[3]{i,j,k};
        for(int y=0;y<8;++y)rec[y]=combination(col,y);
        bool ok=true;
        for(int u=1;u<8;++u) {
            int a=parity(i&u) | (parity(j&u)<<1) | (parity(k&u)<<2);
            if(t.ranks[combination(sm,a)]!=t.ranks[combination(dm,u)]){ok=false;break;}
        }
        if(!ok)continue;
        unsigned char type[64]{},mapped[64]{};
        for(int x=0;x<64;++x) for(int y=0;y<8;++y) if(source.types[x]>>y&1)type[x]|=1<<rec[y];
        if(basis_search(source,dest,rec,type,0,mapped))return true;
    }
    return false;
}

Space autocorrelations(Mask s) {
    Space result;
    for (int a = 1; a < 64; ++a) {
        int n = 0;
        for (int x = 0; x < 64; ++x) n += (s >> x) & (s >> (x^a)) & 1;
        result.push_back(n);
    }
    std::sort(result.begin(), result.end());
    return result;
}

void check_punctured_model(Mask s) {
    int origin = -1;
    for (int x = 0; x < 8; ++x) {
        const int count = ones((s >> (8*x)) & 255);
        if (count != 4) { assert(origin < 0 && count < 4); origin=x; }
    }
    assert(origin >= 0);
    Space normal(8);
    int high_degree = 0;
    for (int x = 1; x < 8; ++x) {
        int slice = int((s >> (8*(x^origin))) & 255), found = 0;
        for (int v = 1; v < 8; ++v) {
            int values = 0;
            for (int y = 0; y < 8; ++y) if (slice >> y & 1) values |= 1 << parity(y & v);
            if (values == 1 || values == 2) {
                normal[x]=v; high_degree ^= values == 2; ++found;
            }
        }
        assert(found == 1);
    }
    assert(high_degree == 0);
    assert(rank({normal[1],normal[2],normal[4]}) == 3);
    for(int x=0;x<8;++x) for(int y=0;y<8;++y) assert(normal[x^y] == (normal[x]^normal[y]));
}

void other_prototypes(const LocalTables &t) {
    for (Space f : std::vector<Space>{{513,1040,8320},{16897,40,260}}) {
        Rows q{t.truth[f[0]],t.truth[f[1]],t.truth[f[2]]};
        const int minimum = f[0] == 513 ? 29 : 30;
        auto m = matrix(f[0]);
        Space row_basis;
        for(int v : m) {
            Space candidate=row_basis; candidate.push_back(v);
            if(rank(candidate)>int(row_basis.size())) row_basis.push_back(v);
        }
        Space normal_shifts=span(complement(row_basis,6));
        int min_two=33;
        std::vector<Mask> small, next;
        for(int shift : normal_shifts) {
            Rows adjusted=q; adjusted[0]^=t.linear[shift];
            min_two=std::min(min_two,full_projection(2,adjusted,t.linear).least);
            const auto full=full_projection(3,adjusted,t.linear,true);
            for(Mask s : full.small) {
                if(ones(s)==minimum) small.push_back(s);
                else { assert(ones(s)==35); next.push_back(s); }
            }
        }
        const auto cut=sliced_projection(f.data(),q,t.linear);
        assert(min_two==22 && cut.least==11);
        assert(small.size()==(minimum==29 ? 12u:3u));
        assert(next.size()==(minimum==29 ? 3024u:252u));
        for(Mask s : small) check_punctured_model(s);
        if(minimum==29) {
            std::vector<Space> prohibited;
            for(Mask s:small) prohibited.push_back(autocorrelations(~s));
            for(Mask u:next) {
                Space profile=autocorrelations(u);
                assert(std::find(prohibited.begin(),prohibited.end(),profile)==prohibited.end());
            }
        }
        std::cout<<"other prototype: "<<small.size()<<" punctured models of size "<<minimum
                 <<", next size 35; mixed minima "<<min_two<<" + "<<cut.least<<"\n";
    }
}

void census() {
    LocalTables t;
    other_prototypes(t);
    VectorPolar cross({513,1040,8320},t), middle({16897,40,260},t), six({5381,15820,11254},t);
    for (int r : {2,4,6}) {
        int a = 0;
        for (int i = 0; i < r; i += 2) a ^= t.edge[i][i+1];
        const auto reps = t.second_representatives(a, r);
        Space row_basis;
        for (int i = 0; i < r; ++i) row_basis.push_back(1<<i);
        const Space shifts = span(complement(row_basis, 6));
        int total=0, good=0;
        std::map<Space,Space> groups;
        for (int b : reps) {
            if (b == 0 || b == a || std::max(t.ranks[b],t.ranks[a^b]) > r) continue;
            for (int c = 1; c < 32768; ++c) {
                if (c!=std::min({c,c^a,c^b,c^a^b})) continue;
                const int forms[3]{a,b,c};
                int maxrank=0; for(int v=4;v<8;++v)maxrank=std::max(maxrank,t.ranks[combination(forms,v)]);
                if(maxrank>r || parity(t.truth[a]&t.truth[b]&t.truth[c]))continue;
                ++total;
                if (!t.robust(a,b,c,shifts))continue;
                ++good;
                Space profile;
                for (int v = 1; v < 8; ++v) profile.push_back(t.ranks[combination(forms,v)]);
                std::sort(profile.begin(), profile.end()); groups[profile].push_back(c);
                int nfull=std::count(profile.begin(),profile.end(),6);
                assert(nfull==0 || nfull==4 || nfull==6);
                VectorPolar current({a,b,c},t);
                assert(equivalent(nfull==0 ? cross : nfull==4 ? middle : six,current,t));
            }
        }
        for (const auto &entry : groups) {
            std::cout << "profile "; for (int val : entry.first) std::cout << val;
            std::cout << ": " << entry.second.size() << " presentations\n";
        }
        std::cout<<"rank "<<r<<" second-form representatives "<<reps.size()<<", triples "<<total<<", robust "<<good<<"\n";
    }
    const int a=1284,b=3400,c0=152;
    int total=0;
    std::vector<bool> expected(32768);
    for(int c=1;c<32768;++c)if(c==std::min({c,c^a,c^b,c^a^b})&&!parity(t.truth[a]&t.truth[b]&t.truth[c])){
        if(t.robust(a,b,c,{0})){expected[c]=true;++total;}
    }
    std::vector<bool> orbit(32768);
    for (int i=0;i<8;++i) for (int j=0;j<8;++j) for (int k=0;k<8;++k) for (int l=0;l<8;++l) {
        if ((fieldmul(i,l)^fieldmul(j,k))!=1)continue;
        Space map;
        for (int p=0;p<6;++p) {
            const int x=p<3 ? (1<<p):0, y=p<3 ? 0:(1<<(p-3));
            map.push_back((fieldmul(i,x)^fieldmul(j,y)) | ((fieldmul(k,x)^fieldmul(l,y))<<3));
        }
        assert(t.pullback(map,a)==a && t.pullback(map,b)==b);
        int c=t.pullback(map,c0);
        orbit[std::min({c,c^a,c^b,c^a^b})]=true;
    }
    assert(expected==orbit && total==84);
    std::cout<<"fixed field pencil has precisely "<<total<<" robust third-form cosets, one orbit\n";
}

int main() {
    const int qmask[3] = {5381, 15820, 11254};
    Rows q{};
    std::array<Mask, 64> lin{};
    for (int x = 0; x < 64; ++x) {
        for (int l = 0; l < 64; ++l) lin[l] |= Mask(parity(l & x)) << x;
        int mono = 0, k = 0;
        for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j, ++k) {
            if ((x & (1 << i)) && (x & (1 << j))) mono |= 1 << k;
        }
        for (int j = 0; j < 3; ++j) q[j] |= Mask(parity(qmask[j] & mono)) << x;
    }
    assert(parity(q[0] & q[1] & q[2]) == 0);
    int fullrank = 0;
    for (int a = 1; a < 8; ++a) {
        const auto m = matrix(combination(qmask, a));
        int r = rank(Space(m.begin(), m.end()));
        assert(r == (a == 5 ? 4 : 6));
        fullrank += r == 6;
    }
    assert(fullrank == 6);
    int least = 64;
    for (Mask a : lin) for (Mask b : lin) for (Mask piece : cells(q[1] ^ a, q[2] ^ b)) {
        least = std::min({least, ones(piece & q[0]), ones(piece & ~q[0])});
    }
    assert(least == 2);
    std::cout << "one-copy minimum " << least << " among 32768 normalized target tests\n";
    assert(spaces(2).size() == 651 && spaces(3).size() == 1395);
    const auto three = full_projection(3, q, lin);
    assert(three.least == 32 && three.balanced.size() == 3);
    for (Mask s : three.balanced) {
        Space unusual;
        for (int a = 1; a < 64; ++a) {
            int intersection = 0;
            for (int x = 0; x < 64; ++x) intersection += ((s >> x) & (s >> (x ^ a)) & 1);
            if (intersection != 16) unusual.push_back(a);
        }
        assert(rank(unusual) == 4);
        unusual.insert(unusual.end(), {1, 2, 4});
        assert(rank(unusual) == 4);
    }
    auto two = full_projection(2, q, lin);
    assert(two.least == 22);
    auto cut = sliced_projection(qmask, q, lin);
    assert(cut.least == 11 && two.least + cut.least > 32);
    assert(two.count == 166656 && cut.count == 1785600 && three.count == 89280);
    std::cout << "(3,3) minimum " << three.least << " across " << three.count
              << " images, " << three.balanced.size() << " balanced\n";
    std::cout << "mixed-rank minima " << two.least << " + " << cut.least << " across "
              << two.count << " + " << cut.count << " images\n";

    std::vector<unsigned> graphs, transposes;
    for (int a = 0; a < 4; ++a) for (int b = 0; b < 4; ++b) for (int c = 0; c < 4; ++c) {
        unsigned g = 0, h = 0;
        for (int x = 0; x < 4; ++x) {
            const int y = c ^ ((x & 1) ? a : 0) ^ ((x & 2) ? b : 0);
            g |= 1u << (4*x + y); h |= 1u << (4*y + x);
        }
        graphs.push_back(g); transposes.push_back(h);
    }
    for (unsigned s = 0; s < 65536; ++s) {
        bool first = true, second = true;
        for (unsigned g : graphs) if (!(s & g)) { first = false; break; }
        for (unsigned g : transposes) if (!(~s & g)) { second = false; break; }
        assert(!(first && second));
    }
    std::cout << "65536 two-bit interface tables have no conflicting pair\n";
    census();
}
