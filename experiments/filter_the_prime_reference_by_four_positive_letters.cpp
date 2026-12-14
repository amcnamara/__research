// Support implication in a seven-group table. See the Boolean extension
// argument for the extra two names. The input is anchor() from the host.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

using Root = std::array<int,8>;  // slot zero unused
using Roots = std::vector<Root>;
int weight[24][24][24][24];
int options[3][8][8][13][13];

bool allowed(int i, int j, int k, int x, int y, int z) {
    const auto &a = weight[i][j][k];
    return (a[i]*x + a[j]*y + a[k]*z + 2) % 13 < 5;
}

void read_rows() {
    for (int r=0; r<63; ++r) {
        int i,j,k,a,b,c;
        if (!(std::cin >> i >> j >> k >> a >> b >> c)) std::abort();
        assert(1<=i && i<j && j<k && k<24 && (i^j)==k);
        assert(i<8 && j/8==k/8);
        auto &w = weight[i][j][k];
        assert(!w[i] && a && b && c);
        w[i]=a; w[j]=b; w[k]=c;
        if (j<8) continue;
        for (int x=0; x<13; ++x)
            for (int y=0; y<13; ++y)
                for (int t=0; t<13; ++t)
                    if (allowed(i,j,k,t,x,y)) options[j/8][j%8][k%8][x][y] |= 1<<t;
    }
}

void enumerate(Root &a, int d, Roots &out) {
    if (d==8) {
        out.push_back(a);
        return;
    }
    for (int z=0; z<13; ++z) {
        bool ok=true;
        for (int i=1; i<d; ++i) {
            const int j=i^d;
            if (i<j && j<d && !allowed(i,j,d,a[i],a[j],z)) ok=false;
        }
        if (ok) {
            a[d]=z;
            enumerate(a,d+1,out);
        }
    }
}

struct Octet {
    // edge[i][j][x] is a bit mask on the value at j.
    uint16_t edge[8][8][13]{};

    Octet(int block, const Root &possible) {
        for (int i=0; i<8; ++i)
            for (int j=i+1; j<8; ++j)
                for (int x=0; x<13; ++x)
                    for (int y=0; y<13; ++y) {
                        if (!(options[block][i][j][x][y] & possible[i^j])) continue;
                        edge[i][j][x] |= 1<<y;
                        edge[j][i][y] |= 1<<x;
                    }
    }

    int prune() {
        bool changed=true;
        int total=0;
        while (changed) {
            changed=false;
            total=0;
            for (int i=0; i<8; ++i)
                for (int j=i+1; j<8; ++j) {
                    int count=0;
                    for (int x=0; x<13; ++x) {
                        unsigned m=edge[i][j][x];
                        while (m) {
                            int y=__builtin_ctz(m);
                            m &= m-1;
                            for (int k=0; k<8; ++k)
                                if (k!=i && k!=j && !(edge[i][k][x] & edge[j][k][y])) {
                                    edge[i][j][x] &= ~(1<<y);
                                    edge[j][i][y] &= ~(1<<x);
                                    changed=true;
                                    break;
                                }
                        }
                        count+=__builtin_popcount(edge[i][j][x]);
                    }
                    if (!count) return 0;
                    total+=count;
                }
        }
        return total;
    }
};

Roots pass(const Roots &in, int mask, bool trace) {
    std::map<Root,Roots> groups;
    for (auto a : in) {
        Root key=a;
        for (int i=1; i<=7; ++i) if (!(mask>>i&1)) key[i]=0;
        groups[key].push_back(a);
    }
    Roots out;
    for (const auto &part : groups) {
        Root possible{};
        for (const auto &a : part.second)
            for (int i=1; i<=7; ++i)
                possible[i] |= 1<<a[i];
        if (!Octet(1,possible).prune() || !Octet(2,possible).prune()) continue;
        out.insert(out.end(),part.second.begin(),part.second.end());
    }
    if (trace) std::cout << mask << " " << groups.size() << " " << out.size() << "\n";
    return out;
}

int main() {
    read_rows();
    Root a{};
    Roots live;
    enumerate(a,1,live);
    assert(live.size()==78125);
    int control=0;
    for (int mask=0; mask<256; mask+=2) if (__builtin_popcount(mask)==3) {
        const auto weak = pass(live,mask,false);
        assert(weak.size()==live.size());
        ++control;
    }
    assert(control==35);
    std::cout << "three-site controls " << control << " retained " << live.size() << "\n";
    for (int mask : {240,204,170,150}) live=pass(live,mask,true);
    assert(live.size()==1 && live.front()==Root{});
    Root zero{};
    zero.fill(1);
    for (int block : {1,2}) {
        Octet net(block,zero);
        int count=net.prune();
        assert(count==28);
        for (int i=0; i<8; ++i)
            for (int j=0; j<8; ++j)
                if (i!=j) assert(net.edge[i][j][0]==1);
        std::cout << "zero pairs " << block << " " << count << "\n";
    }
}
