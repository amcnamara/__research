// Compare a bare four-column group against a returned crossing.
// c++ -O3 -std=c++17 checking_unassisted_four_column_crossings.cpp -o /tmp/cross
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

namespace {
using Mask = std::uint16_t;
using Four = std::array<int,4>;
Mask walk[27][3][3][512];
constexpr int ordered[3] = {0, 5, 7}; // 00,12,21

void columns() {
    for (int code = 0; code < 27; code++)
        for (int p = 0; p < 3; p++)
            for (int q = 0; q < 3; q++) {
                auto &next = walk[code][p][q];
                for (int i = 0; i < 9; i++) {
                    int x = (i/3 + code/9)%3;
                    int y = (i%3 + code/3%3)%3;
                    for (int X = 0; X < 3; X++) {
                        int b = (x+p+3-X)%3;
                        int z = (b+code%3)%3;
                        int Y = (y+z+3-q)%3;
                        if ((x == p || X == b) && (y == z || Y == q))
                            next[1<<i] |= 1<<(3*X+Y);
                    }
                }
                for (int i = 1; i < 512; i++)
                    next[i] = next[i & -i] | next[i & (i-1)];
            }
}

struct Block {
    Four p = {-1,-1,-1,-1};
    Four q = {-1,-1,-1,-1};
    Four word = {};
    int tested = 0;
    int found = 0;

    static int digit(int n, int index) {
        return index < 0 ? 0 : (index ? n%3 : n/3);
    }

    // Return 3*Q + y if the exit is unique, a negative sentinel otherwise.
    int unique(int P, int x, int sum) const {
        int ans = -1;
        for (int a = 0; a < 3; a++) {
            // Sum zero on both horizontal boundaries fixes the second digit.
            int Q = 3*a + (P/3+P%3+sum+3-a)%3;
            Mask states = 1 << ordered[x];
            for (int j = 0; j < 4 && states; j++)
                states = walk[word[j]][digit(P,p[j])][digit(Q,q[j])][states];
            for (int y = 0; y < 3; y++)
                if (states >> ordered[y] & 1) {
                    if (ans != -1) return -2;
                    ans = 3*Q + y;
                }
        }
        return ans;
    }

    bool crossing(int sum) const {
        int exits[9][3];
        for (int P = 0; P < 9; P++)
            for (int x = 0; x < 3; x++)
                exits[P][x] = unique(P,x,sum);

        for (int x = 0; x < 3; x++)
            for (int z = 0; z < x; z++) {
                int seen[9];
                std::fill(seen,seen+9,-1);
                for (int P = 0; P < 9; P++) {
                    int a = exits[P][x], b = exits[P][z];
                    if (a < 0 || b < 0 || a == b || a/3 != b/3) continue;
                    // Same horizontal map, two different vertical outputs.
                    int &Q = seen[3*(a%3)+b%3];
                    if (Q >= 0 && Q != a/3) return true;
                    Q = a/3;
                }
            }
        return false;
    }

    void fill(int j, int sum) {
        if (j == 4) {
            tested++;
            found += crossing(sum);
            return;
        }
        for (int c = 0; c < 27; c++) {
            word[j] = c;
            fill(j+1,(sum+c/9+c/3%3+c%3)%3);
        }
    }
};
}

int main() {
    columns();
    Block E;
    E.p = {-1,0,1,-1};
    E.q = {0,1,-1,-1};
    E.word = {0,0,3,0};
    for (int x : {1,2})
        for (int P : {3,7}) assert(E.unique(P,x,1) == -2);
    E.p = E.q = {-1,-1,-1,-1};
    E.word = {15,0,0,15};
    // Direct state check because Q is an unobserved dummy in this guard.
    for (int x = 0; x < 3; x++) {
        int h = 1<<ordered[x];
        for (int c : E.word) h = walk[c][0][0][h];
        assert(h == (1<<ordered[x]));
    }
    int total = 0;
    for (int i = 0; i < 4; i++)
        for (int j = i+1; j < 4; j++)
            for (int h = -i; j+h < 4; h++) {
                Block T;
                T.p[i] = T.q[i+h] = 0;
                T.p[j] = T.q[j+h] = 1;
                T.fill(0,0);
                std::cout << i << j << " to " << i+h << j+h << " "
                          << T.tested << " exact " << T.found << '\n';
                assert(T.tested == 531441 && T.found == 0);
                total += T.tested;
            }
    std::cout << "bare tables " << total << '\n';
    assert(total == 14*531441);
}
