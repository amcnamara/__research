// Streaming join for X + S = P + Q over binary columns.
// Input contains projected 64-bit keys only. The caller checks every full column.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using Key = uint64_t;

struct Node {
    Key key;
    int p, q, next;
};

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    int nx, ns, np;
    if (!(cin >> nx >> ns >> np) || min({nx, ns, np}) < 0) return 1;
    vector<Key> x(nx), s(ns), p(np);
    for (auto *v : {&x, &s, &p})
        for (auto &a : *v)
            if (!(cin >> a)) return 2;

    // For each low-bit value list pairs attaining that value of the xor.
    constexpr int buckets = 1 << 11;
    constexpr int bins = 1 << 18;
    vector<vector<int>> ps(buckets), ss(buckets);
    auto low = [](Key k) { return int(k & (buckets - 1)); };
    auto address = [](Key k) { return int((k >> 11) & (bins - 1)); };
    for (int i = 0; i < np; ++i) ps[low(p[i])].push_back(i);
    for (int i = 0; i < ns; ++i) ss[low(s[i])].push_back(i);

    vector<int> heads(bins);
    vector<Node> nodes;
    for (int b = 0; b < buckets; ++b) {
        nodes.clear();
        fill(heads.begin(), heads.end(), -1);
        for (int i = 0; i < np; ++i) {
            int a = low(p[i]), c = a ^ b;
            if (a > c) continue;
            for (int j : ps[c]) {
                if (a == c && i >= j) continue;
                Key k = p[i] ^ p[j];
                int r = address(k);
                nodes.push_back({k, i, j, heads[r]});
                heads[r] = int(nodes.size()) - 1;
            }
        }
        for (int i = 0; i < nx; ++i)
            for (int j : ss[low(x[i]) ^ b]) {
                Key k = x[i] ^ s[j];
                for (int a = heads[address(k)]; a >= 0; a = nodes[a].next)
                    if (nodes[a].key == k)
                        cout << i << ' ' << j << ' ' << nodes[a].p << ' '
                             << nodes[a].q << '\n';
            }
    }
}
