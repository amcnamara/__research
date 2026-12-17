// Generate candidate binary certificates only. Python checks both
// conclusions on the original columns without trusting this elimination.
// Input contains fixed-size little-endian blocks for one four-name system.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U = uint64_t;

uint32_t read32() {
    uint32_t x;
    if (fread(&x, 4, 1, stdin) != 1) abort();
    return x;
}

int main() {
    constexpr int n = 540, k = 13, q = 5;
    constexpr int D = n*k*k+q, W = (D+63)/64;
    int m = read32();
    if (read32() != n || read32() != k || read32() != q) abort();
    vector<vector<U>> R(D);
    vector<vector<int>> sparse(D);
    vector<U> X(W+1);
    vector<int> position(D);
    int low = 0;
    for (int h = 0; h < m; ++h) {
        int key = read32(), initial = read32(), blocks = read32();
        fill(X.begin(), X.end(), 0);
        X[0] = initial;
        for (int a = 0; a < blocks; ++a) {
            auto block = read32();
            if (block >= k*k) abort();
            int t = block*n + q;
            U data[9];
            if (fread(data, 8, 9, stdin) != 9 || data[8] >> 28) abort();
            for (int j = 0; j < 9; ++j) {
                int b = (t>>6)+j, r = t&63;
                X[b] ^= data[j] << r;
                if (r) X[b+1] ^= data[j] >> (64-r);
            }
        }

        // Eliminate down from the highest bit. Above the current
        // pivot the bits now record which older rows were used.
        for (int j = W-1; j >= 0; --j) {
            U v = X[j];
            while (v) {
                int i = 63-__builtin_clzll(v), p = 64*j+i;
                if (R[p].empty()) {
                    R[p].assign(X.begin(), X.begin()+W);
                    for (int t = 0; t < j; ++t)
                        if (X[t]) sparse[p].push_back(t);
                    if (sparse[p].size() > unsigned(j/4)) vector<int>().swap(sparse[p]);
                    position[p] = key;
                    if (p < q) ++low;
                    break;
                }
                auto &A = R[p];
                if (sparse[p].empty()) {
                    for (int t = 0; t < j; ++t) X[t] ^= A[t];
                } else {
                    for (int t : sparse[p]) X[t] ^= A[t];
                }
                U b = U(1)<<i;
                v ^= A[j]&((b-1)|b);
                X[j] ^= A[j]&(b-1);
            }
            if (v) break;
        }
        if (low >= 2) break;
    }
    fill(X.begin(), X.end(), 0);
    if (low == 1) {
        // Extend a low direction into the full right kernel. The
        // one remaining low constraint fixes its constant term.
        assert(!R[2].empty() && (R[2][0]&1));
        X[0] = 16 | ((R[2][0] >> 4) & 1);
        for (int i = q; i < D; ++i) if (!R[i].empty()) {
            int j = i>>6;
            U v = R[i][j]&X[j];
            for (int u = 0; u < j; ++u) v ^= R[i][u]&X[u];
            if (__builtin_parityll(v)) X[j] |= U(1)<<(i&63);
        }
        puts("identity");
        for (U t : X) printf("%llu\n", (unsigned long long)t);
    } else {
        // Recover the monomials witnessing a row on the fourth bit.
        assert(low == 2 && !R[4].empty() && (R[4][0]&31) == 16);
        puts("obstruction");
        X[0] = 16;
        for (int p = 4; p < D; ++p) if ((X[p>>6]>>(p&63))&1) {
            assert(!R[p].empty());
            printf("%d\n", position[p]);
            int i = p>>6;
            X[i] ^= R[p][i]&(~U(0)<<(p&63));
            for (int t = i+1; t < W; ++t) X[t] ^= R[p][t];
        }
    }
}
