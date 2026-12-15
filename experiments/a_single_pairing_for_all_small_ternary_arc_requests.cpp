// Exhaust oriented simple 4-regular charts through the requested order.
// Compile with c++ -O3 -std=c++20. Only one orientation needs to be
// considered per orbit of the rotations of the first permutation.
// Counts include repeated presentations of isomorphic signed graphs.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using namespace std;
using U = uint32_t;
bool done;
int n, a[32], p[16][4], s[32], known[16], tab[16][4][81][16], pp[16][4];
U gauge[512], reverseQ[2048], flip[65536];
int L;
U pairmask[2048], easy[2048];
int norep = 0, needSwitch = 0;
U V[16], N, GOOD, ANY, ALL;
vector<U> cuts, frames;
// Visit vertices in a fixed order, preferring those with more already
// determined ports. tab is indexed by position, the two incoming signs,
// and the ternary readings of the already known ports (other digits zero).
void setup() {
  U seen = 0;
  int used = 0;
  for (int i = 0; i < n; i++) {
    int v = -1;
    for (int j = 0; j < n; j++)
      if (!(used >> j & 1) &&
          (v < 0 || popcount(seen & V[j]) > popcount(seen & V[v])))
        v = j;
    used |= 1 << v;
    known[i] = 0;
    for (int j = 0; j < 4; j++) {
      pp[i][j] = p[v][j];
      if (seen >> p[v][j] & 1)
        known[i] |= 1 << j;
    }
    seen |= V[v];
    for (int z = 0; z < 4; z++) {
      for (auto &r : tab[i][z])
        r[0] = 0;
      for (int h = 0; h < 81; h++) {
        int x = h % 3, y = h / 3 % 3, u = h / 9 % 3, w = h / 27;
        if ((x + y - u - w) % 3 || (x != y && u != w))
          continue;
        int t = (z & 1 ? (3 - x) % 3 : x) + 3 * (z & 2 ? (3 - y) % 3 : y) +
                9 * u + 27 * w,
            k = 0;
        for (int m = 0, d = 1; m < 4; m++, d *= 3)
          if (known[i] >> m & 1)
            k += t / d % 3 * d;
        auto &R = tab[i][z][k];
        R[++R[0]] = t;
      }
    }
  }
}
// X records nonzero links. Negation lets the first nonzero be one.
// At a leaf, test the first pair after switching the two tail vertices.
// Conservation forces the other two negatives to cancel as well.
void dfs(int i, U X) {
  if (i == n) {
    ANY |= X;
    for (int j = 0; j < L; j++) {
      auto p = pairmask[j];
      if (popcount(p & X) % 2 == 0 &&
          (!(X & p) ||
           ((s[countr_zero(p)] + (1 + reverseQ[j]) * s[31 - countl_zero(p)]) %
                3 ==
            0))) {
        GOOD |= X;
        easy[j] |= X;
        if (easy[j] == ALL) {
          done = true;
          return;
        }
      }
    }
    return;
  }
  auto &[x, y, u, w] = pp[i];
  int z = ((N >> x) & 1) + 2 * ((N >> y) & 1);
  int k = ((known[i] & 1) ? s[x] : 0) + ((known[i] & 2) ? s[y] * 3 : 0) +
          ((known[i] & 4) ? s[u] * 9 : 0) + ((known[i] & 8) ? s[w] * 27 : 0);
  auto &R = tab[i][z][k];
  for (int j = 1; j <= R[0]; j++) {
    int t = R[j];
    s[x] = t % 3;
    s[y] = t / 3 % 3;
    s[u] = t / 9 % 3;
    s[w] = t / 27;
    if (!X && (s[x] ? s[x] : s[y] ? s[y] : s[u] ? s[u] : s[w]) == 2)
      continue;
    dfs(i + 1,
        X | U(!!s[x]) << x | U(!!s[y]) << y | U(!!s[u]) << u | U(!!s[w]) << w);
    if (done)
      return;
  }
}

long graphs = 0, checked = 0, total = 0, zero = 0, single = 0;
int P[16], Q[16], part[16], len;

// Gray order of switches not containing the last vertex.
// No cut longer than eight can yield four or fewer negatives.
// Keep the least four-edge mask in each switching class.
void check() {
  for (int j = 0; j < 2 * n; j++) {
    int x = a[j] / 2, y = j / 2;
    V[x] |= 1u << a[j];
    V[y] |= 1u << a[j];
  }
  for (int i = 0; i < n; i++) {
    p[i][0] = a[2 * i];
    p[i][1] = a[2 * i + 1];
    p[i][2] = 2 * i;
    p[i][3] = 2 * i + 1;
  }
  cuts.clear();
  U B = 0;
  for (int i = 1; i < (1 << (n - 1)); i++) {
    B ^= V[countr_zero((unsigned)i)];
    if (popcount(B) < 4)
      return;
    if (popcount(B) <= 8) {
      flip[cuts.size()] = i ^ (i >> 1);
      cuts.push_back(B);
    }
  }
  graphs++;
  setup();
  for (int j = 0; j < 2 * n; j++)
    for (int k = 0; k < j; k++)
      for (int l = 0; l < k; l++)
        for (int h = 0; h < l; h++) {
          N = 1u << j | 1u << k | 1u << l | 1u << h;
          bool ok = 1;
          frames = {N};
          gauge[0] = 0;
          int idx = -1;
          for (U B : cuts) {
            ++idx;
            U D = N ^ B;
            if (popcount(D) < 4 || (popcount(D) == 4 && D < N)) {
              ok = 0;
              break;
            }
            if (popcount(D) == 4) {
              gauge[frames.size()] = flip[idx];
              frames.push_back(D);
            }
          }
          if (!ok)
            continue;
          checked++;
          total += frames.size();
          single += frames.size() == 1;
          L = 0;
          int k1 = 0;
          for (U F : frames) {
            int v = countr_zero(F);
            for (U b = F & (F - 1); b; b &= b - 1) {
              reverseQ[L] = ((gauge[k1] >> (v / 2)) ^
                             (gauge[k1] >> (countr_zero(b) / 2))) &
                            1;
              pairmask[L++] = (1u << v) | (b & -b);
            }
            k1++;
          }
          done = false;
          ANY = GOOD = 0;
          fill(easy, easy + L, 0);
          dfs(0, 0);
          bool no = *max_element(easy, easy + L) != ANY;
          if (no) {
            bool commonFrame = false;
            for (int i = 0; i < L; i += 3)
              if ((easy[i] | easy[i + 1] | easy[i + 2]) == ANY)
                commonFrame = true;
            if (!commonFrame)
              needSwitch++;
            if (!norep || (!commonFrame && needSwitch == 1)) {
              cout << "example A=[";
              for (int i = 0; i < 2 * n; i++)
                cout << a[i] << ",";
              cout << "]; N={";
              for (int i = 0; i < 2 * n; i++)
                if (N >> i & 1)
                  cout << i << ",";
              cout << "}; common frame " << commonFrame << " supports ";
              for (int i = 0; i < L; i++)
                cout << easy[i] << ",";
              cout << endl;
            }
            norep++;
          }
          zero += popcount(ALL & ~ANY);
          if (ANY & ~GOOD) {
            cout << "A=[";
            for (int i = 0; i < 2 * n; i++)
              cout << a[i] << ",";
            cout << "]; N={";
            for (int i = 0; i < 2 * n; i++)
              if (N >> i & 1)
                cout << i << ",";
            cout << "}; e=" << countr_zero(ANY & ~GOOD) << " # " << graphs
                 << " " << frames.size() << " " << checked << endl;
            exit(1);
          }
        }
}
int rot[16];
// P runs over cycle types. Q is the second factor, with no loops,
// reversed links or duplicates in their union.
bool canonical(int r, int begin) {
  if (r == len) {
    int T[16];
    for (int i = 0; i < n; i++)
      T[rot[i]] = rot[Q[i]];
    return !lexicographical_compare(T, T + n, Q, Q + n);
  }
  for (int t = 0; t < part[r]; t++) {
    for (int i = 0; i < part[r]; i++)
      rot[begin + i] = begin + (i + t) % part[r];
    if (!canonical(r + 1, begin + part[r]))
      return false;
  }
  return true;
}
void second(int i, U used) {
  if (i == n) {
    if (!canonical(0, 0))
      return;
    fill(V, V + n, 0);
    for (int j = 0; j < n; j++) {
      a[2 * P[j]] = 2 * j;
      a[2 * Q[j] + 1] = 2 * j + 1;
    }
    check();
    return;
  }
  for (int j = 0; j < n; j++)
    if (!(used >> j & 1) && j != i && P[i] != j && P[j] != i &&
        (j > i || Q[j] != i)) {
      Q[i] = j;
      second(i + 1, used | 1u << j);
    }
}
void first(int i, int least) {
  if (i == n) {
    second(0, 0);
    return;
  }
  for (int d = least; i + d <= n; d++) {
    for (int j = 0; j < d; j++)
      P[i + j] = i + (j + 1) % d;
    part[len++] = d;
    first(i + d, d);
    --len;
  }
}
int main(int argc, char **argv) {
  int top = argc == 2 ? atoi(argv[1]) : 10;
  if (top < 5 || top > 10)
    return 2;
  for (n = 5; n <= top; n++) {
    ALL = (1u << (2 * n)) - 1;
    needSwitch = norep = graphs = checked = total = zero = single = 0;
    first(0, 3);
    cout << "size " << n << " graphs " << graphs << " signatures " << checked
         << " frames " << total << " single " << single << " impossible "
         << zero << " no_common_pair " << norep << " no_common_frame "
         << needSwitch << endl;
    if (n > 5 && n < 10 && norep)
      return 3;
  }
}
