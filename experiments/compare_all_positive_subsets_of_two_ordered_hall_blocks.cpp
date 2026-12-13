// Compare every ordered strict positive pair. Input is 2^18 named
// 12-bit reports stored as native uint16_t, zero on negative inputs.
// Output on stdout is the table of longest positive runs in byte order.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

constexpr int size = 1 << 18;
static std::uint16_t report[size];
static unsigned char height[size], changes[size], least[size], most[size];
static int witness[size];

bool first(int mask) {
    const int a = 7 | (7 << 6);
    return __builtin_popcount(report[mask] & a) == 4;
}

int main(int argc, char** argv) {
    assert(argc == 3);
    assert(std::fread(report, sizeof(report[0]), size, stdin) == size);
    long long positive = 0, covers = 0, changed = 0;
    for (int g = 0; g < size; ++g) {
        if (!report[g]) continue;
        int best = 1, minimum = 0, maximum = 0, anywhere = 0;
        for (int h = (g - 1) & g; h; h = (h - 1) & g) {
            if (!report[h]) continue;
            ++positive;
            const int different = report[g] != report[h];
            if (__builtin_popcount(g ^ h) == 1) {
                ++covers;
                changed += different;
            }
            const int flip = first(g) != first(h);
            anywhere = std::max(anywhere, changes[h] + flip);
            const int value = height[h] + different;
            if (value < best) continue;
            if (value > best) {
                best = value;
                minimum = 19;
                maximum = -1;
            }
            minimum = std::min(minimum, least[h] + flip);
            if (maximum < most[h] + flip) {
                maximum = most[h] + flip;
                witness[g] = h;
            }
        }
        height[g] = best;
        least[g] = minimum;
        most[g] = maximum;
        changes[g] = anywhere;
    }
    constexpr int top = size - 1;
    std::fprintf(stderr, "Positive pairs %lld, covers %lld, changed %lld. "
                 "Prices %d %d %d. Tag changes at eleven runs %d..%d, anywhere %d.\n",
                 positive, covers, changed, height[511], height[511 << 9],
                 height[top], least[top], most[top], changes[top]);
    assert(positive == 142859930 && covers == 1683504);
    assert(height[511] == 6 && height[511 << 9] == 6 && height[top] == 11);
    assert(changes[top] == std::atoi(argv[1]) && most[top] == changes[top]);
    assert(least[top] == std::atoi(argv[2]));
    for (int g = top; g; g = witness[g])
        std::fprintf(stderr, "%x:%x ", g, report[g]);
    std::fputc('\n', stderr);
    assert(std::fwrite(height, sizeof(height[0]), size, stdout) == size);
}
