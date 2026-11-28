// Integer Bellman bounds for the 16 clocks around one positive native triple.
// The companion Python program supplies certified rate and Poisson intervals.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Value = std::int64_t;
constexpr int clocks = 16;
constexpr int states = 1 << clocks;
constexpr Value scale = 1 << 30;
using Band = std::array<int, 2>;

unsigned failed_rows(int origin, int word, int outside) {
    std::array<int, 7> raw{
        outside & 1, (outside >> 1) & 1, word & 1, (word >> 1) & 1,
        (word >> 2) & 1, (outside >> 2) & 1, (outside >> 3) & 1
    };
    unsigned failed = 0;
    for (int j = 0; j < 5; ++j) {
        int offset = (origin + j - 2) % 3 == 0 ? 1 : 0;
        int negated = 1 - raw[j + offset];
        int selector = (word >> (8 + j)) & 1;
        int gate = (word >> (3 + j)) & 1;
        if (gate != selector * negated)
            failed |= 1u << (5*j + 2*selector + negated);
        if (gate && !raw[j + 1 - offset] && !raw[j + 2])
            failed |= 1u << (5*j + 4);
    }
    for (int i = 0; i < 3; ++i)
        if (raw[i+2] && !(word & (1 << (13+i)))) failed |= 1u << (25+i);
    return failed;
}

struct Phase {
    std::array<Band, 64> rates;
    std::vector<Value> poisson;
    bool passive;
};

struct Game {
    // Indexed by the clock and the word with that clock's bit removed.
    std::array<std::vector<std::uint64_t>, 8> changes;

    explicit Game(int origin) {
        for (auto &table : changes) table.resize(states/2);
        std::vector<unsigned> failed(states);
        for (int outside = 0; outside < 16; ++outside) {
            for (int s = 0; s < states; ++s) failed[s] = failed_rows(origin, s, outside);
            for (int bit = 0; bit < 8; ++bit) {
                int stride = 1 << bit;
                for (int base = 0; base < states; base += 2*stride)
                    for (int j = 0; j < stride; ++j) {
                        unsigned left = failed[base+j], right = failed[base+j+stride];
                        int plus = __builtin_popcount(right & ~left);
                        int minus = __builtin_popcount(left & ~right);
                        if (plus > 7 || minus > 7) throw std::logic_error("row count");
                        changes[bit][base/2+j] |= std::uint64_t{1} << (8*plus+minus);
                    }
            }
        }
    }

    std::vector<Value> interval(std::vector<Value> value, const Phase &phase) const {
        std::array<std::vector<Band>, 8> bounds;
        for (int bit = 0; bit < 8; ++bit) {
            bounds[bit].reserve(states/2);
            for (auto mask : changes[bit]) {
                Band union_band{2, 0};
                for (; mask; mask &= mask-1) {
                    auto rate = phase.rates[__builtin_ctzll(mask)];
                    union_band[0] = std::min(union_band[0], rate[0]);
                    union_band[1] = std::max(union_band[1], rate[1]);
                }
                bounds[bit].push_back(union_band);
            }
        }
        std::vector<Value> total(states), acc(states);
        for (std::size_t jumps = 0; jumps < phase.poisson.size(); ++jumps) {
            if (jumps) {
                std::fill(acc.begin(), acc.end(), 0);
                for (int bit = 0; bit < clocks; ++bit) {
                    int stride = 1 << bit;
                    for (int base = 0; base < states; base += 2*stride)
                        for (int j = 0; j < stride; ++j) {
                            int index = base+j;
                            Value a = value[index], b = value[index+stride];
                            Value twice;
                            if (bit < 8) {
                                auto band = bounds[bit][base/2+j];
                                twice = 2*a + (b-a)*band[b < a];
                            } else {
                                twice = 2*(phase.passive ? a : std::min(a,b));
                            }
                            acc[index] += twice;
                            acc[index+stride] += twice;
                        }
                }
                for (int s = 0; s < states; ++s) value[s] = acc[s]/(2*clocks);
            }
            for (int s = 0; s < states; ++s) total[s] += phase.poisson[jumps]*value[s];
        }
        for (auto &v : total) v /= scale;
        return total;
    }
};

int main() {
    int tests;
    std::cin >> tests;
    for (int k = 0; k < tests; ++k) {
        int origin, word, outside;
        unsigned expected;
        std::cin >> origin >> word >> outside >> expected;
        if (failed_rows(origin,word,outside) != expected) throw std::logic_error("printed rows");
    }
    std::array<Game, 3> games{Game(0), Game(1), Game(2)};
    int cases;
    std::cin >> cases;
    for (int k = 0; k < cases; ++k) {
        int slabs;
        std::cin >> slabs;
        std::vector<Phase> phases(slabs);
        for (auto &phase : phases) {
            int count;
            std::cin >> phase.passive >> count;
            for (auto &rate : phase.rates) std::cin >> rate[0] >> rate[1];
            phase.poisson.resize(count);
            for (auto &weight : phase.poisson) std::cin >> weight;
        }
        for (auto &game : games) {
            std::vector<Value> value(states);
            for (int s = 0; s < states; ++s) value[s] = (s % 8 == 0) ? scale : 0;
            for (auto it = phases.rbegin(); it != phases.rend(); ++it)
                value = game.interval(std::move(value), *it);
            std::cout << value[0] << ' ';
        }
        std::cout << '\n' << std::flush;
    }
    return !std::cin;
}
