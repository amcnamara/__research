// Exact memory-bounded minimax on original 4-by-4 matrix-entry queries.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int side = 4;
constexpr int cells = side * side;
constexpr unsigned full = (1u << cells) - 1;

enum class Task { all, one_extra_mask, one_extra_named };

struct Prices {
    std::vector<unsigned> permutations;
    std::vector<bool> matchable;
    std::vector<unsigned> essential;
    std::array<int, cells + 1> powers{};
    std::vector<std::int8_t> memo;
    std::uint64_t states = 0;
    Task task;

    explicit Prices(Task kind) : matchable(full + 1), essential(full + 1, full), task(kind) {
        std::array<int, side> columns{};
        std::iota(columns.begin(), columns.end(), 0);
        do {
            unsigned matching = 0;
            for (int row = 0; row < side; ++row) {
                matching |= 1u << (row * side + columns[row]);
            }
            permutations.push_back(matching);
        } while (std::next_permutation(columns.begin(), columns.end()));
        for (unsigned mask = 0; mask <= full; ++mask) {
            for (unsigned p : permutations) {
                if ((p & mask) == p) {
                    matchable[mask] = true;
                    essential[mask] &= p;
                }
            }
        }
        powers[0] = 1;
        for (int i = 0; i < cells; ++i) powers[i + 1] = 3 * powers[i];
        memo.assign(powers[cells], -1);
    }

    bool terminal(unsigned lower, unsigned upper) const {
        if (task == Task::all) return !matchable[upper] || matchable[lower | essential[upper]];
        unsigned required = 0, prohibited = 0;
        for (unsigned p : permutations) {
            if ((p & upper) != p) continue;
            unsigned extra = lower & ~p;
            if ((extra & (extra - 1)) != 0) continue;
            if (task == Task::one_extra_named && required != 0 && p != required) return false;
            required |= p;
            prohibited |= extra == 0 ? (upper & ~p) : extra;
            if (task == Task::one_extra_mask && (required & prohibited) != 0) return false;
        }
        return true;
    }

    int depth(unsigned lower, unsigned upper, int index) {
        auto& stored = memo[index];
        if (stored >= 0) return stored;
        ++states;
        if (terminal(lower, upper)) return stored = 0;
        int best = cells;
        unsigned unknown = upper ^ lower;
        while (unknown) {
            int cell = __builtin_ctz(unknown);
            unsigned bit = 1u << cell;
            unknown ^= bit;
            int zero = depth(lower, upper ^ bit, index + powers[cell]);
            if (zero + 1 >= best) continue;
            int one = depth(lower | bit, upper, index + 2 * powers[cell]);
            best = std::min(best, 1 + std::max(zero, one));
        }
        return stored = static_cast<std::int8_t>(best);
    }
};
}

int main() {
    for (auto task : {Task::all, Task::one_extra_mask, Task::one_extra_named}) {
        Prices solver(task);
        int price = solver.depth(0, full, 0);
        const char* label = task == Task::all ? "all mask and named"
                         : task == Task::one_extra_mask ? "one-extra mask" : "one-extra named";
        std::cout << "Side four " << label << " depth " << price
                  << ", evaluated states " << solver.states << std::endl;
        int expected = task == Task::all ? 12 : task == Task::one_extra_mask ? 7 : 9;
        if (price != expected) throw std::logic_error("side-four minimax regression");
    }
}
