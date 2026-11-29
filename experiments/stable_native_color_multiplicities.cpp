// Exact coarsest equitable partition of a disjoint union of two parity-packet graphs.
// The Python driver supplies the literal private template and the ordered base groups.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

struct Part {
    int base, fibers;
    std::vector<std::array<int, 3>> groups;
};

struct PacketGraph {
    int size = 0;
    std::vector<int> role;
    std::vector<std::vector<int>> local;
    std::array<Part, 2> parts;
    std::vector<std::size_t> offsets;
    std::vector<int> incoming, initial, population;

    template <class Visitor> void arcs(Visitor visit) const {
        // Store each directed edge once; its weight is the neighbor count at its source.
        for (const auto &p : parts) {
            int anchor = p.base + p.fibers;
            for (int v = p.base; v < anchor; ++v) visit(v, v, 0);
            visit(anchor, anchor+1, 0);
            visit(anchor+1, anchor, 0);
            int first = anchor+2;
            for (const auto &ports : p.groups) {
                for (int j = 0; j < int(local.size()); ++j) {
                    for (int i : local[j]) {
                        if (i >= 0) {
                            visit(first+j, first+i, 0);
                        } else {
                            int boundary = -1-i;
                            int v = boundary < 3 ? p.base+ports[boundary] : anchor+boundary-3;
                            visit(first+j, v, 0);
                            visit(v, first+j, boundary < 3 ? 1 : 2);
                        }
                    }
                }
                first += int(local.size());
            }
        }
    }

    void read() {
        int width;
        std::cin >> width;
        local.resize(width);
        role.resize(width);
        for (int i=0; i<width; ++i) {
            int degree;
            std::cin >> role[i] >> degree;
            local[i].resize(degree);
            for (int &v : local[i]) std::cin >> v;
        }
        for (auto &p : parts) {
            int groups;
            std::cin >> p.fibers >> groups;
            p.base = size;
            auto next_size = std::int64_t(size)+p.fibers+2+std::int64_t(width)*groups;
            if (groups <= 0 || p.fibers <= 0 || next_size >= (1<<28))
                throw std::length_error("packet graph exceeds the vertex-index range");
            p.groups.resize(groups);
            for (auto &g : p.groups) std::cin >> g[0] >> g[1] >> g[2];
            size = int(next_size);
            initial.insert(initial.end(), p.fibers+2, 0);
            population.insert(population.end(), p.fibers, 4);
            population.insert(population.end(), 2, 1);
            for (int j=0; j<groups; ++j) initial.insert(initial.end(), role.begin(), role.end());
            population.insert(population.end(), width*groups, 16);
        }
        assert(std::cin && size < (1<<28));
        offsets.assign(size+1, 0);
        arcs([&](int, int to, int) { ++offsets[to+1]; });
        for (int i=0; i<size; ++i) offsets[i+1] += offsets[i];
        incoming.resize(offsets.back());
        auto cursor = offsets;
        arcs([&](int from, int to, int w) { incoming[cursor[to]++] = 4*from+w; });
    }
};

struct Range {
    int lo, hi;
    int size() const { return hi-lo; }
};

// Members of each cell occupy one contiguous interval. After a split the largest
// piece keeps the old cell ID (and any pending queue entry); enqueue every other piece.
std::vector<int> stable_colors(const PacketGraph &graph) {
    const int n = graph.size;
    int literals = int(std::count(graph.initial.begin(), graph.initial.end(), 0));
    std::vector<int> color = graph.initial, members(n), position(n);
    std::vector<Range> cells{{0, literals}, {literals, n}};
    cells.reserve(n);
    std::array<int, 2> cursor{0, literals};
    for (int v=0; v<n; ++v) {
        position[v] = cursor[color[v]]++;
        members[position[v]] = v;
    }
    std::deque<int> queue{0, 1};
    std::vector<int> count(n), first(n, -1), next(n), touched_cells;
    std::vector<Range> pieces;
    while (!queue.empty()) {
        Range splitter = cells[queue.front()];
        queue.pop_front();
        touched_cells.clear();
        for (int i=splitter.lo; i<splitter.hi; ++i) {
            const int u = members[i];
            for (auto j=graph.offsets[u]; j<graph.offsets[u+1]; ++j) {
                const int code = graph.incoming[j], v = code/4, c = color[v];
                if (cells[c].size() == 1) continue;
                if (count[v] == 0) {
                    if (first[c] == -1) touched_cells.push_back(c);
                    next[v] = first[c];
                    first[c] = v;
                }
                count[v] += 1 << (2*(code%4));
            }
        }
        for (int c : touched_cells) {
            const Range old = cells[c];
            int middle = old.hi;
            const int first_count = count[first[c]];
            bool uniform = true;
            for (int v=first[c]; v!=-1; v=next[v]) {
                uniform = uniform && count[v] == first_count;
                int prior = position[v], other = members[--middle];
                std::swap(members[prior], members[middle]);
                position[v] = middle;
                position[other] = prior;
            }
            first[c] = -1;
            pieces.clear();
            if (middle > old.lo) pieces.push_back({old.lo, middle});
            if (uniform) {
                pieces.push_back({middle, old.hi});
            } else {
                std::sort(members.begin()+middle, members.begin()+old.hi,
                          [&](int a, int b){ return count[a] < count[b]; });
                int start = middle;
                for (int i=middle; i<old.hi; ++i) {
                    position[members[i]] = i;
                    if (count[members[i]] != count[members[start]]) {
                        pieces.push_back({start, i});
                        start = i;
                    }
                }
                pieces.push_back({start, old.hi});
            }
            for (int i=middle; i<old.hi; ++i) count[members[i]] = 0;
            auto largest = std::max_element(pieces.begin(), pieces.end(),
                                            [](Range a, Range b){ return a.size() < b.size(); });
            cells[c] = *largest;
            for (auto it=pieces.begin(); it!=pieces.end(); ++it) {
                if (it == largest) continue;
                int id = int(cells.size());
                cells.push_back(*it);
                for (int i=it->lo; i<it->hi; ++i) color[members[i]] = id;
                queue.push_back(id);
            }
        }
    }
    return color;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    PacketGraph graph;
    graph.read();
    auto color = stable_colors(graph);
    using Totals = std::array<std::int64_t, 2>;
    std::vector<Totals> populations(*std::max_element(color.begin(), color.end())+1);
    for (int v=0; v<graph.size; ++v)
        populations[color[v]][v >= graph.parts[1].base] += graph.population[v];
    std::map<Totals, int> histogram;
    for (auto p : populations) ++histogram[p];
    for (auto [p, classes] : histogram)
        std::cout << p[0] << ' ' << p[1] << ' ' << classes << '\n';
}
