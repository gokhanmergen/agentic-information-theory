// Compile with c++ -O3 -std=c++20 on a GCC or Clang target with 128-bit integers.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

constexpr int order = 10;
constexpr int square_order = order * order;
constexpr unsigned vertex_mask = (1U << order) - 1;
using Graph = std::array<unsigned, order>;
using Classes = std::array<int, order>;
using WordMask = __uint128_t;
using Square = std::array<WordMask, square_order>;

Graph decode_graph6(const std::string& line) {
    if (line.size() != 9 || line.front() != 'I' ||
        std::any_of(line.begin(), line.end(), [](char ch) { return ch < '?' || ch > '~'; }) ||
        ((line.back() - '?') & 7) != 0) {
        throw std::runtime_error("invalid graph6 record");
    }
    Graph graph{};
    int bit = 0;
    for (int j = 1; j < order; ++j) {
        for (int i = 0; i < j; ++i, ++bit) {
            if ((line[1 + bit / 6] - '?') & (1 << (5 - bit % 6))) {
                graph[i] |= 1U << j;
                graph[j] |= 1U << i;
            }
        }
    }
    return graph;
}

Graph complement(Graph graph) {
    for (int i = 0; i < order; ++i) {
        graph[i] ^= vertex_mask ^ (1U << i);
    }
    return graph;
}

bool has_four_clique(const Graph& graph) {
    for (int i = 0; i < order; ++i) {
        for (int j = 0; j < i; ++j) {
            if (!(graph[i] & (1U << j))) continue;
            const unsigned common = graph[i] & graph[j];
            for (unsigned rest = common; rest; rest &= rest - 1) {
                if (graph[std::countr_zero(rest)] & common) return true;
            }
        }
    }
    return false;
}

int first_word(WordMask mask) {
    const auto low = static_cast<std::uint64_t>(mask);
    if (low) return std::countr_zero(low);
    return 64 + std::countr_zero(static_cast<std::uint64_t>(mask >> 64));
}

bool find_clique(const Square& neighbors, WordMask candidates, std::vector<int>& witness) {
    if (witness.size() == order) return true;
    // Greedily color the candidates. A clique uses at most one word per color.
    std::array<int, square_order> words;
    std::array<int, square_order> colors;
    int size = 0;
    int color = 0;
    WordMask remaining = candidates;
    while (remaining) {
        ++color;
        WordMask color_class = remaining;
        while (color_class) {
            const int word = first_word(color_class);
            const WordMask bit = WordMask{1} << word;
            words[size] = word;
            colors[size++] = color;
            remaining ^= bit;
            color_class &= ~bit & ~neighbors[word];
        }
    }
    // For a prefix of the color order, its last color bounds the number of
    // additional words. Removing candidates in reverse visits every extension.
    while (size > 0) {
        --size;
        if (witness.size() + colors[size] < order) return false;
        const int word = words[size];
        witness.push_back(word);
        if (find_clique(neighbors, candidates & neighbors[word], witness)) return true;
        witness.pop_back();
        candidates ^= WordMask{1} << word;
    }
    return false;
}

bool has_square_witness(const Graph& distinguishable) {
    Square neighbors{};
    for (int x = 0; x < square_order; ++x) {
        for (int y = 0; y < square_order; ++y) {
            if ((distinguishable[x / order] & (1U << (y / order))) ||
                (distinguishable[x % order] & (1U << (y % order)))) {
                neighbors[x] |= WordMask{1} << y;
            }
        }
    }
    std::vector<int> witness;
    if (!find_clique(neighbors, (WordMask{1} << square_order) - 1, witness)) return false;

    // Recheck each returned pair directly on the input graph.
    for (int i = 0; i < order; ++i) {
        for (int j = 0; j < i; ++j) {
            const int a = witness[i];
            const int b = witness[j];
            bool separates = false;
            for (int divisor : {1, order}) {
                const int from = (a / divisor) % order;
                const int to = (b / divisor) % order;
                separates |= (distinguishable[from] & (1U << to)) != 0;
            }
            if (!separates) throw std::runtime_error("invalid square witness");
        }
    }
    return true;
}

void merge_classes(Classes& classes, int from, int to) {
    std::replace(classes.begin(), classes.end(), from, to);
}

bool consistent_incidence(const Graph& graph, Classes points, Classes lines) {
    // Edges require both cross-incidences. Quotient by the equalities chosen
    // so far and reject any forced incidence between a vertex's own labels.
    Graph incidence{};
    for (int i = 0; i < order; ++i) {
        for (unsigned rest = graph[i]; rest; rest &= rest - 1) {
            incidence[points[i]] |= 1U << lines[std::countr_zero(rest)];
        }
    }
    for (int i = 0; i < order; ++i) {
        if (incidence[points[i]] & (1U << lines[i])) return false;
    }

    for (int i = 0; i < order; ++i) {
        for (int j = 0; j < i; ++j) {
            unsigned common = incidence[i] & incidence[j];
            if (std::popcount(common) < 2) continue;
            const int first_line = std::countr_zero(common);
            common &= common - 1;
            const int second_line = std::countr_zero(common);

            // Two points incident to two lines force equality on one side.
            Classes merged_points = points;
            merge_classes(merged_points, i, j);
            if (consistent_incidence(graph, merged_points, lines)) return true;
            merge_classes(lines, second_line, first_line);
            return consistent_incidence(graph, points, lines);
        }
    }
    return true;
}

int edge_count(const Graph& graph) {
    int degrees = 0;
    for (unsigned neighbors : graph) degrees += std::popcount(neighbors);
    return degrees / 2;
}

}  // namespace

int main() {
    try {
        std::uint64_t checked = 0;
        std::uint64_t square_witnesses = 0;
        std::uint64_t incidence_obstructions = 0;
        Classes identity{};
        for (int i = 0; i < order; ++i) identity[i] = i;

        for (std::string line; std::getline(std::cin, line);) {
            const Graph graph = decode_graph6(line);
            const Graph inverse = complement(graph);
            if (has_four_clique(graph) || has_four_clique(inverse)) continue;
            ++checked;

            const bool graph_denser = edge_count(graph) >= edge_count(inverse);
            const Graph& first = graph_denser ? graph : inverse;
            const Graph& second = graph_denser ? inverse : graph;
            if (!has_square_witness(first) && !has_square_witness(second)) {
                throw std::runtime_error("no square witness for " + line);
            }
            ++square_witnesses;

            if (consistent_incidence(graph, identity, identity)) {
                throw std::runtime_error("incidence constraints survived for " + line);
            }
            ++incidence_obstructions;
        }

        std::cout << "Ramsey graphs checked " << checked
                  << "\nValidated square witnesses " << square_witnesses
                  << "\nIncidence obstructions " << incidence_obstructions << '\n';
        if (!std::cin.eof() || checked != 103706) return 1;
    } catch (const std::runtime_error& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
