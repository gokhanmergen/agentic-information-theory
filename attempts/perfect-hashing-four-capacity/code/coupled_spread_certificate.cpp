#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {

constexpr std::array<std::array<unsigned, 2>, 9> columns{{
    {27, 21}, {31, 25}, {18, 10}, {3, 15}, {8, 13},
    {19, 23}, {16, 17}, {7, 29}, {2, 28},
}};
constexpr std::array<unsigned, 3> port_masks{9, 11, 20};
constexpr std::array<std::array<unsigned, 2>, 6> edges{{
    {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
}};
// A local part of a check is a mask on the three port bits at a vertex.
constexpr std::array<std::array<unsigned, 4>, 3> checks{{
    {7, 2, 2, 0}, {0, 7, 4, 4}, {2, 0, 1, 7},
}};

unsigned parity(unsigned value) {
    return std::popcount(value) % 2;
}

bool separated_from_zero(unsigned a, unsigned b, unsigned c) {
    return a && b && c && a != b && b != c && a != c;
}

unsigned port_label(unsigned message) {
    unsigned label = 0;
    for (unsigned j = 0; j < port_masks.size(); ++j) {
        label |= parity(message & port_masks[j]) << j;
    }
    return label;
}

using Histogram = std::array<unsigned, 512>;

Histogram failure_histogram() {
    std::array<std::array<unsigned, 9>, 32> words{};
    std::array<unsigned, 8> label_counts{};
    for (unsigned u = 0; u < words.size(); ++u) {
        bool nonzero = false;
        for (unsigned i = 0; i < columns.size(); ++i) {
            const auto [h, k] = columns[i];
            words[u][i] = parity(u & h) | (parity(u & k) << 1);
            nonzero |= words[u][i] != 0;
        }
        assert(nonzero == (u != 0));  // The block map is linear and injective.
        ++label_counts[port_label(u)];
    }
    for (unsigned count : label_counts) {
        assert(count == 4);
    }

    Histogram histogram{};
    std::array<unsigned, 8> mask_9_patterns{};
    unsigned total = 0;
    for (unsigned a = 0; a < 32; ++a) {
        for (unsigned b = 0; b < 32; ++b) {
            for (unsigned c = 0; c < 32; ++c) {
                bool separated = false;
                for (unsigned i = 0; i < columns.size(); ++i) {
                    separated |= separated_from_zero(words[a][i], words[b][i], words[c][i]);
                }
                if (!separated) {
                    const auto key = (port_label(a) << 6) | (port_label(b) << 3) | port_label(c);
                    ++histogram[key];
                    const auto pattern = ((port_label(a) & 1) << 2)
                        | ((port_label(b) & 1) << 1) | (port_label(c) & 1);
                    ++mask_9_patterns[pattern];
                    ++total;
                }
            }
        }
    }
    assert(total == 12638);
    for (unsigned pattern : {3U, 5U, 6U}) {
        assert(mask_9_patterns[pattern] == 1648);
    }
    return histogram;
}

// Store the port labels and cross-coordinate symbols of one projected difference.
struct Projection {
    std::array<unsigned, 4> labels;
    std::array<unsigned, 6> cross_symbols;
};

std::vector<Projection> projections() {
    std::vector<Projection> result;
    for (unsigned bits = 0; bits < (1U << 12); ++bits) {
        Projection entry{};
        for (unsigned v = 0; v < entry.labels.size(); ++v) {
            entry.labels[v] = (bits >> (3 * v)) & 7;
        }
        bool valid = true;
        for (const auto& check : checks) {
            unsigned sum = 0;
            for (unsigned v = 0; v < check.size(); ++v) {
                sum ^= parity(check[v] & entry.labels[v]);
            }
            valid &= sum == 0;
        }
        if (!valid) {
            continue;
        }

        std::array<unsigned, 4> next_port{};
        for (unsigned i = 0; i < edges.size(); ++i) {
            const auto [v, w] = edges[i];
            const auto left = (entry.labels[v] >> next_port[v]++) & 1;
            const auto right = (entry.labels[w] >> next_port[w]++) & 1;
            entry.cross_symbols[i] = left | (right << 1);
        }
        result.push_back(entry);
    }
    assert(result.size() == 512);  // The three checks have rank three.
    return result;
}

}  // namespace

int main() {
    const auto histogram = failure_histogram();
    const auto images = projections();
    std::uint64_t failures = 0;
    for (unsigned i = 0; i < images.size(); ++i) {
        const auto& a = images[i];
        for (unsigned j = i; j < images.size(); ++j) {
            const auto& b = images[j];
            for (unsigned k = j; k < images.size(); ++k) {
                const auto& c = images[k];
                bool separated = false;
                for (unsigned edge = 0; edge < edges.size(); ++edge) {
                    separated |= separated_from_zero(
                        a.cross_symbols[edge], b.cross_symbols[edge], c.cross_symbols[edge]);
                }
                if (separated) {
                    continue;
                }

                // Count lifts of the three projections, including repeated messages.
                std::uint64_t lifts = 1;
                for (unsigned v = 0; v < a.labels.size(); ++v) {
                    const auto key = (a.labels[v] << 6) | (b.labels[v] << 3) | c.labels[v];
                    lifts *= histogram[key];
                }
                // Failure is invariant under permuting the three difference vectors.
                const unsigned orders = i == k ? 1 : (i == j || j == k ? 3 : 6);
                failures += orders * lifts;
            }
        }
    }

    constexpr std::uint64_t total = std::uint64_t{1} << 51;
    assert(failures == 26022610843376ULL);
    std::cout << failures << '/' << total << '\n';
}
