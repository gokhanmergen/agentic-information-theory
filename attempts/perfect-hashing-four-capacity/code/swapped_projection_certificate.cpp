#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

namespace {

using CoordinateMasks = std::array<std::array<unsigned, 2>, 9>;

constexpr CoordinateMasks coordinate_masks{{
    {27, 21}, {31, 25}, {18, 10}, {3, 15}, {8, 13}, {19, 23},
    {16, 17}, {7, 29}, {2, 28},
}};
constexpr std::array<unsigned, 3> label_masks{9, 11, 20};
constexpr CoordinateMasks alternate_coordinate_masks{{
    {15, 22}, {6, 10}, {3, 17}, {8, 21}, {5, 26}, {7, 19},
    {4, 24}, {9, 23}, {11, 16},
}};
constexpr std::array<unsigned, 3> alternate_label_masks{1, 2, 13};
constexpr std::array<unsigned, 3> check_masks{151, 2360, 3650};
constexpr std::array<unsigned, 3> projection_masks{9, 343, 516};
constexpr std::array<std::array<unsigned, 2>, 6> edges{{
    {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
}};

unsigned parity(unsigned bits) {
    return std::popcount(bits) % 2;
}

bool separates_zero(unsigned a, unsigned b, unsigned c) {
    return a != 0 && b != 0 && c != 0 && a != b && a != c && b != c;
}

unsigned index3(unsigned a, unsigned b, unsigned c, unsigned width) {
    return a | (b << width) | (c << (2 * width));
}

std::array<unsigned, 512> local_failures(const CoordinateMasks& coordinates,
                                         const std::array<unsigned, 3>& ports) {
    std::array<std::array<unsigned, 9>, 32> symbols{};
    std::array<unsigned, 32> labels{};
    std::array<unsigned, 8> fibers{};
    for (unsigned u = 0; u < symbols.size(); ++u) {
        for (unsigned i = 0; i < coordinates.size(); ++i) {
            const auto [h, k] = coordinates[i];
            symbols[u][i] = parity(h & u) | (parity(k & u) << 1);
        }
        assert(u == 0 || symbols[u] != symbols[0]);
        for (unsigned j = 0; j < ports.size(); ++j) {
            labels[u] |= parity(ports[j] & u) << j;
        }
        ++fibers[labels[u]];
    }
    for (unsigned size : fibers) {
        assert(size == 4);
    }

    std::array<unsigned, 512> histogram{};
    unsigned plane_failures = 0;
    for (unsigned a = 0; a < symbols.size(); ++a) {
        for (unsigned b = 0; b < symbols.size(); ++b) {
            for (unsigned c = 0; c < symbols.size(); ++c) {
                bool separated = false;
                for (unsigned i = 0; i < coordinates.size(); ++i) {
                    separated |= separates_zero(symbols[a][i], symbols[b][i], symbols[c][i]);
                }
                if (!separated) {
                    ++histogram[index3(labels[a], labels[b], labels[c], 3)];
                    plane_failures += c == (a ^ b);
                }
            }
        }
    }
    assert(plane_failures == 94);
    return histogram;
}

struct ProjectedWord {
    std::array<unsigned, 4> labels{};
    std::array<unsigned, 6> cross_symbols{};
    unsigned projection = 0;
};

std::vector<ProjectedWord> projected_words(unsigned width) {
    std::vector<ProjectedWord> words;
    std::vector<unsigned> fibers(1u << width);
    for (unsigned u = 0; u < 4096; ++u) {
        bool allowed = true;
        for (unsigned check : check_masks) {
            allowed &= parity(u & check) == 0;
        }
        if (!allowed) {
            continue;
        }

        ProjectedWord word;
        for (unsigned v = 0; v < word.labels.size(); ++v) {
            word.labels[v] = (u >> (3 * v)) & 7;
        }
        std::array<unsigned, 4> next_bit{};
        for (unsigned i = 0; i < edges.size(); ++i) {
            const auto [v, w] = edges[i];
            const unsigned a = (word.labels[v] >> next_bit[v]++) & 1;
            const unsigned b = (word.labels[w] >> next_bit[w]++) & 1;
            word.cross_symbols[i] = a | (b << 1);
        }
        for (unsigned j = 0; j < width; ++j) {
            word.projection |= parity(u & projection_masks[j]) << j;
        }
        ++fibers[word.projection];
        words.push_back(word);
    }
    assert(words.size() == 512);
    for (unsigned size : fibers) {
        assert(size == words.size() / fibers.size());
    }
    return words;
}

}  // namespace

int main(int argc, char** argv) {
    const std::string_view mode = argc == 2 ? argv[1] : "";
    const bool alternate = mode == "--alternate-three-bit";
    if (argc > 2 || (argc == 2 && !alternate && mode != "--three-bit")) {
        std::cerr << "usage: swapped_projection_certificate [--three-bit|--alternate-three-bit]\n";
        return 1;
    }
    const unsigned width = argc == 2 ? 3 : 2;
    const auto histogram = local_failures(coordinate_masks, label_masks);
    const auto first_histogram = alternate
        ? local_failures(alternate_coordinate_masks, alternate_label_masks)
        : histogram;
    const auto words = projected_words(width);
    std::vector<std::uint64_t> counts(1u << (3 * width));
    for (const auto& a : words) {
        for (const auto& b : words) {
            for (const auto& c : words) {
                bool separated = false;
                for (unsigned i = 0; i < edges.size(); ++i) {
                    separated |= separates_zero(a.cross_symbols[i], b.cross_symbols[i],
                                                c.cross_symbols[i]);
                }
                if (separated) {
                    continue;
                }
                std::uint64_t lifts = 1;
                for (unsigned v = 0; v < a.labels.size(); ++v) {
                    const auto& local = v == 0 ? first_histogram : histogram;
                    lifts *= local[index3(a.labels[v], b.labels[v], c.labels[v], 3)];
                }
                counts[index3(a.projection, b.projection, c.projection, width)] += lifts;
            }
        }
    }

    std::uint64_t total = 0;
    for (auto count : counts) {
        total += count;
        std::cout << count << '\n';
    }
    assert(total == 26022610843376ULL);
}
