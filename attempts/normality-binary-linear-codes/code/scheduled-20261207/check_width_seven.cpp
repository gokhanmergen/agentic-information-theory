// Exact exclusions for the pinned Gale–Berlekamp problem at width seven.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
constexpr int size = 64;
constexpr int width = 7;
using Bits = std::uint64_t;
using Values = std::array<int, size>;
using WordArray = std::array<Bits, size>;

void walsh(Values& values) {
    for (int step = 1; step < size; step *= 2) {
        for (int start = 0; start < size; start += 2 * step) {
            for (int i = start; i < start + step; ++i) {
                const int even = values[i];
                const int odd = values[i + step];
                values[i] = even + odd;
                values[i + step] = even - odd;
            }
        }
    }
}

int residue(int number, int modulus) {
    return (number % modulus + modulus) % modulus;
}

struct Case {
    int columns;
    int ceiling;
    int shift;
    int mass;
    bool periodic;
    bool witness = false;
    int base_words = 0;
    int inverse_checks = 0;
};

struct Search {
    Case& item;
    const Values& eigenvalues;
    const Values& shift_transform;
    const WordArray& frequency_masks;
    Bits parity;
    int extra;
    std::array<int, size> odd_residue{};
    std::array<unsigned, width - 1> masks{};

    bool check_counts() const {
        Values transform{};
        for (int x = 0; x < size; ++x) {
            const int shifted = std::abs(width - 2 * std::popcount(unsigned(x)) - item.shift);
            transform[x] = item.ceiling - shifted - 2 * int((parity >> x) & 1);
        }
        for (int point = 0; point < extra; ++point) {
            int x = 0;
            for (int bit = 0; bit < width - 1; ++bit)
                x |= int((masks[bit] >> point) & 1) << bit;
            transform[x] -= 4;
        }

        ++item.inverse_checks;
        walsh(transform);
        for (int frequency = 0; frequency < size; ++frequency) {
            if (transform[frequency] % eigenvalues[frequency] != 0) return false;
            transform[frequency] /= eigenvalues[frequency];
        }
        assert(transform[0] == item.columns - 1);
        walsh(transform);
        return std::all_of(transform.begin(), transform.end(), [&](int value) {
            return value % size == 0 && (item.periodic || value >= 0);
        });
    }

    // A group is a mask of slots with identical coordinates assigned so far.
    // Label slots within each group so the ones in the next bit come first.
    bool assign_bit(int bit, const std::vector<unsigned>& groups) {
        if (bit == width - 1) return check_counts();
        return assign_group(bit, groups, 0, 0);
    }

    bool assign_group(int bit, const std::vector<unsigned>& groups,
                      std::size_t group, unsigned candidate) {
        if (group < groups.size()) {
            unsigned remaining = groups[group];
            for (;;) {
                if (assign_group(bit, groups, group + 1,
                                 candidate | (groups[group] ^ remaining))) return true;
                if (remaining == 0) return false;
                remaining &= remaining - 1;
            }
        }
        if (std::popcount(candidate) % 5 != odd_residue[1 << bit]) return false;
        for (int other = 0; other < bit; ++other) {
            const int frequency = (1 << bit) | (1 << other);
            if (std::popcount(candidate ^ masks[other]) % 5 != odd_residue[frequency])
                return false;
        }
        masks[bit] = candidate;
        std::vector<unsigned> next_groups;
        for (unsigned slots : groups) {
            if (const unsigned ones = slots & candidate) next_groups.push_back(ones);
            if (const unsigned zeros = slots & ~candidate) next_groups.push_back(zeros);
        }
        return assign_bit(bit + 1, next_groups);
    }

    bool run() {
        ++item.base_words;
        for (int f = 1; f < size; ++f) {
            if (eigenvalues[f] != 20) continue;
            const int odd_in_parity = std::popcount(parity & frequency_masks[f]);
            const int numerator = shift_transform[f] + 2 * item.mass;
            assert(numerator % 4 == 0);
            odd_residue[f] = residue(3 * (numerator / 4 - odd_in_parity), 5);
            if (odd_residue[f] > extra) return false;
        }
        return assign_bit(0, extra == 0 ? std::vector<unsigned>{}
                                        : std::vector<unsigned>{(1u << extra) - 1});
    }
};

int bowlin_peak(int columns) {
    const int mod32 = columns % 32;
    const int mod64 = columns % 64;
    const std::array zero32{7, 12, 14, 16, 17, 22, 24, 26, 27};
    const std::array zero64{3, 8, 18, 34, 36, 38, 43, 51, 63};
    int loss = !(std::ranges::find(zero32, mod32) != zero32.end() ||
                 std::ranges::find(zero64, mod64) != zero64.end());
    const std::array loss1{3, 14, 17, 18, 36, 49};
    const std::array loss2{1, 2, 5, 10, 26};
    if (std::ranges::find(loss1, columns) != loss1.end()) loss = 1;
    if (std::ranges::find(loss2, columns) != loss2.end()) loss = 2;
    return width * columns - 2 * (154 * columns / 64 - loss);
}

std::vector<Bits> constant_sum_basis() {
    std::array<Bits, size> translates{};
    for (int a = 0; a < size; ++a) {
        for (int x = 0; x < size; ++x) {
            const int coeff = (std::abs(width - 2 * std::popcount(unsigned(x ^ a))) - 1) / 2;
            translates[a] |= Bits(coeff & 1) << x;
        }
    }
    std::array<Bits, size> pivots{};
    std::vector<Bits> generators;
    for (int a = 1; a < size; ++a) {
        Bits word = translates[a] ^ translates[0];
        while (word != 0) {
            const int pivot = std::countr_zero(word);
            if (pivots[pivot] == 0) {
                pivots[pivot] = word;
                generators.push_back(word);
                break;
            }
            word ^= pivots[pivot];
        }
    }
    return generators;
}

Bits base_parity(const Case& item) {
    Bits base = 0;
    for (int x = 0; x < size; ++x) {
        const int distance = width - 2 * std::popcount(unsigned(x));
        const int shifted = std::abs(distance - item.shift);
        const int value = item.ceiling - shifted - (item.columns - 1) * std::abs(distance);
        assert(value % 2 == 0);
        base |= Bits(residue(value / 2, 2)) << x;
    }
    return base;
}
}  // namespace

int main() {
    std::vector<Case> cases;
    std::vector<std::pair<int, int>> larger;
    Values eigenvalues{};
    for (int x = 0; x < size; ++x) eigenvalues[x] = std::abs(width - 2 * std::popcount(unsigned(x)));
    walsh(eigenvalues);
    assert(eigenvalues[0] == 140);
    WordArray frequency_masks{};
    for (int f = 1; f < size; ++f) {
        if (std::popcount(unsigned(f)) <= 2)
            assert(eigenvalues[f] == 20);
        else
            assert(std::abs(eigenvalues[f]) == 4);
        for (int x = 0; x < size; ++x)
            frequency_masks[f] |= Bits(std::popcount(unsigned(f & x)) % 2) << x;
    }

    // Through 70 are individual lengths. The next 64 are periodic representatives.
    for (int columns = 7; columns <= 134; ++columns) {
        for (const int shift : {-2, -4, -6}) {
            const int ceiling = bowlin_peak(columns) - 2;
            int slack = size * ceiling - (columns - 1) * eigenvalues[0];
            for (int x = 0; x < size; ++x)
                slack -= std::abs(width - 2 * std::popcount(unsigned(x)) - shift);
            if (slack < 0) continue;
            assert(slack % 2 == 0);
            if (slack / 2 > 33) larger.emplace_back(columns, shift);
            else cases.push_back({columns, ceiling, shift, slack / 2, columns >= 71});
        }
    }
    const std::vector<std::pair<int, int>> expected_larger{{26, -2}};
    assert(larger == expected_larger);
    assert(cases.size() == 22);
    const auto basis = constant_sum_basis();
    assert(basis.size() == 27);
    for (int shift : {-2, -4, -6}) {
        Values shift_transform{};
        for (int x = 0; x < size; ++x)
            shift_transform[x] = std::abs(width - 2 * std::popcount(unsigned(x)) - shift);
        walsh(shift_transform);
        for (auto& item : cases) {
            if (item.shift != shift) continue;
            Bits parity = base_parity(item);
            for (unsigned step = 0; step < (1u << basis.size()); ++step) {
                if (step != 0) parity ^= basis[std::countr_zero(step)];
                const int spare = item.mass - std::popcount(parity);
                if (spare < 0 || spare % 2 != 0) continue;
                Search search{item, eigenvalues, shift_transform, frequency_masks, parity, spare / 2};
                if (search.run()) {
                    item.witness = true;
                    break;
                }
            }
        }
    }

    int total_base_words = 0;
    int total_inverse_checks = 0;
    for (const auto& item : cases) {
        assert(!item.witness);
        total_base_words += item.base_words;
        total_inverse_checks += item.inverse_checks;
    }
    std::cout << cases.size() << " exclusions, " << total_base_words
              << " parity vectors admitted by the mass test, "
              << total_inverse_checks << " exact inverse checks\n";
    for (const auto& item : cases)
        std::cout << item.columns << ' ' << item.shift << ' ' << item.mass << ' '
                  << item.base_words << ' ' << item.inverse_checks << ' '
                  << (item.witness ? "feasible" : "excluded") << '\n';
    for (const auto& [columns, shift] : larger)
        std::cout << columns << ' ' << shift << " skipped\n";
}
