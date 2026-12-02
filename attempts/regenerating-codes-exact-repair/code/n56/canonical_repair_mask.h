#ifndef CANONICAL_REPAIR_MASK_H
#define CANONICAL_REPAIR_MASK_H

#include <algorithm>
#include <array>
#include <cstdint>
#include <utility>

// Edges from selected storage nodes are forced by closure. Canonicalize the
// remaining directed graph with storage membership as part of the vertex color.
inline uint64_t canonical_repair_mask(
    uint64_t mask, int n, const int (&edge_idx)[8][8], const uint64_t (&out_mask)[8]) {
    std::array<int, 8> in_degree{}, out_degree{};
    std::array<std::pair<int, int>, 56> edges{};
    int num_edges = 0;
    int num_nodes = 0;
    for (int source = 0; source < n; ++source) {
        if ((mask >> source) & 1) {
            ++num_nodes;
            continue;
        }
        for (int target = 0; target < n; ++target) {
            if (source != target && ((mask >> edge_idx[source][target]) & 1)) {
                edges[num_edges++] = {source, target};
                ++out_degree[source];
                ++in_degree[target];
            }
        }
    }

    // Storage nodes come first. Any graph isomorphism preserves membership
    // and both free degrees, so only ties within a color need permutation.
    std::array<std::pair<int, int>, 8> order{};
    for (int node = 0; node < n; ++node) {
        int is_unstored = 1 - ((mask >> node) & 1);
        order[node] = {64 * is_unstored + 8 * out_degree[node] + in_degree[node], node};
    }
    std::sort(order.begin(), order.begin() + n);
    uint64_t forced = (uint64_t{1} << num_nodes) - 1;
    for (int node = 0; node < num_nodes; ++node) forced |= out_mask[node];

    std::array<int, 8> labels{};
    uint64_t best = UINT64_MAX;
    auto enumerate = [&](auto& self, int begin) -> void {
        if (begin == n) {
            uint64_t candidate = forced;
            for (int i = 0; i < num_edges; ++i) {
                const auto [source, target] = edges[i];
                candidate |= uint64_t{1} << edge_idx[labels[source]][labels[target]];
            }
            best = std::min(best, candidate);
            return;
        }
        int end = begin + 1;
        while (end < n && order[end].first == order[begin].first) ++end;
        do {
            for (int i = begin; i < end; ++i) labels[order[i].second] = i;
            self(self, end);
            // The ordering of isolated vertices cannot affect the edge mask.
        } while (order[begin].first % 64 != 0 &&
                 std::next_permutation(order.begin() + begin, order.begin() + end));
    };
    enumerate(enumerate, 0);
    return best;
}

#endif
