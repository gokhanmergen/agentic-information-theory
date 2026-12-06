#!/usr/bin/env python3
"""Exact finite checks for the synchronization Markov approximation proof."""

from itertools import product


def bits(length):
    return ("".join(word) for word in product("01", repeat=length))


def marker_family(length):
    zero_count = (2 * length - 1).bit_length()
    zeros = "0" * zero_count
    return [
        zeros + "1" + interior + "1"
        for interior in bits(length - zero_count - 2)
        if zeros not in interior
    ]


def check_markers():
    checks = 0
    for length in range(6, 19):
        family = marker_family(length)
        assert 32 * length * len(family) >= 2**length
        checks += 1
        for overlap in range(1, length):
            prefixes = {word[:overlap] for word in family}
            suffixes = {word[-overlap:] for word in family}
            assert prefixes.isdisjoint(suffixes)
            checks += 1
    return checks


def check_contexts():
    marker = marker_family(6)[0]
    checks = 0
    for length in range(1, 8):
        payloads = [word for word in bits(length) if marker not in word]
        period = length + len(marker)
        order = period + len(marker)
        decoded = {}
        for previous, current in product(payloads, repeat=2):
            stream = (marker + previous) * 2 + marker + current
            for position in range(period):
                index = 2 * period + position
                context = stream[index - order:index]
                marker_start = context.rfind(marker)
                assert marker_start >= 0
                recovered_position = (order - marker_start) % period
                assert recovered_position == position
                payload_prefix = current[:max(0, position - len(marker))]
                state = (position, payload_prefix)
                assert decoded.setdefault(context, state) == state
                checks += 1
    return checks


def check_order_budget():
    checks = 0
    for order in range(64, 100_001):
        log_order = (order - 1).bit_length()
        marker = log_order + 2 * (log_order - 1).bit_length() + 8
        payload = order - 2 * marker
        assert payload >= 1
        assert marker <= 5 * log_order
        assert 256 * order * log_order**2 <= 2**marker
        assert 2 * 32 * marker * payload <= 2**marker
        checks += 1
    return checks


if __name__ == "__main__":
    print(f"{check_markers():,} exact marker family and overlap checks")
    print(f"{check_contexts():,} exact sliding-context checks")
    print(f"{check_order_budget():,} exact order budget checks")
