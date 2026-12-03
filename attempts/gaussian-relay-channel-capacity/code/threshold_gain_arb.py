"""Certify the tail comparisons used for the amplitude-1000 relay witness."""

from flint import arb, ctx, fmpq

ctx.prec = 160


def normal_upper_tail(value):
    return (value / arb(2).sqrt()).erfc() / 2


def normal_positive_excess(value):
    density = (-value**2 / 2).exp() / (2 * arb.pi()).sqrt()
    return density - value * normal_upper_tail(value)


q = normal_upper_tail(arb(fmpq(14, 5)))
loss_idle_branch = normal_positive_excess(arb(fmpq(21, 8)))
loss_relay_branch = normal_positive_excess(arb(fmpq(3, 4)))
gain = arb(fmpq(3, 4)) * q - (1 - q) * loss_idle_branch - q * loss_relay_branch
branch_entropy = -q * q.log() - (1 - q) * (1 - q).log()

assert q < arb(fmpq(3, 1000))
assert gain > arb(fmpq(23, 100000))
assert branch_entropy < arb(fmpq(1, 50))

# The smooth-saturation, variance, and idle-relay errors in the proof.
base_error = fmpq(1, 1000) + fmpq(131, 1000) + fmpq(1, 50)
rare_idle_error = fmpq(1126, 2**50)
assert base_error + rare_idle_error < fmpq(155, 1000)
assert fmpq(250, 1) + fmpq(3, 1000) * 2250 + fmpq(2250, 2**50) < 300
assert fmpq(3, 20) / 1000300 > fmpq(1, 10**7)

print(f"q in {q}")
print(f"gain coefficient in {gain}")
print(f"branch entropy in {branch_entropy}")
print("PASS: strict relative energy certificate at amplitude 1000")
