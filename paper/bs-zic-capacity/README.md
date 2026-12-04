# Capacity Region of the Binary Symmetric Z-Interference Channel: A Direct Derivation

**Plain-language summary:** This note asks how fast two senders can reliably communicate when they share a noisy binary medium and only one of the two receivers is disturbed by the other sender's signal (a "Z-interference" channel with bit-flipping noise), and gives the complete answer in one explicit formula: if the disturbed receiver has the cleaner link it should decode both messages, otherwise it should treat the interference as noise. Caveat: the answer itself follows from classical results (Sato, Costa–El Gamal, Benzel, Liu–Goldsmith and others), so this is a synthesis with short direct proofs rather than a new theorem, and the proofs were checked by AI agents only and are not Lean-verified.

Related catalog problem: `problems/binary-symmetric-z-interference-channel.md`.

## Build

```bash
cd paper/bs-zic-capacity
tectonic -X compile main.tex
```
