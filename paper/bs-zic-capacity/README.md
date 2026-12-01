# Capacity Region of the Binary Symmetric Z-Interference Channel: A Direct Derivation

**Plain-language summary:** This note asks how fast two senders can reliably communicate when they share a noisy binary medium and only one of the two receivers is disturbed by the other sender's signal (a "Z-interference" channel with bit-flipping noise). It gives the complete answer in one explicit formula: if the disturbed receiver has the cleaner link, it should decode both messages; otherwise it should simply treat the interference as noise, and the answer matches a classical broadcast-channel result. The result is classical in substance and the note is expository; it is unrefereed, its proofs were AI-drafted and checked by AI reviewers (see EDITORIAL.md), and no part of it is Lean-checked.

Related catalog problem: `problems/binary-symmetric-z-interference-channel.md`.

## Build

```bash
cd paper/bs-zic-capacity
tectonic -X compile main.tex
```
