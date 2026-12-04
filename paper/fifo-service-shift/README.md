# Deterministic Service Delays in FIFO Timing Channels

**Plain-language summary:** Adding a fixed service delay to every packet changes the time it takes to send a message through a queue, but a matching shift of the arrival and departure schedules preserves the amount of information sent per packet. The same invariance holds for full feedback. This shows why a shifted exponential service time can lack the memoryless property and still offer no capacity gain from feedback.

The [manuscript](main.pdf) and its [review ledger](REVIEW.md) give the result, proof scope and verification details. Compile the paper from this directory with the following command.

```sh
tectonic -X compile main.tex
```
