# Deterministic Service Delays in FIFO Timing Channels

**Plain-language summary:** Adding a fixed service delay to every packet changes the time it takes to send a message through a queue, but a matching shift of the arrival and departure schedules preserves the amount of information sent per packet, with or without full feedback. Applied to the classical exponential server, this gives a shifted exponential service time that is not memoryless and still gains nothing from feedback. That contradicts the hypothesis, as stated in the literature, that only memoryless servers have no feedback gain. Whether feedback helps for every non-exponential service time with a continuous, everywhere positive density remains open.

The [manuscript](main.pdf) and its [review ledger](REVIEW.md) give the result, proof scope and verification details. Compile the paper from this directory with the following command.

```sh
tectonic -X compile main.tex
```
