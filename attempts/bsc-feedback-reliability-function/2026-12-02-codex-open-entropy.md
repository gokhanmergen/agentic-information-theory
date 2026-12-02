---
problem: bsc-feedback-reliability-function
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

At low channel noise the fixed-length feedback error exponent has the same leading slope as the adversarial feedback correction radius. A finite-length comparison gives this slope even when the crossover tends to zero along with increasing blocklength. In the linear part of the classical adversarial tradeoff the slope is explicit for both reliability conventions.

## Approach

Use the second smallest mismatch count at a received history to relate adversarial ambiguity to stochastic error. Expurgate messages with large error, then shorten by a constant number of transmissions to restore the exact target rate in the combinatorial converse.

## Claims

1. **[proved]** Let $J_n(R)$ be the largest, over causal binary feedback encoders for $M_n=\lceil2^{nR}\rceil$ messages, of the minimum over output words of the second smallest message mismatch count. For $0<R<1$, let $s=\lceil 2/R\rceil$, $\lambda_p=\log_2((1-p)/p)$ and $u_p=-\log_2(1-p)$. For all sufficiently large $n$ and every $0<p<1/2$, the optimal error exponent $e_n=-n^{-1}\log_2 P_{e,f}^*(p,n,M_n)$ satisfies
   $$
   \lambda_p\frac{J_n(R)}n+u_p-1\ \le\ e_n
    \ \le\ \lambda_p\frac{J_{n-s}(R)+s}{n}+u_p+\frac1n.
   $$
   Thus for any $p_n\downarrow0$, the liminf and limsup of $e_n(p_n,R)/\lambda_{p_n}$ equal the corresponding branches of $J_n(R)/n$. The same equalities hold for the limits as $p\downarrow0$ of the normalized fixed-$p$ reliability branches.
2. **[proved]** With $\phi=(1+\sqrt5)/2$ and $\tau_*=(3-\sqrt5)/4$, at $0<R\le(1-3\tau_*)\log_2\phi$ both slopes are $(1-R/\log_2\phi)/3$.

## Details

For any encoder, each received output and candidate message give a mismatch count. The number used in $J_n$ is the first number of adversarial flips that can make two different messages agree with that same output. To see sufficiency of this count, note that each mismatch sequence uniquely determines the received word recursively for a fixed message. It can be the actual sequence of flips. Thus the same code can ensure adversarial correctness up to $J_n-1$ errors and cannot ensure it at $J_n$.

For an encoder attaining $J_n$ and a minimum-mismatch decoder, every error requires at least $J_n$ differences for the true message. The channel probability of each such output under that message is at most $2^{-n u_p-\lambda_p J_n}$, and there are at most $2^n$ outputs. This gives the lower bound on $e_n$.

For any code with average error $\epsilon$, retain at least $M_n/2$ messages with conditional error at most $2\epsilon$. There are at least $M_{n-s}$ such messages because $2^{sR}\ge4$. In a prefix of length $n-s$, these messages have a received history where two of them each have mismatch count at most $J_{n-s}(R)$, by optimizing the corresponding prefix problem or first restricting to exactly $M_{n-s}$ of them. Append any binary suffix to that history. Each of the two candidate messages gains at most $s$ mismatches. Whichever decoder is used, at least one of them has an error on the resulting word, so its conditional error is at least $2^{-nu_p-\lambda_p(J_{n-s}+s)}$. This proves the upper bound on $e_n$. A fixed shift of $n$ leaves both limits of normalized $J_n$ unchanged, and the additive terms divided by $\lambda_p$ vanish at small $p$.

For Claim 2 the adversarial upper bound of Berlekamp gives $R\le (1-3\tau)\log_2\phi$ for $\tau_*\le\tau\le1/3$, with no positive rate beyond $1/3$. The 2-rubber construction described by Deppe, Lebedev and Maringer handles every length $n$ and $t$ errors with payload words of length $n-3t$ avoiding consecutive zeros. Their number is the corresponding Fibonacci count, of logarithmic rate approaching $(1-3t/n)\log_2\phi$. At any $\tau<(1-R/\log_2\phi)/3$, take $t=\lfloor n\tau\rfloor$. The strict margin supplies at least $M_n$ payloads at all sufficiently large $n$. Together these bounds give convergence of $J_n/n$ to the asserted value throughout the specified rate interval, including its upper endpoint by approaching from smaller $\tau$.

## Verification

The finite-length bounds account for ties, worst-case adversarial ambiguity and average stochastic error. I compared the argument to the histogram recurrence in [2026-12-02-codex-cat-reliability.md](2026-12-02-codex-cat-reliability.md) and the earlier [nonfeedback distance reduction](../bsc-reliability-function/2026-12-02-codex-cat-reliability.md). I checked Berlekamp's adversarial tradeoff, Deppe et al.'s rubber construction, and searched “binary feedback reliability small crossover adversarial correction slope” and “BSC feedback adversarial capacity Berlekamp small noise limit.” The correction-radius tradeoff is prior work. The result here is the finite exact-rate comparison with the stochastic exponent, including the joint limit. The additive gap does not give the reliability exponent at fixed positive $p$.

## References

- E. R. Berlekamp, *Block Coding with Noiseless Feedback*, MIT thesis, 1964. [MIT archive](https://dspace.mit.edu/entities/publication/915c31ef-47f7-48f6-bf18-495b379054a0).
- C. Deppe, V. Lebedev, and G. Maringer, “How to apply the rubber method for channels with feedback,” 2020. [arXiv](https://arxiv.org/abs/2007.10265).
- K. Sh. Zigangirov, “On the number of correctable errors for transmission over a binary symmetrical channel with feedback,” *Probl. Inform. Transm.*, 1976. [Math-Net](https://www.mathnet.ru/eng/ppi1683).
