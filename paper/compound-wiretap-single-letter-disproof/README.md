# A Two-State Compound Wiretap Channel with a Zero Single-Letter Bound

**Plain-language summary:** The sender transmits two bits at a time. The legitimate receiver randomly sees one bit in each use, and the eavesdropper always sees the same coordinate. The standard one-use secrecy formula gives zero. Repeating the pair lets the legitimate receiver sometimes see both bits and recover their parity. The eavesdropper learns nothing about the parity. This repetition scheme approaches one quarter bit per channel use. Sending two separately coded shares in the two coordinates instead approaches one half bit per use with exactly zero leakage. A matching upper bound proves that one half is the capacity. Chia and El Gamal had earlier shown that this one-use formula can fall short of capacity when the legitimate receiver is uncertain; here the shortfall comes from uncertainty about the eavesdropper alone, with one fixed legitimate channel. The same conclusions hold whenever the legitimate receiver sees a randomly chosen one of two binary functions of the input and the eavesdropper always sees the same one, provided the two functions can take all four value pairs.

- [Manuscript PDF](main.pdf)
- [TeX source](main.tex) and [bibliography](references.bib)
- [Editorial review and theorem map](REVIEW.md)
