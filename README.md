# Polynomial weights for restricted residue covers

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

[Paper](paper/weighted-covers.pdf) · [LaTeX](paper/weighted-covers.tex) · [Lean declarations](Weighted.lean) · [Local verification](verification/lean.txt)

How large must a column of Pascal's triangle be before a prescribed family of residue classes can provide weight $B$ at every position? In [Definition 5.3 and Remark 5.4](https://arxiv.org/pdf/2605.21221v3#page=13), Bui, Naprienko, Pratt and Zaharescu gave a bound of $B^{O(B)}$ for the least such length $m(B)$ and suggested a polynomial bound.

**The polynomial bound holds.** For all sufficiently large $B$,
$$B^2\le m(B)\le 2\lceil B^{24/5}\rceil.$$
There are two proofs of polynomial growth, one with the exponent above on paper and one with a larger absolute exponent entirely in Lean. The optimal exponent remains open. The original [Erdős–Graham question 387](https://www.erdosproblems.com/387) was answered by Bui and coauthors.

## What is proved

| Result | Scope of verification |
|---|---|
| For some absolute integer $C$, the least length admits a cover and $B^2\le m(B)\le B^C$ eventually. | Complete Lean proof [ending in Weighted.Least](Weighted/Least.lean). Appendix A gives the argument with $C=40+54F(54F+100)$ and $F=16^{24}$. |
| A positive proportion of $K<k\le2K$ admit weight $\lfloor K^{5/24}\rfloor$. | Paper, sections 1–4, using prime distribution and Buchstab's asymptotic. |
| Infinitely many $\binom nk$ have no divisor in $(2n k^{-5/24},n]$ with $k$ of order $\sqrt{\log\log n}$. | Section 6 checks the substitution into the analytic argument of [Bui and coauthors](https://arxiv.org/abs/2605.21221v3). |
| For almost every $k$, **every** $n>k$ gives a divisor in $(n k^{-1/e-o(1)},n]$. | Section 7 uses [Matomäki and Radziwiłł](https://arxiv.org/abs/1501.04585v4) and [Guth and Maynard](https://arxiv.org/abs/2405.20552). [Lean](Weighted/Capacity.lean) verifies the divisor identity, the necessary inequalities and the multiplicity constraint across the two ends. |
| For small fixed $b>0$, the fraction without weight $\lfloor K^b\rfloor$ is $b+o(b)$ in the iterated limit. | Section 5. Appendices B–D obtain the next terms $\tfrac12 b^2\log(1/b)+C_0 b^2$ for both the cover question and a uniform divisor question. Those refinements use an intermediate joint distribution assertion in the [OpenAI joint Dickman preprint](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026). |

## Reproducing the formal proof

The toolchain file specifies Lean 4.36.0 and the manifest fixes Mathlib. With Lean and Lake installed, run

```sh
lake exe cache get
lake --wfail build
lake env lean Weighted.lean
```

[Weighted.Basic](Weighted/Basic.lean) implements the original definition. [Weighted.lean](Weighted.lean) prints the definition of the weight, the range of positions, the minimum, both exponents and the theorem types. In the recorded build all 14 axiom checks show only `propext`, `Classical.choice` and `Quot.sound`. No table of candidates is required.

[GitHub Actions](https://github.com/IulianRobert94/weighted-covers/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/weighted-covers) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
