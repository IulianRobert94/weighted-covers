# Scope, sources and priority

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

## Statement comparison

The reference is [Bui, Naprienko, Pratt and Zaharescu, version 3, p. 13](https://arxiv.org/pdf/2605.21221v3#page=13), dated 30 September 2026. For every selected prime $p\le k$, the representative satisfies $k\bmod p<a_p<p$. The selected set must be nonempty. The weight at $j$ removes the entire selected part of $j$, including repeated prime factors, then multiplies by each selected prime hitting $j$ once. All positions $1\le j\le k$ must reach $B$. The same conditions appear in [the printed definitions](verification/lean.txt). The proof gives a minimum for every sufficiently large integer $B$. Real weights may be rounded up.

The authors' Proposition 5.5 and Remark 5.4 give $m(B)\le B^{O(B)}$ and suggest a polynomial improvement. Our main claim is an absolute power upper bound. The sharper numerical exponent is separate from the elementary Lean proof. The exact growth rate remains undetermined.

## Prior and related work checked on 26 December 2026

* [Schinzel, 1958](https://doi.org/10.4064/cm-5-2-198-204) gives the weight-two example and minimum recorded by Bui and coauthors.
* [Bui, Naprienko, Pratt and Zaharescu](https://arxiv.org/abs/2605.21221v3) answer [Erdős problem 387](https://www.erdosproblems.com/387). We use their definition and cite the analytic input to the divisor conclusions separately. The [plasma-ai entry on Theorem 5.1](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/library/factorials_binomials/bui_2026_binomial_coefficients_divisors_avoiding_interval/theorem_5_1.md) states the logarithmic range.
* [Cameron-Lyons, Open Math Agents 43989](https://github.com/lefttosolve2/open-math-agents/pull/43989), 28 November 2026, proves the eventual Schinzel variant outside prime powers. Our dyadic endpoint construction has a related final step. The growth of the target weight requires further estimates.
* [Ford, Theorem 3.8](https://ford126.web.illinois.edu/Anatomy_lectnotes.pdf#page=46), [Guth and Maynard, Corollaries 1.3 and 1.4](https://arxiv.org/pdf/2405.20552#page=3), [Matomäki and Radziwiłł, Theorem 1](https://arxiv.org/pdf/1501.04585v4#page=1) and the [joint Dickman argument, section 11 after (11.1)](https://github.com/openai/math/blob/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf#page=78) are external sources. The last of these supplies the stronger assertion about binned counts of large prime factors at neighbouring integers for Appendices B–D. Independence of just the two largest factors would be insufficient.

Searches covered the title, arXiv identifier 2605.21221, the four authors' names, “cover of weight”, “Schinzel”, “99215”, “polynomial”, “5.4”, “divisor avoiding an interval”, “almost all columns” and variants of “Erdős 387” in web, arXiv, public GitHub code, Open Math Agents and indexed preprints. I found no earlier proof of polynomial growth for these restricted covers in the material checked. Searches can miss recent work, unindexed branches, private manuscripts, and equivalent formulations. This is a research preprint with a formal core. Independent review of the analytic claims is welcome.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/weighted-covers/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/weighted-covers/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
