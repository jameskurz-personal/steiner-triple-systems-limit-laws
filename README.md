# Parallel Classes, Joint Gaussian Fluctuations, and Second-Order Covariance Laws for Random Steiner Triple Systems

**James Kurz** · Independent Researcher · `james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

![Limit Laws for Random Steiner Triple Systems](assets/social-preview.png)

Grouping $n$ items into triples so that every pair meets in exactly one triple creates a Steiner triple system, a rigid combinatorial design where every local choice constrains the rest of the structure. Earlier results showed that almost every large system contains a spanning round of disjoint triples (Kwan, 2020) and even resolves into full rounds (Bao, Chen, and Fan, [arXiv:2612.30939](https://arxiv.org/abs/2612.30939)), and pinned down local pattern probabilities for random Latin squares while leaving Steiner triple systems open (Kwan and Pham, [arXiv:2610.10233](https://arxiv.org/abs/2610.10233); Kopfová, Kwan, Montgomery, and Petrova, [arXiv:2611.24564](https://arxiv.org/abs/2611.24564)). Here we move from existence to exact fluctuation laws: counting spanning rounds, pinning down their pairwise overlap distribution, and deriving joint bell-curve laws and exact covariances for small local configurations.

Building on our companion enumeration theorem for triangle decompositions of nearly complete graphs ([`triangle-decompositions-nearly-complete-graphs`](https://github.com/jameskurz-personal/triangle-decompositions-nearly-complete-graphs)), this 31-page manuscript proves four global and local limit laws for uniformly random labelled Steiner triple systems, together with an unconditional second-order log-asymptotic for pair-disjoint partitions into triples:

1. **Exact parallel-class count in $L^2$ (Theorem 1).** For $n \equiv 3 \pmod{6}$, the number $X(\mathcal{S})$ of parallel classes concentrates multiplicatively in $L^2$ around $M = \sqrt{3}\,e^{1/3}(n/(2e^2))^{n/3}$.
2. **Growing-$k$ parallel-class packings and overlap law (Theorem 2 & unconditional Proposition 2.3).** For each fixed $0 < \delta < 1/200$ and uniformly over $1 \le k \le n^\delta$, the number $D_k(\mathcal{S})$ of ordered pairwise block-disjoint $k$-tuples of parallel classes satisfies $D_k / (M^k e^{-k(k-1)/3}) \to 1$ in $L^2$ and $(X/M)^k \to 1$ in $L^2$, giving $D_k / X^k = (1 + o_{\mathbb{P}}(1)) e^{-k(k-1)/3}$. Moreover, the conditional distribution of the entire $\binom{k}{2}$-dimensional pairwise block-overlap vector of $k$ independent uniform parallel classes in $\mathcal{S}$ converges in probability in total variation to $\mathrm{Pois}(2/3)^{\otimes \binom{k}{2}}$. Unconditionally, $k$ independent uniform partitions of $[n]$ into triples ($3 \mid n$) are pairwise pair-disjoint with probability $\log p_k = -k(k-1) - k(k-1)(2k+3)/(3n) + O(k^4/n^2)$ uniformly for $1 \le k = o(n)$ (a relative asymptotic for $k = o(\sqrt{n})$, with shift $e^{-2a^3/3}$ at $k \sim a n^{1/3}$).
3. **Joint Gaussian CLT and all mixed moments (Theorem 3).** For any fixed finite list of pairwise non-isomorphic minimal configurations (such as Pasch configurations, mitres, and $6$-cycles), their counts fluctuate jointly like independent centered Gaussians at scale $n$, with convergence of every fixed mixed moment.
4. **Exact sub-leading means, variances, and pairwise covariances (Theorem 4 & Corollary 5).** We determine the order-$n$ mean shifts, variances, and pairwise covariances with power-saving remainder $O(n^{14/25})$. In particular, Pasch and mitre counts have negative linear covariance $-n/4 + O(n^{14/25})$ (giving $\operatorname{Corr}(P, M) = -3\sqrt{2}/n + O(n^{-36/25})$), while the $6$-cycle has zero linear covariance with both through exact multi-overlap cancellations.

Theorems 1 and 2 (and the distributional convergence in Theorem 3) rely solely on the imported $\mathrm{TD}(K_n \setminus F)$ enumeration formula (`triangle-decompositions-nearly-complete-graphs`, whose v2.0 statement is Lean-checked), whereas the mixed-moment part of Theorem 3, Theorem 4, and Corollary 5 additionally invoke the paper-only packing/palette propositions and Lemmas 4.10 and 6.6 from v2.1 of that companion paper (which has not yet undergone external human peer review). Proposition 2.3 on pair-disjoint partitions is unconditional.

## Main Results

| Result | Statement | Key Mechanism |
| :--- | :--- | :--- |
| **Theorem 1** (Parallel classes) | $X(\mathcal{S}) / M \to 1$ in $L^2$ for $n \equiv 3 \pmod{6}$, where $M = \sqrt{3}\,e^{1/3}(n/(2e^2))^{n/3}$ | Uniform second moment across all overlaps $0 \le j \le n/3$ with limit $e^{4/3}\cdot e^{-2}\cdot e^{2/3} = 1$ |
| **Theorem 2** (Growing-$k$ packings & overlaps) | For fixed $0 < \delta < 1/200$ and uniformly for $1 \le k \le n^\delta$: $D_k / (M^k e^{-k(k-1)/3}) \to 1$ and $(X/M)^k \to 1$ in $L^2$; full $\binom{k}{2}$-dimensional conditional overlap law $\to \mathrm{Pois}(2/3)^{\otimes \binom{k}{2}}$ in TV in probability | Exact multiplicity types $b_I$, regularization by double counting to degree spread $\le 2$ (Prop. 2.1(ii)), moment domination on $J_0 < J \le J_1$, deterministic Kahn entropy bound on $J > J_1$, one-line TV comparison |
| **Proposition 2.3** (Unconditional) | $\log p_k = -k(k-1) - \frac{k(k-1)(2k+3)}{3n} + O(k^4/n^2)$ uniformly for $1 \le k = o(n)$ ($3 \mid n$) | Second-order two-triple switching, unbiased sequential avoiding proposal, and Jensen's inequality |
| **Theorem 3** (Joint CLT & moments) | $\bigl((Y_i - m_i)/n\bigr)_{i=1}^d \to N(0, \operatorname{diag}(1/a_i))$ jointly in distribution and in every fixed mixed moment | Truncated sequential placement invoking $\mathrm{TD}$ once at termination + homogeneous signed alternating-path contraction + random reserve |
| **Theorem 4** (Second-order laws) | $\mathbb{E}[Y_H] = (n^2 + c_H n)/a_H + O(n^{1/100})$, $\operatorname{Var}(Y_H) = (n^2 + (c_H + \xi_H)n)/a_H + O(n^{14/25})$, $\operatorname{Cov}(Y_H, Y_J) = (\xi_{H,J}/a_J)n + O(n^{14/25})$ | Switch-invariant quadratic correction $\Psi^{++}$, explicit $O(1/k)$ palette variance rate, $1{,}200$-group coloring transfer, and fixed-scale Lagrange extrapolation |
| **Corollary 5** (Explicit benchmarks) | $\operatorname{Var}(P) = (n^2+3n)/24$, $\operatorname{Var}(M) = (n^2+2n)/12$, $\operatorname{Var}(C_6) = (n^2+2n)/12$, $\operatorname{Cov}(P,M) = -n/4$, $\operatorname{Cov}(P,C_6) = \operatorname{Cov}(M,C_6) = 0$ (all $\pm O(n^{14/25})$) | Closed symmetric formula verified across all $9$ pairs of $\{P, M, C_6\}$ and calibrated against $1.168$B Markov-chain visits |

## Quick Verification

Run the five deterministic Python suites, YAML metadata check, and temp-directory LaTeX compilation check (zero external dependencies beyond Python 3 and Tectonic/pdfLaTeX):

```bash
./verify_all.sh --python-only
```

To also run the 4-gate Lean 4.37.0 audit (`lake build --wfail`, `leanchecker -v`, and the 23-theorem axiom check in `lean/Audit.lean`, requiring `git` and [elan](https://github.com/leanprover/elan)):

```bash
./verify_all.sh
```

## Verification and Formalization Scope

- **Lean 4.37.0 algebraic and combinatorial core ([`lean/`](lean/)):** Three `module`-headed files (`582` lines total: `STSLimitLaws.lean`, `STSLimitLaws/ParallelClassesAndLedger.lean`, and `Audit.lean`) compile with zero warnings under `lake build --wfail`, pass `leanchecker -v` kernel replay, contain zero `sorry`, `admit`, or `native_decide`, and depend strictly on `[propext, Classical.choice, Quot.sound]` across all $23$ audited theorems. Lean machine-checks the four-term cross-term cancellation ledger (`+18 - 6 - 18 + 6 = 0`), the exact parallel-class overlap exponent identity (`4/3 - 4j/n - 3j^2/n^2`), the tail ratio inequality (`7s^2 - 9s + 2 >= 0`), the limiting product (`e^{4/3} e^{-2} e^{2/3} = 1`), exact small repartition counts $D_0, \dots, D_4$, concrete finite invariants of Pasch, mitre, and $6$-cycle, all nine mean/variance/covariance coefficients, the universal symmetry theorem for linear covariances, and the transfer/error-rate exponents.
- **Paper-proved asymptotics:** Theorems 1–4 and Corollary 5 are proved on paper in [`paper/paper.pdf`](paper/paper.pdf) (31 pages), conditional on our companion $\mathrm{TD}(K_n \setminus F)$ enumeration theorem ([`triangle-decompositions-nearly-complete-graphs`](https://github.com/jameskurz-personal/triangle-decompositions-nearly-complete-graphs)) and its supporting $\mathrm{STS}$ asymptotics ([`steiner-triple-systems-asymptotics`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics)). Proposition 2.3 on pair-disjoint partitions is proved unconditionally on paper.
- **Exact finite checks & large-scale MCMC ([`verify/`](verify/)):** Includes five deterministic Python verifiers (`parallel.py`, `verify_growing_k_parallel_classes.py`, `configs.py`, `variance.py`, `census_and_mcmc_check.py`) plus the C++17 switching samplers (`switch.cpp`, `validate.cpp`, `stats.py` for the $1.036$-billion-visit run at $n \in \{19, 31, 43, 61\}$, and `mc_c6.cpp`, `fit_c6.py` for the independent $131.8$-million-visit out-of-sample $6$-cycle run at $n \in \{21, 27, 33, 45, 63, 93\}$).

## Repository Layout

- [`paper/paper.pdf`](paper/paper.pdf) and [`paper/paper.tex`](paper/paper.tex): Complete 31-page manuscript.
- [`lean/`](lean/): Standalone Lean 4.37.0 companion library (`STSLimitLaws`), `Audit.lean`, [`lean/verify_all.sh`](lean/verify_all.sh), [`lean/formalization.yaml`](lean/formalization.yaml), and [`lean/README.md`](lean/README.md).
- [`verify/`](verify/): Five deterministic Python verification scripts (`parallel.py`, `verify_growing_k_parallel_classes.py`, `configs.py`, `variance.py`, `census_and_mcmc_check.py`) and C++17 switching-chain code (`switch.cpp`, `validate.cpp`, `stats.py`, `mc_c6.cpp`, `fit_c6.py`).
- [`verify_all.sh`](verify_all.sh), [`.github/workflows/verify.yml`](.github/workflows/verify.yml), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) (MIT), and [`paper/LICENSE.md`](paper/LICENSE.md) (CC BY 4.0).

## About and Links

James Kurz conceived the research program, set the mathematical targets and verification standards, and directed the multi-model proof, auditing, and formalization workflow. AI systems across Anthropic, OpenAI, Google, and xAI assisted with proof exploration, adversarial refereeing, exposition, verification code, and the Lean 4.37.0 algebraic companion module. Neither this manuscript nor its companion `TD(K_n \setminus F)` input (`triangle-decompositions-nearly-complete-graphs`) has yet undergone external human peer review; Theorems 1–4 and Corollary 5 are explicitly conditional on that companion theorem (Proposition 2.3 is unconditional). Corrections and comments are welcome at `james.kurz@gmail.com`.

- [Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)
- [Lean 4 companion guide](lean/README.md) · [Formalization metadata](lean/formalization.yaml)
- [Companion input: `triangle-decompositions-nearly-complete-graphs`](https://github.com/jameskurz-personal/triangle-decompositions-nearly-complete-graphs)
- [Companion input: `steiner-triple-systems-asymptotics`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics)
- Citation metadata: [`CITATION.cff`](CITATION.cff) (MIT License for code and Lean; CC BY 4.0 for manuscript, figures, and documentation).
