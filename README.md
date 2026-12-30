# Parallel Classes, Joint Gaussian Fluctuations, Higher-Order Cumulants, and 3-Uniform Maximum-Entropy Scaling for Random Steiner Triple Systems

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

![Limit Laws and Higher-Order Structure for Random Steiner Triple Systems](assets/social-preview.png)

Arrange $n$ points into triples so that every pair appears in exactly one triple, and every local placement constrains the entire design. Recent work proved that a typical large Steiner triple system can be partitioned into full rounds of disjoint triples (Bao, Chen, and Fan, [arXiv:2612.30939](https://arxiv.org/abs/2612.30939)), determined the probability of avoiding all four-triple Pasch configurations (Kwan and Pham, [arXiv:2610.10233](https://arxiv.org/abs/2610.10233)), and established local pattern laws for random Latin squares while leaving Steiner triple systems open (Kopfová, Kwan, Montgomery, and Petrova, [arXiv:2611.24564](https://arxiv.org/abs/2611.24564)). Here we establish quantitative fluctuation laws and exact higher-order invariants for uniform random Steiner triple systems: pushing parallel-class packing and overlap laws to the exact $k = o(n^{1/3})$ threshold where cubic interactions turn on, proving joint Gaussian laws and exact covariances for minimal configurations, computing exact third and fourth formal Pasch cumulants over $\mathbb{Q}$, and determining how 3-uniform maximum-entropy edge scaling sees (and misses) Pasch bias in Steiner quadruple system vertex links.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Exact rational & CRT scripts](scripts/) · [Lean 4 companion](lean/README.md)

## Main results

- **Exact parallel-class count and sharp $k = o(n^{1/3})$ packing laws (Theorems 1 and 2).** For $n \equiv 3 \pmod{6}$, the number $X(\mathcal{S})$ of parallel classes concentrates multiplicatively in $L^2$ around $M = \sqrt{3}\,e^{1/3}(n/(2e^2))^{n/3}$. Extending to growing $k$-tuples of parallel classes via bounded-partner-repetition regularization and load-weighted planting, both the block-disjoint count $D_k(\mathcal{S}) / (M^k e^{-k(k-1)/3})$ and $(X(\mathcal{S})/M)^k$ converge to $1$ in $L^2$ uniformly all the way to $k = o(n^{1/3})$, and the entire $\binom{k}{2}$-dimensional conditional pairwise block-overlap law converges in probability in total variation to $\mathrm{Pois}(2/3)^{\otimes \binom{k}{2}}$. Extending further to $1 \le k \le n^{1/2-\varepsilon}$ yields the exact cubic first moment $\log(\mathbb{E}[D_k]/(M^k e^{-k(k-1)/3})) = -2k^3/(9n) + o(1)$, proving that $k = o(n^{1/3})$ is sharp for the unmodified normalization. Unconditionally, Proposition 2.3 establishes $\log p_k = -k(k-1) - k(k-1)(2k+3)/(3n) + O(k^4/n^2)$ for $k$ independent uniform triple partitions up to $k = o(n)$.
- **Joint Gaussian CLT and exact linear covariances (Theorems 3 and 4, Corollary 5).** For any fixed finite list of pairwise non-isomorphic minimal linear triple systems, their counts fluctuate jointly like independent centered Gaussians at scale $n$ in distribution and in every fixed mixed moment. Refining the packing local law by a switch-invariant quadratic correction, proving an $O(1/k)$ palette variance rate, and extrapolating a $1{,}200$-group reserve resolves means to $O(n^{1/100})$ and variances and covariances to $O(n^{14/25})$, giving $\operatorname{Var}(P) = (n^2+3n)/24$, $\operatorname{Var}(M) = (n^2+2n)/12$, $\operatorname{Var}(C_6) = (n^2+2n)/12$, $\operatorname{Cov}(P,M) = -n/4$, and zero linear covariance between $C_6$ and both $P$ and $M$.
- **Exact formal third and fourth Pasch cumulants over $\mathbb{Q}$ (Theorem 6).** Within the formal $1/n$-regular connected-subgraph host expansion, exact elimination over $\mathbb{Q}$ uniquely determines all $30$ local $O(n^{-3})$ subgraph weights and all multi-component weights through $-\frac{62}{9} m^4 / n^6$. Pure rational arithmetic proves $g_3 = 1/4$ ($\kappa_{(3)}(P) = \frac{1}{4}n + O(1)$, driven wholly by the double-Pasch atom $\mathrm{Fano}\setminus\{\text{line}\}$), and a deterministic three-prime Chinese Remainder Theorem certificate across all $539{,}831{,}586$ four-Pasch placements ($2{,}723{,}250$ full Ursell evaluations, modulus $M > 1.2259 \times 10^{55}$, cleared numerator bound $\le 1.6825 \times 10^{43} < M/2$) proves $f_4 = 0 \in \mathbb{Q}$ ($\kappa_{(4)}(P) = O(n)$).
- **3-uniform maximum-entropy constancy and anti-Pasch minimization of $\operatorname{Tr}(A^4)$ (Theorem 7).** On the Steiner quadruple system vertex-link host $K_m^{(3)} \setminus \mathcal{S}$ ($\mathcal{S} \in \mathrm{STS}(m)$, $m \ge 7$), every triple has exact $K_4^{(3)}$-degree $m - 6$, so the first-order 3-uniform dual maximum-entropy value $\mathcal{H}_{\mathrm{ME}}^{(3)} = \frac{E}{4}(\log(m-6)-3)$ is identically constant across all $\mathrm{STS}(m)$ (with singular Hessians and $21$ or $20$ exact flat directions at $m = 7, 9$). For the Hessian adjacency operator $A(\mathcal{S})$ at the uniform saddle, $\Delta\operatorname{Tr}(A^2) = \Delta\operatorname{Tr}(A^3) = 0$ and $\Delta\operatorname{Tr}(A^4) = 24\,\Delta P(\mathcal{S})$ unconditionally; hence anti-Pasch systems uniquely minimize $\operatorname{Tr}(A(\mathcal{S})^4)$ for every admissible $m \ge 9$, $m \ne 13$. On the non-regular one-block host $K_n^{(3)} \setminus K_4^{(3)}$ ($n > 8$), exact closed-form edge-scaling multipliers yield the Laurent shift $3/n + 23/n^2 + 175/n^3 + O(n^{-4})$.

## Reproducing the checks

Run the deterministic Python suites, exact rational and CRT verifiers (compiling `scripts/compute_exact_f4.cpp` with `g++`), YAML metadata check, and temp-directory LaTeX build:

```sh
./verify_all.sh --python-only
```

For a rapid pass that skips the 4-minute full pure-`Fraction` $g_3$ and 3-prime CRT $f_4$ runs while checking all remaining exact algebraic, spectral, census, and LaTeX checks:

```sh
./verify_all.sh --python-only --quick
```

To run the full verification including the Lean 4.37.0 companion build (`lake build --wfail`, `leanchecker -v`, and the 23-theorem axiom check in `lean/Audit.lean`, requiring [elan](https://github.com/leanprover/elan)):

```sh
./verify_all.sh
```

## Layout

- [`paper/`](paper/): Self-contained manuscript (`paper.tex` and `paper.pdf`) and CC BY 4.0 license (`paper/LICENSE.md`).
- [`scripts/`](scripts/): Exact rational host-expansion solvers (`solve_phi3_exact.py`, `solve_global_with_phi3.py`, `fix_m4.py`), pure-`Fraction` $g_3 = 1/4$ verifier (`compute_exact_g3.py`), C++ three-prime CRT $f_4 = 0$ engine (`compute_exact_f4.cpp`, `phi3_tables.h`), master verifier (`verify_w4_sts2.py`), and cubic parallel-class / pinning / 3-GDD verifier (`verify_w5_sts1.py`).
- [`lean/`](lean/): Standalone Lean 4.37.0 algebraic and combinatorial core (`STSLimitLaws`, 23 checked theorems, zero `sorry`, standard axioms only), `Audit.lean`, `lean/verify_all.sh`, and `lean/formalization.yaml`.
- [`verify/`](verify/): Five zero-dependency Python verification suites (`parallel.py`, `verify_growing_k_parallel_classes.py`, `configs.py`, `variance.py`, `census_and_mcmc_check.py`) and the C++17 switching samplers (`switch.cpp`, `validate.cpp`, `stats.py`, `mc_c6.cpp`, `fit_c6.py`) behind $1.168$ billion retained Markov-chain visits.

## Program Context

From asymptotic triangle-decomposition counts to random-design structure: inside **Program II (Steiner Triple Systems & Design Enumeration)** ([`program-steiner-designs`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-steiner-designs)), this paper derives parallel-class packing laws, joint Gaussian configuration fluctuations, exact formal Pasch cumulants, and 3-uniform maximum-entropy geometry for random $\mathrm{STS}(n)$.

- **Inputs:** Uses the complete-graph baseline in [`steiner-triple-systems-asymptotics`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics) and the $\mathrm{TD}(K_n \setminus F)$ counts and palette estimates from [`triangle-decompositions-nearly-complete-graphs`](https://github.com/jameskurz-personal/triangle-decompositions-nearly-complete-graphs).
- **Sibling papers:** [`subsystems-random-steiner-triple-systems`](https://github.com/jameskurz-personal/subsystems-random-steiner-triple-systems) covers Fano and planar subsystems, while [`maximum-entropy-design-enumeration`](https://github.com/jameskurz-personal/maximum-entropy-design-enumeration) treats dense irregular hosts and zero-quota faces.
- **Full catalog:** See [`jameskurz-personal`](https://github.com/jameskurz-personal/jameskurz-personal) for all seven research programs.

## About

**Scope and dependencies.** Proposition 2.3 (two-triple switching for pair-disjoint partitions), Theorem 6 (unique rational host expansion and exact $g_3 = 1/4$, $f_4 = 0$ within the stated formal polynomial-subgraph ansatz), and Theorem 7 (3-uniform maximum-entropy constancy, $\Delta\operatorname{Tr}(A^4) = 24\,\Delta P$, and one-block Laurent series) are unconditional. Theorems 1–4 and Corollary 5 are conditional on our companion $\mathrm{TD}(K_n \setminus F)$ enumeration and packing/palette theorems ([`triangle-decompositions-nearly-complete-graphs`](https://github.com/jameskurz-personal/triangle-decompositions-nearly-complete-graphs)). Lean 4.37.0 checks the finite algebraic and combinatorial core of Sections 2–6; the asymptotic probabilistic theorems are proved on paper.

**Authorship and AI disclosure.** I conceived the research program, set the mathematical goals and verification standards, and directed the proof, auditing, and formalization workflow. AI systems across Anthropic, OpenAI, Google, and xAI assisted with proof exploration, adversarial refereeing, exposition, verification code, and the Lean 4.37.0 companion module. Neither this manuscript nor its companion `TD(K_n \setminus F)` input has yet undergone external human peer review. I take responsibility for the claims and welcome corrections at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Code, verification scripts, and Lean files are released under the [MIT License](LICENSE). The manuscript, figures, and documentation are released under [CC BY 4.0](paper/LICENSE.md). Citation metadata is in [CITATION.cff](CITATION.cff). Archival lineage: [Zenodo Concept DOI 10.5281/zenodo.25776706](https://doi.org/10.5281/zenodo.25776706) and [Hexagon 2612.11928](https://hexagonmath.org/2612.11928) (`v2`).
