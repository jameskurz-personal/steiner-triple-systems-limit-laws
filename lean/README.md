# Lean 4.37.0 Companion Formalization (`STSLimitLaws`)

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)), Independent Researcher.

This standalone Lean 4.37.0 package machine-checks the exact algebraic, real-analytic, and finite-combinatorial core of *Parallel Classes, Joint Gaussian Fluctuations, Higher-Order Cumulants, and 3-Uniform Maximum-Entropy Scaling for Random Steiner Triple Systems* (Sections 2–6).

## Explicit Scope Boundary

- **Machine-checked in Lean 4.37.0 (`STSLimitLaws.ParallelClassesAndLedger`):**
  1. **Four-term cross-term cancellation ledger (§2, §3.1):** exact integer and scaled rational cancellation `+18 - 6 - 18 + 6 = 0`, step-normalizer identity, and compatible-union quadratic exponent difference.
  2. **Parallel-class overlap algebra and analytic limits (§2):** exact exponent identity `(4n - 9j - B)/n - 3B²/n² - 2/3 = 4/3 - 4j/n - 3j²/n²` (over `ℚ` and `ℝ`), exact ratio bound `7s² - 9s + 2 ≥ 0` for `s ≥ 1` and its binomial-ratio consequence, exact limiting exponential product `exp(4/3) * exp(-2) * exp(2/3) = 1`, and exact small pair-disjoint repartition counts `D₀ = 1, D₁ = 0, D₂ = 0, D₃ = 36, D₄ = 1296`.
  3. **Concrete finite-combinatorial and algebraic configuration invariants (§5, §6.4–§6.6):** kernel-checked linearity, minimality, degree-square sums, pair-graph triangle counts, and `(E_H, L_H, Z_H)` directly on the explicit block sets of the Pasch (`b=4, v=6`), mitre (`b=5, v=7`), and 6-cycle (`b=6, v=8`) configurations; exact rational evaluation of `(c_H, q_H, l_H, z_H, μ_H, ξ_H)`, two-term means and variances `(n² + 3n)/24`, `(n² + 2n)/12`, `(n² + 2n)/12`, and all six ordered off-diagonal linear covariances (`-1/4`, `0`, `0`); plus the **universal exact symmetry theorem** `PatternParams.covCoeff_symm` for arbitrary minimal patterns `H, J` satisfying `a_H A_{H,J} = a_J A_{J,H}`.
  4. **Transfer and error-scale exponent checks (§6.5):** exact Hölder exponent inequality `12g / (7(g - 1)) < 2` at `g = 1200`, explicit `O(n^{14/25})` variance/covariance error dominance (`1/50 < 3/50 < 14/25 < 1`), and all six palette-rate error exponents.
- **Proved on paper (not formalized in Lean):**
  The asymptotic probabilistic limit theorems themselves (Theorem 1 on parallel-class $L^2$ convergence, Theorem 2 on growing-$k$ parallel-class packings and growing-dimensional total-variation overlap convergence, Theorem 3 on the joint multivariate CLT and convergence of all mixed moments, and Theorem 4 on the explicit $O(n^{14/25})$ variance and covariance asymptotics), together with the unconditional partition-avoidance Proposition 2.3, the homogeneous signed contraction lemma, palette variance rate lemma, and polynomial reserve extrapolation. Theorems 1–4 are explicitly **conditional on our companion triangle-decomposition enumeration theorem** (`triangle-decompositions-nearly-complete-graphs`, whose v2.0 enumeration formula is Lean-formalized while v2.1 Lemmas 4.10 and 6.6 are paper-only; not yet externally human-refereed).

## Module Map

- `STSLimitLaws.lean`: root `module`-headed library importing `STSLimitLaws.ParallelClassesAndLedger`.
- `STSLimitLaws/ParallelClassesAndLedger.lean`: `module`-headed proof library (23 exported theorems, zero `sorry`, zero `admit`, zero `native_decide`).
- `Audit.lean`: `module`-headed `#check` and `#print axioms` audit covering all 23 exported theorems (strictly `[propext, Classical.choice, Quot.sound]`).

## Verification

From `lean/`:

```bash
./verify_all.sh
```

This runs source hygiene checks (`module` headers, zero `sorry`/`admit`/`axiom`/`native_decide`), `lake build --wfail`, `lake env leanchecker -v` kernel replay across all built modules, and the 23-theorem axiom audit in `Audit.lean`.
