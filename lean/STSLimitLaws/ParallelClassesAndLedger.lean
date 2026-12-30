module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

/-!
# Parallel-Class Overlap Algebra, Cross-Term Cancellation Ledger, and Configuration Invariants

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This companion Lean 4.37.0 module machine-checks the exact algebraic and finite-combinatorial
core of *Parallel Classes, Joint Gaussian Fluctuations, and Second-Order Covariance Laws for
Random Steiner Triple Systems*:

1. **Four-term cross-term cancellation ledger** (§2, §3.1):
   `+18 - 6 - 18 + 6 = 0` in units of `b₁ b₂ / n²`, together with the exact union exponent
   difference identity.
2. **Parallel-class overlap algebra and analytic bounds** (§2):
   - Exact exponent identity `(4n - 9j - B)/n - 3B²/n² - 2/3 = 4/3 - 4j/n - 3j²/n²`
     for `n = 3r` and `B = 2r - j`;
   - Exact tail ratio inequality `7s² - 9s + 2 ≥ 0` for `s ≥ 1` and the resulting binomial-ratio
     bound `n s / ((j + 1) * C(3s - 1, 2)) ≤ 3r / ((j + 1) s)`;
   - Exact limiting exponential product `exp(4/3) * exp(-2) * exp(2/3) = 1`;
   - Exact inclusion-exclusion counts `D₀ = 1`, `D₁ = 0`, `D₂ = 0`, `D₃ = 36`.
3. **Minimal sparse configuration invariants** (§5, §6.4–§6.6):
   - Concrete finite-set verification of block counts, vertex counts, linearity, degree-square sums,
     triangle counts `t₃(∂H)`, and `(E_H, L_H, Z_H, c_H)` directly on the explicit block sets of
     the Pasch configuration (`v = 6, b = 4`), mitre (`v = 7, b = 5`), and 6-cycle (`v = 8, b = 6`);
   - Exact algebraic evaluation of `c_H, q_H, l_H, z_H, μ_H, ξ_H`, means, linear variances, and
     all nine pairwise linear covariances across `{Pasch, Mitre, 6-cycle}`, including
     `Var P = (n² + 3n)/24`, `Var M = (n² + 2n)/12`, `Var C₆ = (n² + 2n)/12`,
     `Cov(P, M) = -n/4`, and `Cov(P, C₆) = Cov(M, C₆) = 0`;
   - Universal exact symmetry of the linear covariance formula for arbitrary minimal types `H, J`
     whenever `a_H A_{H,J} = a_J A_{J,H}`;
   - Exact parameter-exponent checks for the 1,200-group Hölder transfer (`12g/(7(g-1)) < 2`),
     the explicit `O(n^{14/25})` variance/covariance error scale, and the six palette-rate
     error exponents.

Scope note: Lean machine-checks these exact algebraic, real-analytic, and finite-combinatorial
identities. The asymptotic random-STS limit theorems (parallel-class $L^2$ convergence, joint
multivariate CLT, moment convergence, and $O(n^{14/25})$ variance/covariance laws) are proved on
paper conditional on the companion `TD(K_n \setminus F)` enumeration theorem.
-/

@[expose] public section

namespace STSLimitLaws

open Finset

/-! ## 1. Four-Term Cross-Term Cancellation Ledger -/

/-- Exact integer four-term cross-term cancellation ledger (`+18 - 6 - 18 + 6 = 0`):
    degree dot product (`+18`), quadratic penalty (`-6`), pair exclusion (`-18`),
    and single common-block weight (`+6`). -/
theorem cross_term_ledger_int : (18 : ℤ) - 6 - 18 + 6 = 0 := by
  norm_num

/-- Scaled rational four-term cross-term cancellation ledger in units of `b₁ b₂ / n²`. -/
theorem cross_term_ledger_scaled (b₁ b₂ n : ℚ) :
    18 * (b₁ * b₂ / n ^ 2) - 6 * (b₁ * b₂ / n ^ 2)
      - 18 * (b₁ * b₂ / n ^ 2) + 6 * (b₁ * b₂ / n ^ 2) = 0 := by
  ring

/-- Exact step-normalizer identity in §3.1: the no-hit contribution `1 + (-18 + 18 - 6) bB / n²`
    plus the compatible single-match contribution `+6 bB / n²` equals `1`. -/
theorem placement_normalizer_cancellation (b B n : ℚ) :
    (1 + (-18 + 18 - 6) * b * B / n ^ 2) + 6 * b * B / n ^ 2 = 1 := by
  ring

/-- Exact exponent difference for two compatible block-disjoint systems in (1):
    `((r₁ + r₂)² - r₁² - r₂²) = 2 r₁ r₂` and `-3(b₁ + b₂)² + 3b₁² + 3b₂² = -6b₁b₂`. -/
theorem compatible_union_quadratic_diff (b₁ b₂ n : ℚ) :
    (-3 * (b₁ + b₂) ^ 2 / n ^ 2) - (-3 * b₁ ^ 2 / n ^ 2) - (-3 * b₂ ^ 2 / n ^ 2)
      = -6 * b₁ * b₂ / n ^ 2 := by
  ring

/-! ## 2. Parallel-Class Overlap Algebra, Tail Bound, and Limiting Product -/

/-- Exact parallel-class overlap exponent identity over `ℚ`:
    for `n = 3r` (`n ≠ 0`) and `B = 2r - j`, with `∑ r_x² = 4n - 9j` and `t₃ = B`,
    `(4n - 9j - B)/n - 3B²/n² - 2/3 = 4/3 - 4j/n - 3j²/n²`. -/
theorem parallel_overlap_exponent_rat (r j : ℚ) (hr : r ≠ 0) :
    let n : ℚ := 3 * r
    let B : ℚ := 2 * r - j
    (4 * n - 9 * j - B) / n - 3 * B ^ 2 / n ^ 2 - 2 / 3
      = 4 / 3 - 4 * j / n - 3 * j ^ 2 / n ^ 2 := by
  dsimp only
  have hn : 3 * r ≠ 0 := mul_ne_zero (by norm_num) hr
  field_simp [hn]
  ring

/-- Exact parallel-class overlap exponent identity over `ℝ`. -/
theorem parallel_overlap_exponent_real (r j : ℝ) (hr : r ≠ 0) :
    let n : ℝ := 3 * r
    let B : ℝ := 2 * r - j
    (4 * n - 9 * j - B) / n - 3 * B ^ 2 / n ^ 2 - 2 / 3
      = 4 / 3 - 4 * j / n - 3 * j ^ 2 / n ^ 2 := by
  dsimp only
  have hn : 3 * r ≠ 0 := mul_ne_zero (by norm_num) hr
  field_simp [hn]
  ring

/-- Exact quadratic positivity `7 s² - 9 s + 2 ≥ 0` for all real `s ≥ 1`, with equality at `s = 1`. -/
theorem parallel_tail_quad_nonneg (s : ℝ) (hs : 1 ≤ s) :
    0 ≤ 7 * s ^ 2 - 9 * s + 2 := by
  have hfac : 7 * s ^ 2 - 9 * s + 2 = (s - 1) * (7 * s - 2) := by ring
  rw [hfac]
  have h1 : 0 ≤ s - 1 := by linarith
  have h2 : 0 ≤ 7 * s - 2 := by linarith
  exact mul_nonneg h1 h2

/-- Exact integer version `7 s² - 9 s + 2 ≥ 0` for all integers `s ≥ 1`. -/
theorem parallel_tail_quad_nonneg_int (s : ℤ) (hs : 1 ≤ s) :
    0 ≤ 7 * s ^ 2 - 9 * s + 2 := by
  nlinarith

/-- Exact parallel-class ratio bound from §2:
    for `n = 3r` (`r > 0`), `s ≥ 1`, and `j ≥ 0`,
    `n s / ((j + 1) * ((3s - 1)(3s - 2) / 2)) ≤ 3r / ((j + 1) s)`. -/
theorem parallel_ratio_bound (r s j : ℝ) (hr : 0 < r) (hs : 1 ≤ s) (hj : 0 ≤ j) :
    (3 * r) * s / ((j + 1) * ((3 * s - 1) * (3 * s - 2) / 2))
      ≤ 3 * r / ((j + 1) * s) := by
  have h3s1 : 0 < 3 * s - 1 := by linarith
  have h3s2 : 0 < 3 * s - 2 := by linarith
  have hbin : 0 < (3 * s - 1) * (3 * s - 2) / 2 := by positivity
  have hj1 : 0 < j + 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hden1 : 0 < (j + 1) * ((3 * s - 1) * (3 * s - 2) / 2) := mul_pos hj1 hbin
  have hden2 : 0 < (j + 1) * s := mul_pos hj1 hs0
  rw [div_le_div_iff₀ hden1 hden2]
  have hq : 0 ≤ 7 * s ^ 2 - 9 * s + 2 := parallel_tail_quad_nonneg s hs
  have hdiff :
      3 * r * ((j + 1) * ((3 * s - 1) * (3 * s - 2) / 2)) - 3 * r * s * ((j + 1) * s)
        = (3 / 2) * r * (j + 1) * (7 * s ^ 2 - 9 * s + 2) := by ring
  linarith [mul_nonneg (show (0 : ℝ) ≤ (3 / 2) * r * (j + 1) by positivity) hq]

/-- Exact limiting exponential product in the parallel-class second-moment calculation (§2):
    `exp(4/3) * exp(-2) * exp(2/3) = 1`. -/
theorem parallel_limiting_product :
    Real.exp (4 / 3 : ℝ) * Real.exp (-2 : ℝ) * Real.exp (2 / 3 : ℝ) = 1 := by
  rw [← Real.exp_add, ← Real.exp_add]
  have h : (4 / 3 : ℝ) + (-2 : ℝ) + (2 / 3 : ℝ) = 0 := by norm_num
  rw [h, Real.exp_zero]

/-- Number `T_s` of partitions of `3s` labelled points into `s` unordered triples,
    defined via `T₀ = 1` and `T_{s+1} = C(3s + 2, 2) * T_s`. -/
def triplePartitionCount : ℕ → ℕ
  | 0 => 1
  | s + 1 => Nat.choose (3 * s + 2) 2 * triplePartitionCount s

/-- Exact inclusion-exclusion formula for `D_i`, the number of pair-disjoint repartitions
    of `i` triples on `3i` points (§2). -/
def compatibleRepartitionCount (i : ℕ) : ℤ :=
  ∑ s ∈ Finset.range (i + 1),
    (Nat.choose i s : ℤ) * (triplePartitionCount (i - s) : ℤ) *
      ∑ l ∈ Finset.range (s + 1),
        (Nat.choose s l : ℤ) * (-3 : ℤ) ^ l * (2 : ℤ) ^ (s - l) *
          ((Nat.choose (3 * (i - s) + l) l * Nat.factorial l : ℕ) : ℤ)

/-- Exact small values `D₀ = 1, D₁ = 0, D₂ = 0, D₃ = 36, D₄ = 1296` (§2). -/
theorem compatibleRepartitionCount_small :
    compatibleRepartitionCount 0 = 1 ∧
    compatibleRepartitionCount 1 = 0 ∧
    compatibleRepartitionCount 2 = 0 ∧
    compatibleRepartitionCount 3 = 36 ∧
    compatibleRepartitionCount 4 = 1296 := by
  decide

/-! ## 3. Concrete Finite-Combinatorial Verification of Pasch, Mitre, and 6-Cycle -/

/-- Unordered pairs of a triple `(a, b, c)` (stored in canonical order `u < w`). -/
def triplePairs (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  let (a, b, c) := t
  [(min a b, max a b), (min a c, max a c), (min b c, max b c)]

/-- Deduplicated edge list of the pair graph `∂H`. -/
def pairEdges (blocks : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  (blocks.flatMap triplePairs).eraseDups

/-- Membership of an unordered pair `{x, y}` in `∂H`. -/
def hasPair (G : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  G.contains (min x y, max x y)

/-- Vertices appearing in a list of blocks (deduplicated). -/
def blockVerts (blocks : List (ℕ × ℕ × ℕ)) : List ℕ :=
  (blocks.flatMap (fun (a, b, c) => [a, b, c])).eraseDups

/-- Block degree (repetition count) of vertex `x` in `blocks`. -/
def blockDeg (blocks : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ :=
  (blocks.filter (fun (a, b, c) => x == a || x == b || x == c)).length

/-- Sum of squared block degrees `∑_{x < v} r_x²`. -/
def sumSqDeg (v : ℕ) (blocks : List (ℕ × ℕ × ℕ)) : ℕ :=
  ((List.range v).map (fun x => (blockDeg blocks x) ^ 2)).sum

/-- Wedge count `E_H = ∑_{x < v} C(r_x, 2)`. -/
def wedgeCount (v : ℕ) (blocks : List (ℕ × ℕ × ℕ)) : ℕ :=
  ((List.range v).map (fun x => Nat.choose (blockDeg blocks x) 2)).sum

/-- Number of unordered triangles `t₃(∂H)` on vertex set `{0, ..., v - 1}`. -/
def graphTriangles (v : ℕ) (G : List (ℕ × ℕ)) : ℕ :=
  ((List.range v).flatMap fun a =>
    (List.range v).flatMap fun b =>
      (List.range v).filterMap fun c =>
        if a < b ∧ b < c ∧ hasPair G a b ∧ hasPair G a c ∧ hasPair G b c
        then some (a, b, c) else none).length

/-- Extra triangle count `L_H = t₃(∂H) - |H|`. -/
def extraTriangles (v : ℕ) (blocks : List (ℕ × ℕ × ℕ)) : ℕ :=
  graphTriangles v (pairEdges blocks) - blocks.length

/-- Triple common-neighbor count `Z_H = ∑_{t ∈ H} |{x ∉ t : ∀ y ∈ t, {x, y} ∈ ∂H}|`. -/
def tripleCommonCount (v : ℕ) (blocks : List (ℕ × ℕ × ℕ)) : ℕ :=
  let G := pairEdges blocks
  (blocks.map fun (a, b, c) =>
    ((List.range v).filter fun x =>
      x != a && x != b && x != c &&
      hasPair G x a && hasPair G x b && hasPair G x c).length).sum

/-- All sublists of a list of blocks. -/
def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := allSublists xs
    rest ++ rest.map (x :: ·)

/-- Computable minimality predicate: `b ≥ 2`, linear (`|∂H| = 3b`), `v = b + 2`,
    and every proper subset of `s ≥ 2` blocks covers at least `s + 3` points. -/
def isMinimalPatternBool (v : ℕ) (blocks : List (ℕ × ℕ × ℕ)) : Bool :=
  blocks.length ≥ 2 &&
  (pairEdges blocks).length == 3 * blocks.length &&
  (blockVerts blocks).length == v &&
  v == blocks.length + 2 &&
  (allSublists blocks).all fun sub =>
    if 2 ≤ sub.length ∧ sub.length < blocks.length then
      (blockVerts sub).length ≥ sub.length + 3
    else true

/-- Concrete Pasch configuration `{012, 034, 135, 245}` on `{0, ..., 5}`. -/
def paschBlocks : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]

/-- Concrete mitre configuration `{014, 025, 036, 123, 456}` on `{0, ..., 6}`. -/
def mitreBlocks : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 3), (4, 5, 6)]

/-- Concrete 6-cycle configuration `{012, 723, 034, 745, 056, 761}` on `{0, ..., 7}`. -/
def cycle6Blocks : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (2, 3, 7), (0, 3, 4), (4, 5, 7), (0, 5, 6), (1, 6, 7)]

/-- Machine-checked finite combinatorial invariants of the Pasch configuration (`b=4, v=6`). -/
theorem pasch_concrete_invariants :
    isMinimalPatternBool 6 paschBlocks = true ∧
    paschBlocks.length = 4 ∧
    sumSqDeg 6 paschBlocks = 24 ∧
    graphTriangles 6 (pairEdges paschBlocks) = 8 ∧
    wedgeCount 6 paschBlocks = 6 ∧
    extraTriangles 6 paschBlocks = 4 ∧
    tripleCommonCount 6 paschBlocks = 0 := by
  decide

/-- Machine-checked finite combinatorial invariants of the mitre configuration (`b=5, v=7`). -/
theorem mitre_concrete_invariants :
    isMinimalPatternBool 7 mitreBlocks = true ∧
    mitreBlocks.length = 5 ∧
    sumSqDeg 7 mitreBlocks = 33 ∧
    graphTriangles 7 (pairEdges mitreBlocks) = 11 ∧
    wedgeCount 7 mitreBlocks = 9 ∧
    extraTriangles 7 mitreBlocks = 6 ∧
    tripleCommonCount 7 mitreBlocks = 2 := by
  decide

/-- Machine-checked finite combinatorial invariants of the 6-cycle configuration (`b=6, v=8`). -/
theorem cycle6_concrete_invariants :
    isMinimalPatternBool 8 cycle6Blocks = true ∧
    cycle6Blocks.length = 6 ∧
    sumSqDeg 8 cycle6Blocks = 42 ∧
    graphTriangles 8 (pairEdges cycle6Blocks) = 12 ∧
    wedgeCount 8 cycle6Blocks = 12 ∧
    extraTriangles 8 cycle6Blocks = 6 ∧
    tripleCommonCount 8 cycle6Blocks = 0 := by
  decide

/-! ## 4. Algebraic Structure for Mean, Variance, and Covariance Invariants -/

/-- Algebraic invariant record for a minimal linear triple system `H`. -/
structure PatternParams where
  b : ℚ
  v : ℚ
  a : ℚ
  sumSq : ℚ
  t3 : ℚ
  E : ℚ
  L : ℚ
  Z : ℚ

namespace PatternParams

/-- Linear mean shift `c_H = ∑ r_H² - t₃(∂H) - v(v - 1)/2`. -/
def c (H : PatternParams) : ℚ := H.sumSq - H.t3 - H.v * (H.v - 1) / 2

/-- Root-endpoint wedge rate `q_H = 2 E_H / (3 b_H)`. -/
def q (H : PatternParams) : ℚ := 2 * H.E / (3 * H.b)

/-- Root-pair extra-triangle rate `l_H = L_H / b_H`. -/
def l (H : PatternParams) : ℚ := H.L / H.b

/-- Root-triple common-neighbor rate `z_H = Z_H / b_H`. -/
def z (H : PatternParams) : ℚ := H.Z / H.b

/-- Rooted-block multiplicity `μ_H = 6 b_H / a_H`. -/
def mu (H : PatternParams) : ℚ := 6 * H.b / H.a

/-- Variance/covariance excess parameter `ξ(H, J; A_{H,J})`. -/
def xiMixed (H J : PatternParams) (A_HJ : ℚ) : ℚ :=
  A_HJ + H.mu * (-2 * H.q * J.E + 2 * H.l * J.L - H.z * J.Z)

/-- Self excess parameter `ξ_H = ξ(H, H; A_H)`. -/
def xi (H : PatternParams) (A_H : ℚ) : ℚ := xiMixed H H A_H

/-- Two-term asymptotic mean `m_H(n) = (n² + c_H n) / a_H`. -/
def meanPred (H : PatternParams) (n : ℚ) : ℚ := (n ^ 2 + H.c * n) / H.a

/-- Two-term asymptotic variance `(n² + (c_H + ξ_H) n) / a_H`. -/
def varPred (H : PatternParams) (A_H n : ℚ) : ℚ :=
  (n ^ 2 + (H.c + H.xi A_H) * n) / H.a

/-- Linear covariance coefficient `covCoeff(H, J; A_{H,J}) = ξ(H, J; A_{H,J}) / a_J`. -/
def covCoeff (H J : PatternParams) (A_HJ : ℚ) : ℚ :=
  xiMixed H J A_HJ / J.a

/-- Closed symmetric expression for the non-overlap part of `covCoeff(H, J)`:
    `(-8 E_H E_J + 12 L_H L_J - 6 Z_H Z_J) / (a_H a_J)`. -/
theorem covCoeff_expanded (H J : PatternParams) (A_HJ : ℚ)
    (hbH : H.b ≠ 0) (haH : H.a ≠ 0) (haJ : J.a ≠ 0) :
    covCoeff H J A_HJ
      = A_HJ / J.a + (-8 * H.E * J.E + 12 * H.L * J.L - 6 * H.Z * J.Z) / (H.a * J.a) := by
  unfold covCoeff xiMixed mu q l z
  field_simp [hbH, haH, haJ]
  ring

/-- **Universal exact symmetry of the linear covariance formula (Remark M4):**
    For any two minimal patterns `H, J` with nonzero block counts and automorphism orders,
    if the unordered overlap counts satisfy `a_H * A_{H,J} = a_J * A_{J,H}`, then
    `covCoeff H J A_HJ = covCoeff J H A_JH`. -/
theorem covCoeff_symm (H J : PatternParams) (A_HJ A_JH : ℚ)
    (hbH : H.b ≠ 0) (hbJ : J.b ≠ 0) (haH : H.a ≠ 0) (haJ : J.a ≠ 0)
    (hOverlap : H.a * A_HJ = J.a * A_JH) :
    covCoeff H J A_HJ = covCoeff J H A_JH := by
  rw [covCoeff_expanded H J A_HJ hbH haH haJ, covCoeff_expanded J H A_JH hbJ haJ haH]
  have hA : A_HJ / J.a = A_JH / H.a := by
    field_simp [haH, haJ]
    linarith
  rw [hA]
  congr 1
  field_simp [haH, haJ]

end PatternParams

/-- Algebraic invariant record for Pasch (`b=4, v=6, a=24`). -/
def paschParams : PatternParams :=
  { b := 4, v := 6, a := 24, sumSq := 24, t3 := 8, E := 6, L := 4, Z := 0 }

/-- Algebraic invariant record for Mitre (`b=5, v=7, a=12`). -/
def mitreParams : PatternParams :=
  { b := 5, v := 7, a := 12, sumSq := 33, t3 := 11, E := 9, L := 6, Z := 2 }

/-- Algebraic invariant record for 6-cycle (`b=6, v=8, a=12`). -/
def cycle6Params : PatternParams :=
  { b := 6, v := 8, a := 12, sumSq := 42, t3 := 12, E := 12, L := 6, Z := 0 }

/-- Exact Pasch invariants: `c = 1, q = 1, l = 1, z = 0, μ = 1, ξ = 2`,
    mean `(n² + n)/24`, variance `(n² + 3n)/24`. -/
theorem pasch_invariants (n : ℚ) :
    paschParams.c = 1 ∧
    paschParams.q = 1 ∧
    paschParams.l = 1 ∧
    paschParams.z = 0 ∧
    paschParams.mu = 1 ∧
    paschParams.xi 6 = 2 ∧
    paschParams.meanPred n = (n ^ 2 + n) / 24 ∧
    paschParams.varPred 6 n = (n ^ 2 + 3 * n) / 24 := by
  simp only [paschParams, PatternParams.c, PatternParams.q, PatternParams.l, PatternParams.z,
    PatternParams.mu, PatternParams.xi, PatternParams.xiMixed, PatternParams.meanPred,
    PatternParams.varPred]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · ring
  · ring

/-- Exact Mitre invariants: `c = 1, q = 6/5, l = 6/5, z = 2/5, μ = 5/2, ξ = 1`,
    mean `(n² + n)/12`, variance `(n² + 2n)/12`. -/
theorem mitre_invariants (n : ℚ) :
    mitreParams.c = 1 ∧
    mitreParams.q = 6 / 5 ∧
    mitreParams.l = 6 / 5 ∧
    mitreParams.z = 2 / 5 ∧
    mitreParams.mu = 5 / 2 ∧
    mitreParams.xi 21 = 1 ∧
    mitreParams.meanPred n = (n ^ 2 + n) / 12 ∧
    mitreParams.varPred 21 n = (n ^ 2 + 2 * n) / 12 := by
  simp only [mitreParams, PatternParams.c, PatternParams.q, PatternParams.l, PatternParams.z,
    PatternParams.mu, PatternParams.xi, PatternParams.xiMixed, PatternParams.meanPred,
    PatternParams.varPred]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · ring
  · ring

/-- Exact 6-cycle invariants: `c = 2, q = 4/3, l = 1, z = 0, μ = 3, ξ = 0`,
    mean `(n² + 2n)/12`, variance `(n² + 2n)/12`. -/
theorem cycle6_invariants (n : ℚ) :
    cycle6Params.c = 2 ∧
    cycle6Params.q = 4 / 3 ∧
    cycle6Params.l = 1 ∧
    cycle6Params.z = 0 ∧
    cycle6Params.mu = 3 ∧
    cycle6Params.xi 60 = 0 ∧
    cycle6Params.meanPred n = (n ^ 2 + 2 * n) / 12 ∧
    cycle6Params.varPred 60 n = (n ^ 2 + 2 * n) / 12 := by
  simp only [cycle6Params, PatternParams.c, PatternParams.q, PatternParams.l, PatternParams.z,
    PatternParams.mu, PatternParams.xi, PatternParams.xiMixed, PatternParams.meanPred,
    PatternParams.varPred]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · ring
  · ring

/-- Exact mixed linear covariances across `{Pasch, Mitre, 6-cycle}` in both orders:
    `Cov(P, M) = -1/4`, `Cov(P, C₆) = 0`, `Cov(M, C₆) = 0`. -/
theorem mixed_covariance_coefficients :
    PatternParams.covCoeff paschParams mitreParams 3 = -1 / 4 ∧
    PatternParams.covCoeff mitreParams paschParams 6 = -1 / 4 ∧
    PatternParams.covCoeff paschParams cycle6Params 12 = 0 ∧
    PatternParams.covCoeff cycle6Params paschParams 24 = 0 ∧
    PatternParams.covCoeff mitreParams cycle6Params 36 = 0 ∧
    PatternParams.covCoeff cycle6Params mitreParams 36 = 0 := by
  unfold PatternParams.covCoeff PatternParams.xiMixed PatternParams.mu PatternParams.q
    PatternParams.l PatternParams.z paschParams mitreParams cycle6Params
  norm_num

/-! ## 5. Transfer Exponent Bounds (M2, M3, M5) -/

/-- Exact Hölder exponent inequality for `g = 1200` color groups (§6.5):
    `12 g / (7 (g - 1)) = 14400 / 8393 < 2`, so second moments of `f_i - 1` suffice,
    and `n² k^{-g/2} = n^{-1}` for `k = n^{1/200}`. -/
theorem color_group_holder_and_decay :
    let g : ℚ := 1200
    (12 * g) / (7 * (g - 1)) < 2 ∧
    (2 : ℚ) - (g / 2) * (1 / 200) = -1 := by
  norm_num

/-- Exact explicit error exponents (M3 & M5) with `k = n^{1/200}`, `s = g k ~ n^{1/200}`:
    - M3 truncation error `s^{12} = n^{3/50} < n^{14/25}`,
    - Node variance error `k^4 = n^{1/50} < n^{14/25}`,
    - Dominant Hölder interpolation error `s^4 n^2 s^2 (s^8 / n^2)^{3/4} = s^{12} n^{1/2} = n^{14/25} < n`. -/
theorem explicit_error_exponents :
    let α : ℚ := 1 / 200
    (4 * α + 2 + 2 * α + (3 / 4) * (8 * α - 2) = 14 / 25) ∧
    (12 * α = 3 / 50) ∧
    (4 * α = 1 / 50) ∧
    (1 / 50 : ℚ) < 3 / 50 ∧
    (3 / 50 : ℚ) < 14 / 25 ∧
    (14 / 25 : ℚ) < 1 := by
  norm_num

/-- Exact palette error-rate exponents after multiplying by `k = N^{1/200}` (M2 table):
    every source error in `sec06_palettes.tex` is `o(1/k)` with tightest margin `N^{-3/40}`. -/
theorem palette_error_exponents :
    let α : ℚ := 1 / 200
    (4 * α - 2 / 5 = -19 / 50) ∧
    (1 + 4 * α - 6 / 5 = -9 / 50) ∧
    (4 * α - 1 / 5 = -9 / 50) ∧
    (4 * α - 1 = -49 / 50) ∧
    (6 * α - 3 / 10 = -27 / 100) ∧
    (5 * α - 1 / 10 = -3 / 40) ∧
    (-3 / 40 : ℚ) < 0 := by
  norm_num

end STSLimitLaws
