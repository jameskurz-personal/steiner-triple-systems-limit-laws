module

public import STSLimitLaws

/-!
# Axiom and Signature Audit for `STSLimitLaws`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Verifies exact type signatures and axiom dependencies for all 23 exported theorems in
`STSLimitLaws.ParallelClassesAndLedger`. Every declaration must depend strictly on standard
Lean axioms `[propext, Classical.choice, Quot.sound]` with no placeholders, no unverified
kernel bypasses, and zero warnings under `lake build --wfail`.
-/

#check @STSLimitLaws.cross_term_ledger_int
#print axioms STSLimitLaws.cross_term_ledger_int

#check @STSLimitLaws.cross_term_ledger_scaled
#print axioms STSLimitLaws.cross_term_ledger_scaled

#check @STSLimitLaws.placement_normalizer_cancellation
#print axioms STSLimitLaws.placement_normalizer_cancellation

#check @STSLimitLaws.compatible_union_quadratic_diff
#print axioms STSLimitLaws.compatible_union_quadratic_diff

#check @STSLimitLaws.parallel_overlap_exponent_rat
#print axioms STSLimitLaws.parallel_overlap_exponent_rat

#check @STSLimitLaws.parallel_overlap_exponent_real
#print axioms STSLimitLaws.parallel_overlap_exponent_real

#check @STSLimitLaws.parallel_tail_quad_nonneg
#print axioms STSLimitLaws.parallel_tail_quad_nonneg

#check @STSLimitLaws.parallel_tail_quad_nonneg_int
#print axioms STSLimitLaws.parallel_tail_quad_nonneg_int

#check @STSLimitLaws.parallel_ratio_bound
#print axioms STSLimitLaws.parallel_ratio_bound

#check @STSLimitLaws.parallel_limiting_product
#print axioms STSLimitLaws.parallel_limiting_product

#check @STSLimitLaws.compatibleRepartitionCount_small
#print axioms STSLimitLaws.compatibleRepartitionCount_small

#check @STSLimitLaws.pasch_concrete_invariants
#print axioms STSLimitLaws.pasch_concrete_invariants

#check @STSLimitLaws.mitre_concrete_invariants
#print axioms STSLimitLaws.mitre_concrete_invariants

#check @STSLimitLaws.cycle6_concrete_invariants
#print axioms STSLimitLaws.cycle6_concrete_invariants

#check @STSLimitLaws.PatternParams.covCoeff_expanded
#print axioms STSLimitLaws.PatternParams.covCoeff_expanded

#check @STSLimitLaws.PatternParams.covCoeff_symm
#print axioms STSLimitLaws.PatternParams.covCoeff_symm

#check @STSLimitLaws.pasch_invariants
#print axioms STSLimitLaws.pasch_invariants

#check @STSLimitLaws.mitre_invariants
#print axioms STSLimitLaws.mitre_invariants

#check @STSLimitLaws.cycle6_invariants
#print axioms STSLimitLaws.cycle6_invariants

#check @STSLimitLaws.mixed_covariance_coefficients
#print axioms STSLimitLaws.mixed_covariance_coefficients

#check @STSLimitLaws.color_group_holder_and_decay
#print axioms STSLimitLaws.color_group_holder_and_decay

#check @STSLimitLaws.explicit_error_exponents
#print axioms STSLimitLaws.explicit_error_exponents

#check @STSLimitLaws.palette_error_exponents
#print axioms STSLimitLaws.palette_error_exponents
