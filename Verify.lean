import Paper.Section1
import Paper.Section3
import Paper.Section4
import Paper.Section5
import Paper.Section6
import Paper.AppendixB
import Library.P4.RobustSelectionOnSampleFreeSliceIsComputable

/-! # Check of the axioms

`lake env lean Verify.lean` goes through every statement of `Paper/`, and then through every formal
theorem in the table "What was checked by machine" of the paper, under the names that are printed there.
It stops with an error if one of them uses an axiom other than the three standard ones of Lean and Mathlib,
`propext`, `Classical.choice` and `Quot.sound`. In particular `sorry` would be found. -/

open Lean Elab Command in
/-- An error unless each of the theorems uses only the three standard axioms. -/
elab "#standard_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let used ← collectAxioms name
    let extra := used.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
    unless extra.isEmpty do throwErrorAt id "{name} uses {extra}"
    logInfoAt id m!"{name}: ok"

/-! ## The statements of the paper, in its order -/

-- Paper/Section1.lean
#standard_axioms
  Paper.theorem_1_2
  Paper.eps0_pos
  Paper.theorem_1_3_a
  Paper.theorem_1_3_b
  Paper.theorem_1_3
  Paper.in_short_zero
  Paper.in_short_positive
  Paper.corollary_1_4
  Paper.corollary_1_4_algorithm

-- Paper/Section2.lean
#standard_axioms
  Paper.local_of_no_sample
  Paper.names_sampleFree
  Paper.names_oneSampleCausal
  Paper.causal_mono
  Paper.causal_valid
  Paper.proposition_2_3_a
  Paper.proposition_2_3_b
  Paper.proposition_2_3_c
  Paper.proposition_2_3_d
  Paper.lemma_2_5_a
  Paper.lemma_2_5_b
  Paper.lemma_2_5_c

-- Paper/Section3.lean
#standard_axioms
  Paper.lemma_3_2
  Paper.proposition_3_3_exact
  Paper.proposition_3_3

-- Paper/Section4.lean
#standard_axioms
  Paper.proposition_4_1
  Paper.lemma_4_2
  Paper.proposition_4_3

-- Paper/Section5.lean
#standard_axioms
  Paper.lemma_5_1
  Paper.lemma_5_2_finite
  Paper.lemma_5_2_list
  Paper.proposition_5_3

-- Paper/Section6.lean
#standard_axioms
  Paper.dead_iff
  Paper.terminal_iff
  Paper.alpha_zero
  Paper.beta_eq
  Paper.alpha_succ
  Paper.gamma_zero
  Paper.gamma_succ
  Paper.codeJoint_inj
  Paper.state_off
  Paper.state_left
  Paper.table_2_alpha
  Paper.table_2_beta
  Paper.table_2_off_spine
  Paper.table_2_terminal
  Paper.table_2_level
  Paper.table_2_left
  Paper.lemma_6_1
  Paper.programValue_iff
  Paper.lemma_6_3_a
  Paper.lemma_6_3_b_lower
  Paper.lemma_6_3_b_upper
  Paper.lemma_6_3_c
  Paper.lemma_6_4
  Paper.lemma_6_5_spine
  Paper.lemma_6_5_entrance
  Paper.halfway
  Paper.lemma_6_6_value
  Paper.lemma_6_6
  Paper.lemma_6_7
  Paper.lemma_6_8
  Paper.proposition_6_9

-- Paper/AppendixB.lean
#standard_axioms
  Paper.proposition_B_1

/-! ## The formal theorems of the paper's table -/

-- Theorem 1.2
#standard_axioms
  P4.SampleFreeSelectionIsComputableAtEveryTolerance.target
  P4.RobustSelectionOnSampleFreeSliceIsComputable.target

-- Theorem 1.3
#standard_axioms
  P4.OneSampleSelectionIsWKLAtEverySmallTolerance.target
  P4.OneSampleSelectionIsWKLAtEverySmallTolerance.upper
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.target
  P4.Existence.main_result

-- Corollary 1.4
#standard_axioms
  P4.WKLNotComputable.main_result

-- Proposition 2.3
#standard_axioms
  P4.BayesSpine.main_result

-- Lemma 2.5
#standard_axioms
  P4.Value.main_result
  P4.Bellman.main_result
  P4.Existence.Proof.vn_le_optimal
  P4.Existence.Proof.optimal_attained
  P4.Existence.Proof.optimal_bounds
  P4.TreeReduction.main_result

-- Lemma 3.2
#standard_axioms
  P4.SampleFreeSelectionIsComputableAtEveryTolerance.Unique.Aux_target.local_bound

-- Proposition 3.3
#standard_axioms
  P4.SampleFreeSelectionIsComputableAtEveryTolerance.Exists.target

-- Proposition 4.1
#standard_axioms
  P4.SampleFreeSelectionIsComputableAtEveryTolerance.Unique.target

-- Lemma 4.2
#standard_axioms
  P4.SampleFreeSelectionIsComputableAtEveryTolerance.ZeroSet.target

-- Proposition 4.3
#standard_axioms
  P4.UniqueZeroInHilbertCubeIsComputable.target

-- Lemma 5.1
#standard_axioms
  P4.Continuity.type_truncation

-- Lemma 5.2
#standard_axioms
  P4.Continuity.posterior_modulus
  P4.Continuity.finite_violation

-- Proposition 5.3
#standard_axioms
  P4.Continuity.limit_closed

-- Lemma 6.1
#standard_axioms
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.encoder_dom
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.realizes_encoder

-- Lemma 6.3
#standard_axioms
  P4.RobustD0Relay.Proof.q_upper
  P4.RobustD0Relay.Proof.q_lower
  P4.RobustD0Relay.Proof.constant_band
  P4.RelayChain.Proof.optimal_upper

-- Lemma 6.4
#standard_axioms
  P4.RobustD0Relay.Proof.force

-- Lemma 6.5
#standard_axioms
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.spine_ratios
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.entrance_ratios

-- Lemma 6.6
#standard_axioms
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.reader_band_gap
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.reader_force

-- Lemma 6.7
#standard_axioms
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.relay_gaps
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.relay_force

-- Lemma 6.8
#standard_axioms
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.relay_ratios_step

-- Proposition 6.9
#standard_axioms
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.relay_chain
  P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target.force_entrance

-- Proposition B.1
#standard_axioms
  P4.ExactCells.main_result
