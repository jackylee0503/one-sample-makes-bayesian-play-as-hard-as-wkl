import Library.P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice

/-!
# With one sample, every small enough tolerance is as hard as WKL

`WKLReducesToRobustSelectionOnCausalOneSampleSlice` proves the lower bound for the tolerance `1/128` and for the class of all
one-sample causal standard instances. A smaller tolerance only leaves fewer solutions, and a larger class of instances still
contains those of the encoder. So one encoder and one decoder serve all tolerances from `0` to `1/128` and all these classes.
The upper bound holds for every tolerance.
-/

namespace P4.OneSampleSelectionIsWKLAtEverySmallTolerance

open P4 P4.CausalOneSampleSlice

/-- The lower bound with the number `1/128` written out. -/
theorem lower : ∃ H K : OCode, ∀ D : Set (ℕ → ℕ), S_causal ⊆ D → D ⊆ MAIN → ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol →
    ReducesVia H K WKL (SolProblem D ε) := by
  obtain ⟨H, K, h⟩ := WKLReducesToRobustSelectionOnCausalOneSampleSlice.target
  refine ⟨H, K, fun D hS hD ε h0 hε p hp => ?_⟩
  obtain ⟨p', hp', hdom, _, hdec⟩ := h p hp
  refine ⟨p', hp', hS hdom, P4.Existence.Proof.named_total _ hD ε h0 _ (hS hdom), fun q' hq' => hdec q' ?_⟩
  obtain ⟨x, hx, hn⟩ := hq'
  exact ⟨x, fun i h => (hx i h).trans (by exact_mod_cast hε), hn⟩

theorem target : ∃ ε₀ : ℚ, 0 < ε₀ ∧ ∃ H K : OCode,
    ∀ D : Set (ℕ → ℕ), S_causal ⊆ D → D ⊆ MAIN → ∀ ε : ℚ, 0 ≤ ε → ε ≤ ε₀ →
      ReducesVia H K WKL (SolProblem D ε) ∧ SolProblem D ε ≤W WKL := by
  obtain ⟨H, K, h⟩ := lower
  exact ⟨eTol, by norm_num [eTol], H, K, fun D hS hD ε h0 hε =>
    ⟨h D hS hD ε h0 hε, P4.TreeReduction.main_result.2.2.2.2.2.1 _ hD ε h0 hε⟩⟩

/-- The other direction needs no bound on the tolerance: an exactly optimal profile is `ε`-optimal for every `ε ≥ 0`.
One pair of codes serves every class of valid instances and every such `ε`. -/
theorem upper : ∃ H K : OCode, ∀ D ⊆ MAIN, ∀ ε : ℚ, 0 ≤ ε → ReducesVia H K (SolProblem D ε) WKL := by
  obtain ⟨H, K, h⟩ := P4.TreeReduction.main_result.2.2.2.2.2.1 MAIN (fun _ h => h) 0 le_rfl (by norm_num [eTol])
  refine ⟨H, K, fun D hD ε hε p hp => ?_⟩
  obtain ⟨p', hp', hdom, hne, hdec⟩ := h p (hD hp)
  refine ⟨p', hp', hdom, hne, fun q' hq' => ?_⟩
  obtain ⟨q, hq, x, hx, hn⟩ := hdec q' hq'
  exact ⟨q, hq, x, fun i h => (hx i h).trans (by exact_mod_cast hε), hn⟩

end P4.OneSampleSelectionIsWKLAtEverySmallTolerance
