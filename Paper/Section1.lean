import Paper.Section2
import Library.P4.Hard.WKLNotComputable

/-! # Section 1. The results -/

namespace Paper

open P4

/-- **Theorem 1.2.** Without samples, one algorithm serves all inputs, for every positive error. -/
theorem theorem_1_2 (ε : ℚ) (hε : 0 < ε) : (SolProblem (names SampleFree) ε).Computable :=
  names_sampleFree ▸ SampleFreeSelectionIsComputableAtEveryTolerance.target ε hε

/-- The number `ε₀` of Theorem 1.3, as Section 6 has it. -/
def eps0 : ℚ := 1 / 128

theorem eps0_pos : 0 < eps0 := by norm_num [eps0]

/-- **Theorem 1.3(a).** The encoder `E` and the decoder `D`. -/
theorem theorem_1_3_a : ∃ E D : OCode, ∀ t ∈ WKL.dom, ∃ p, Realizes E t p ∧ p ∈ names (Causal 1) ∧
    ∀ q ∈ (SolProblem (names (Causal 1)) eps0).sol p, ∃ f, Realizes D (pairStream t q) f ∧ f ∈ WKL.sol t := by
  obtain ⟨E, D, H⟩ := OneSampleSelectionIsWKLAtEverySmallTolerance.lower
  refine ⟨E, D, fun t ht => ?_⟩
  obtain ⟨p, hp, hdom, -, hdec⟩ := H _ names_oneSampleCausal.ge (causal_valid 1) eps0 eps0_pos.le le_rfl t ht
  exact ⟨p, hp, hdom, hdec⟩

/-- **Theorem 1.3(b).** The two algorithms of the upper bound, for exactly optimal profiles of all valid instances. -/
theorem theorem_1_3_b : ∃ E D : OCode, ∀ p ∈ MAIN, ∃ t, Realizes E p t ∧ t ∈ WKL.dom ∧
    ∀ f ∈ WKL.sol t, ∃ q, Realizes D (pairStream p f) q ∧ q ∈ (SolProblem MAIN 0).sol p := by
  obtain ⟨E, D, H⟩ := OneSampleSelectionIsWKLAtEverySmallTolerance.upper
  refine ⟨E, D, fun p hp => ?_⟩
  obtain ⟨t, ht, hdom, -, hdec⟩ := H MAIN subset_rfl 0 le_rfl p hp
  exact ⟨t, ht, hdom, hdec⟩

/-- **Theorem 1.3.** For every error from `0` to `ε₀` and every class of valid instances that contains all one-sample causal
standard ones, finding an `ε`-optimal profile is Weihrauch equivalent to `WKL`. -/
theorem theorem_1_3 (ε : ℚ) (h0 : 0 ≤ ε) (hε : ε ≤ eps0) (D : Set (ℕ → ℕ)) (hD : names (Causal 1) ⊆ D) (hv : D ⊆ MAIN) :
    SolProblem D ε ≡W WKL := by
  obtain ⟨E, K, H⟩ := OneSampleSelectionIsWKLAtEverySmallTolerance.lower
  obtain ⟨E', K', H'⟩ := OneSampleSelectionIsWKLAtEverySmallTolerance.upper
  exact ⟨⟨E', K', H' D hv ε h0⟩, ⟨E, K, H D (names_oneSampleCausal.ge.trans hD) hv ε h0 hε⟩⟩

/-- **In short**, first half: `BR_0` is computable, for every positive error. -/
theorem in_short_zero (ε : ℚ) (hε : 0 < ε) : (BR ε 0).Computable := theorem_1_2 ε hε

/-- **In short**, second half: `BR_k ≡_W WKL` for every `k ≥ 1`, for every error up to `ε₀`. -/
theorem in_short_positive (ε : ℚ) (h0 : 0 ≤ ε) (hε : ε ≤ eps0) (k : ℕ) (hk : 1 ≤ k) : BR ε k ≡W WKL := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact theorem_1_3 ε h0 hε _ (causal_mono (by omega)) (causal_valid _)

/-- **Corollary 1.4**, first part. A one-sample causal standard instance with a computable name, none of whose `ε₀`-optimal
profiles has a computable name. -/
theorem corollary_1_4 : ∃ p ∈ names (Causal 1), Computable p ∧
    ∀ x ∈ (decodeInstance p).Sol eps0, ∀ q, NamesProfile (decodeInstance p).G q x → ¬ Computable q := by
  have H := theorem_1_3 eps0 eps0_pos.le le_rfl _ subset_rfl (causal_valid 1)
  obtain ⟨p, hp, hc, -, hq⟩ := (WKLNotComputable.main_result.2.2.1 _ H.2).2.2
  exact ⟨p, hp, hc, fun x hx q hn => hq q ⟨x, hx, hn⟩⟩

/-- **Corollary 1.4**, second part. No algorithm serves all one-sample causal standard instances. -/
theorem corollary_1_4_algorithm (ε : ℚ) (h0 : 0 < ε) (hε : ε ≤ eps0) : ¬ (SolProblem (names (Causal 1)) ε).Computable :=
  (WKLNotComputable.main_result.2.2.1 _ (theorem_1_3 ε h0.le hε _ subset_rfl (causal_valid 1)).2).2.1

end Paper
