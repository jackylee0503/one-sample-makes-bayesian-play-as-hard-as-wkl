import Paper.Section2

/-! # Section 5. The upper bound -/

namespace Paper

open P4

/-- **Lemma 5.1.** -/
theorem lemma_5_1 (I : Instance) (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (n : ℕ) :
    0 ≤ I.Z x i h - ∑ t ∈ Finset.range (I.tailMod i n), (I.w i t : ℝ) * I.lik x i t h ∧
    I.Z x i h - ∑ t ∈ Finset.range (I.tailMod i n), (I.w i t : ℝ) * I.lik x i t h ≤ (1 / 2 : ℝ) ^ n :=
  ⟨(Continuity.type_truncation I v x i h n).1, (Continuity.type_truncation I v x i h n).2.1⟩

/-- **Lemma 5.2**, the fact behind it: a profile that is not exactly optimal reveals this in finitely many probabilities, each
known up to some `η > 0`. -/
theorem lemma_5_2_finite (I : Instance) (v : I.Valid) (x : Profile I.G) (hx : x ∉ I.Sol 0) :
    ∃ (i : I.G.Player) (h : I.G.History) (η : ℚ) (F : Finset (Σ j : I.G.Player, I.G.History × I.G.Act j)),
      0 < η ∧ ∀ y : Profile I.G, (∀ c ∈ F, |(y c.1).prob c.2.1 c.2.2 - (x c.1).prob c.2.1 c.2.2| ≤ ((η : ℚ) : ℝ)) →
        (((0 : ℚ) : ℝ) : EReal) < I.d y i h :=
  Continuity.finite_violation I v 0 le_rfl x hx

/-- **Lemma 5.2**, the two checked facts that Appendix C names. The code `E` lists finite sets of conditions; every set is
satisfied only by profiles that are not `ε`-optimal, and a profile that is not `ε`-optimal satisfies one of them. The input
stream `r` is a tolerance `ε` followed by a name of an instance. -/
theorem lemma_5_2_list : TreeReduction.UViolationEffectiveStatement := TreeReduction.main_result.1

/-- **Proposition 5.3.** One pair of algorithms reduces `Opt_ε(D)` to `WKL` for every class `D` of valid instances and every
rational `ε ≥ 0`. -/
theorem proposition_5_3 : ∃ E K : OCode, ∀ D ⊆ MAIN, ∀ ε : ℚ, 0 ≤ ε → ReducesVia E K (SolProblem D ε) WKL :=
  OneSampleSelectionIsWKLAtEverySmallTolerance.upper

end Paper
