import Paper.Section3

/-! # Section 4. Without samples: an algorithm -/

namespace Paper

open P4 SampleFreeSelectionIsComputableAtEveryTolerance

/-- **Proposition 4.1.** A sample-free standard instance has at most one `λ`-solution. -/
theorem proposition_4_1 (k : ℕ) (hk : 0 < k) (I : Instance) (s : SampleFree I) (x y : Profile I.G)
    (W W' : I.G.Player → I.G.History → ℝ) (H : IsLambdaSolution (1 / k) I x W) (H' : IsLambdaSolution (1 / k) I y W') :
    x = y ∧ W = W' :=
  letI : Bonus := ⟨k, hk⟩
  Unique.target I ⟨s.1.valid, s.1.pennies, s.1.truth, s.1.noise, s.1.program, s.1.rest,
    fun i h => local_of_no_sample h _ (s.2 i 0 h), fun i h => (s.2 i 0 h).trans_le (by norm_num)⟩ s.2 x y W W' H H'

/-- The list of numbers that stands for the pair `(x, W)`. Appendix C says how it differs from the printed one. -/
noncomputable abbrev point {G : Game} (x : Profile G) (W : G.Player → G.History → ℝ) : ℕ → ℝ := ZeroSet.table G x W

/-- **Lemma 4.2.** The functions `f p k` are computable, and their common zeros are the points of the `λ`-solutions. -/
theorem lemma_4_2 (k : ℕ) (hk : 0 < k) : ∃ (c : OCode) (f : (ℕ → ℕ) → (ℕ → ℝ) → ℕ → ℝ),
    (∀ p ∈ names SampleFree, ∀ z : ℕ → ℝ, (∀ m, 0 ≤ z m ∧ z m ≤ 1) →
      ∀ q, NamesTable q z → ∃ v, Realizes c (pairStream p q) v ∧ NamesTable v (f p z)) ∧
    ∀ p ∈ names SampleFree, ∀ z : ℕ → ℝ, (∀ m, 0 ≤ z m ∧ z m ≤ 1) →
      ((∀ m, f p z m ≤ 0) ↔ ∃ x W, IsLambdaSolution (1 / k) (decodeInstance p) x W ∧ z = point x W) := by
  letI : Bonus := ⟨k, hk⟩
  rw [names_sampleFree]
  exact ZeroSet.target

/-- **Proposition 4.3.** If the functions `f p k` have exactly one common zero `r p`, one algorithm computes it from `p`. -/
theorem proposition_4_3 (P : Set (ℕ → ℕ)) (c : OCode) (f : (ℕ → ℕ) → (ℕ → ℝ) → ℕ → ℝ) (r : (ℕ → ℕ) → ℕ → ℝ)
    (hf : ∀ p ∈ P, ∀ z : ℕ → ℝ, (∀ m, 0 ≤ z m ∧ z m ≤ 1) →
      ∀ q, NamesTable q z → ∃ v, Realizes c (pairStream p q) v ∧ NamesTable v (f p z))
    (hr : ∀ p ∈ P, (∀ m, 0 ≤ r p m ∧ r p m ≤ 1) ∧ ∀ k, f p (r p) k ≤ 0)
    (one : ∀ p ∈ P, ∀ z : ℕ → ℝ, (∀ m, 0 ≤ z m ∧ z m ≤ 1) → (∀ k, f p z k ≤ 0) → z = r p) :
    ∃ c' : OCode, ∀ p ∈ P, ∃ v, Realizes c' p v ∧ NamesTable v (r p) :=
  UniqueZeroInHilbertCubeIsComputable.target P c f r hf hr one

end Paper
