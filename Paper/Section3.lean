import Paper.Section2

/-! # Section 3. A bonus for mixing

The number `λ` is `1/k` for a natural number `k ≥ 1`. -/

namespace Paper

open P4 SampleFreeSelectionIsComputableAtEveryTolerance

/-- **Definition 3.1.** `(x, W)` is a `λ`-solution. Here `Q a` is `Q_i^{x,W}(a,h)` and `κ` is `κ_i^x(h)`. -/
def IsLambdaSolution (lam : ℝ) (I : Instance) (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ) : Prop :=
  ∀ i h,
    let Q : I.G.Act i → ℝ := fun a => ∑ b, I.pred x i h b *
      ((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ) + (I.G.δ : ℝ) * W i (h ++ [I.G.join i a b]))
    let κ : ℝ := lam * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1
    0 ≤ W i h ∧ W i h ≤ 2 ∧
    W i h = ∑ a, (x i).prob h a * Q a + κ * (1 - ∑ a, (x i).prob h a ^ 2) ∧
    ∀ a, Q a - 2 * κ * (x i).prob h a ≤ ∑ a', (x i).prob h a' * (Q a' - 2 * κ * (x i).prob h a')

/-- **Lemma 3.2.** The distribution `q` of the paper is `ρ(· ∣ h)`. -/
theorem lemma_3_2 (k : ℕ) (hk : 0 < k) (I : Instance) (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ)
    (H : IsLambdaSolution (1 / k) I x W) (i : I.G.Player) (h : I.G.History) (ρ : Strategy I.G i) :
    let Q : I.G.Act i → ℝ := fun a => ∑ b, I.pred x i h b *
      ((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ) + (I.G.δ : ℝ) * W i (h ++ [I.G.join i a b]))
    let κ : ℝ := 1 / k * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1
    ∑ a, ρ.prob h a * Q a + κ * (1 - ∑ a, ρ.prob h a ^ 2) + κ * ∑ a, ((x i).prob h a - ρ.prob h a) ^ 2 ≤ W i h :=
  letI : Bonus := ⟨k, hk⟩
  Unique.Aux_target.local_bound (I := I) (x := x) (W := W) H i h ρ

/-- **Proposition 3.3**, first part: every valid instance has an exactly optimal profile. -/
theorem proposition_3_3_exact (p : ℕ → ℕ) (hp : p ∈ MAIN) : ((decodeInstance p).Sol 0).Nonempty :=
  Existence.main_result.1 p hp

/-- **Proposition 3.3**, second part: there is a `λ`-solution, and the profile of every `λ`-solution is `λ`-optimal. -/
theorem proposition_3_3 (k : ℕ) (hk : 0 < k) (I : Instance) (v : I.Valid) :
    (∃ x W, IsLambdaSolution (1 / k) I x W) ∧
    ∀ x W, IsLambdaSolution (1 / k) I x W → x ∈ I.Sol (1 / (k : ℚ)) :=
  letI : Bonus := ⟨k, hk⟩
  Exists.target I v

end Paper
