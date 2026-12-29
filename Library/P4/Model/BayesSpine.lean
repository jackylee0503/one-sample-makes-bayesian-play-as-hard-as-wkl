import Library.P4.Targets


namespace P4.BayesSpine

/-!
# BayesSpine — the Bayesian spine of the semantics

Conjunction of five frozen targets of `Library/P4/Targets.lean`, unchanged:
evidence bounds `Z ≥ (1/16)|A_{-i}|^{-|h|}` and `Z ≥ (1/16) L_{i,0}`, kernels are probability
distributions, posterior and predictive are probability distributions, and the chain rule
`Z(h·(a,b)) = Z(h) · pred(b | h)` in which the own action contributes no likelihood factor.
-/

open P4

/-- S.6 ∧ S.7 ∧ S.8 ∧ S.9 ∧ S.10, each exactly as frozen in `P4.Targets`. -/
def SpineStatement : Prop :=
  SEvidenceNoiseBoundStatement ∧ SEvidencePeerBoundStatement ∧ SKernelStatement ∧
    SPosteriorStatement ∧ SInterventionStatement

namespace Proof

open scoped BigOperators

private theorem tree_distribution {G : Game} {i : G.Player} (x : Profile G)
    (tree : DTree G i) : (∀ b, 0 ≤ tree.eval x b) ∧ ∑ b, tree.eval x b = 1 := by
  classical
  induction tree with
  | leaf b =>
    constructor
    · intro a
      simp only [DTree.eval]
      split <;> norm_num
    · simp [DTree.eval]
  | coin q hq lo hi hlo hhi =>
    have hq₀ : 0 ≤ (q : ℝ) := by exact_mod_cast hq.1
    have hq₁ : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
    constructor
    · intro b
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq₁) (hlo.1 b))
        (mul_nonneg hq₀ (hhi.1 b))
    · simp only [DTree.eval, Finset.sum_add_distrib, ← Finset.mul_sum, hlo.2, hhi.2, mul_one]
      exact sub_add_cancel _ _
  | sample j g kids ih =>
    constructor
    · intro b
      exact Finset.sum_nonneg fun a _ => mul_nonneg ((x j).nonneg g a) ((ih a).1 b)
    · simp only [DTree.eval]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (ih _).2, mul_one]
      exact (x j).sum_one g

private theorem opp_card_pos (G : Game) (i : G.Player) :
    0 < (Fintype.card (G.OppAction i) : ℝ) := by
  have : Nonempty (G.OppAction i) :=
    ⟨fun j => ⟨0, lt_of_lt_of_le Nat.zero_lt_two (G.two_le_nA j.1)⟩⟩
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (G.OppAction i))

private theorem kernel_distribution : SKernelStatement := by
  intro I x i t h
  match t with
  | 0 =>
    constructor
    · intro b
      exact Finset.prod_nonneg fun j _ => (x j.1).nonneg h (b j)
    · change ∑ b : I.G.OppAction i, (∏ j : I.G.Opp i, (x j.1).prob h (b j)) = 1
      rw [← Fintype.prod_sum]
      simp only [Strategy.sum_one, Finset.prod_const_one]
  | 1 =>
    have hc := opp_card_pos I.G i
    constructor
    · intro b
      exact (inv_pos.mpr hc).le
    · change ∑ _ : I.G.OppAction i, (Fintype.card (I.G.OppAction i) : ℝ)⁻¹ = 1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc.ne'
  | n + 2 => exact tree_distribution x (I.tree i n h)

variable {I : Instance} (x : Profile I.G) (i : I.G.Player) (h : I.G.History)

private theorem kernel_le_one (t : ℕ) (b : I.G.OppAction i) :
    I.kernel x i t h b ≤ 1 := by
  classical
  obtain ⟨hn, hs⟩ := kernel_distribution I x i t h
  rw [← hs]
  exact Finset.single_le_sum (fun b _ => hn b) (Finset.mem_univ b)

private theorem lik_nonneg (t : ℕ) : 0 ≤ I.lik x i t h :=
  Finset.prod_nonneg fun s _ => (kernel_distribution I x i t (h.take s)).1 _

private theorem lik_le_one (t : ℕ) : I.lik x i t h ≤ 1 :=
  Finset.prod_le_one₀
    (fun s _ => (kernel_distribution I x i t (h.take s)).1 _)
    (fun s _ => kernel_le_one x i (h.take s) t _)

private theorem lik_noise :
    I.lik x i 1 h = ((Fintype.card (I.G.OppAction i) : ℝ)⁻¹) ^ h.length := by
  simp [Instance.lik, Instance.kernel]

private theorem lik_append (t : ℕ) (e : I.G.JointAction) :
    I.lik x i t (h ++ [e]) = I.lik x i t h * I.kernel x i t h (I.G.opp i e) := by
  let extended := h ++ [e]
  have hlen : h.length + 1 = extended.length := by simp [extended]
  let factor (s : Fin extended.length) :=
    I.kernel x i t (extended.take s) (I.G.opp i (extended.get s))
  change (∏ s, factor s) = _
  rw [← Fintype.prod_equiv (finCongr hlen) (fun s => factor (finCongr hlen s)) factor
    (fun _ => rfl), Fin.prod_univ_castSucc]
  congr 1
  · unfold Instance.lik
    apply Finset.prod_congr rfl
    intro s _
    have hs : (s : ℕ) < h.length := s.isLt
    simp [factor, extended, finCongr_apply, List.take_append_of_le_length hs.le,
      List.get_eq_getElem, List.getElem_append_left hs]
  · simp [factor, extended, finCongr_apply, List.get_eq_getElem, List.getElem_append_right]

private theorem opp_join (a : I.G.Act i) (b : I.G.OppAction i) :
    I.G.opp i (I.G.join i a b) = b := by
  funext j
  simp [Game.opp, Game.join, j.property]

private theorem weighted_lik_nonneg (valid : I.Valid) (t : ℕ) :
    0 ≤ (I.w i t : ℝ) * I.lik x i t h :=
  mul_nonneg (by exact_mod_cast valid.w_nonneg i t) (lik_nonneg x i h t)

private theorem evidence_hasSum (valid : I.Valid) :
    HasSum (fun t => (I.w i t : ℝ) * I.lik x i t h) (I.Z x i h) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (weighted_lik_nonneg x i h valid) (fun t => ?_)
    (valid.w_sum i).summable
  exact mul_le_of_le_one_right (by exact_mod_cast valid.w_nonneg i t) (lik_le_one x i h t)

private theorem evidence_lower (valid : I.Valid) (t : ℕ) (floor : (1 / 16 : ℚ) ≤ I.w i t) :
    (1 / 16 : ℝ) * I.lik x i t h ≤ I.Z x i h := by
  have hfloor : (1 / 16 : ℝ) ≤ (I.w i t : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr floor
  exact (mul_le_mul_of_nonneg_right hfloor (lik_nonneg x i h t)).trans
    ((evidence_hasSum x i h valid).summable.le_tsum t
      (fun s _ => weighted_lik_nonneg x i h valid s))

private theorem noise_bound : SEvidenceNoiseBoundStatement := by
  intro I valid x i h
  rw [← lik_noise x i h]
  exact evidence_lower x i h valid 1 (valid.floor_noise i)

private theorem peer_bound : SEvidencePeerBoundStatement := by
  intro I valid x i h
  exact evidence_lower x i h valid 0 (valid.floor_peer i)

private theorem evidence_pos (valid : I.Valid) : 0 < I.Z x i h :=
  lt_of_lt_of_le
    (mul_pos (by norm_num) (pow_pos (inv_pos.mpr (opp_card_pos I.G i)) _))
    (noise_bound I valid x i h)

private theorem posterior_distribution : SPosteriorStatement := by
  intro I valid x i h
  have hz := evidence_pos x i h valid
  have hn (t : ℕ) : 0 ≤ I.posterior x i h t :=
    div_nonneg (weighted_lik_nonneg x i h valid t) hz.le
  have hs : HasSum (fun t => I.posterior x i h t) 1 := by
    simpa only [Instance.posterior, div_self hz.ne'] using
      (evidence_hasSum x i h valid).div_const (I.Z x i h)
  have hterm (b : I.G.OppAction i) (t : ℕ) :
      0 ≤ I.posterior x i h t * I.kernel x i t h b :=
    mul_nonneg (hn t) ((kernel_distribution I x i t h).1 b)
  refine ⟨hn, hs, fun b => tsum_nonneg (hterm b), ?_⟩
  have hsum (b : I.G.OppAction i) :
      Summable (fun t => I.posterior x i h t * I.kernel x i t h b) :=
    Summable.of_nonneg_of_le (hterm b)
      (fun t => mul_le_of_le_one_right (hn t) (kernel_le_one x i h t b)) hs.summable
  unfold Instance.pred
  rw [← Summable.tsum_finsetSum (fun b _ => hsum b)]
  simpa only [← Finset.mul_sum, (kernel_distribution I x i _ h).2, mul_one] using hs.tsum_eq

private theorem intervention : SInterventionStatement := by
  intro I valid x i h a b
  have hz := (evidence_pos x i h valid).ne'
  unfold Instance.Z Instance.pred
  rw [← tsum_mul_left]
  apply tsum_congr
  intro t
  rw [lik_append, opp_join]
  change (I.w i t : ℝ) * (I.lik x i t h * I.kernel x i t h b) =
    I.Z x i h * (((I.w i t : ℝ) * I.lik x i t h / I.Z x i h) * I.kernel x i t h b)
  field_simp

end Proof

theorem main_result : SpineStatement :=
  ⟨Proof.noise_bound, Proof.peer_bound, Proof.kernel_distribution,
    Proof.posterior_distribution, Proof.intervention⟩

end P4.BayesSpine
