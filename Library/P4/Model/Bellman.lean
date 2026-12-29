import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value


namespace P4.Bellman

/-!
# Bellman — Bellman optimality, the one-step residual conversion and the forcing lemma

`SResidualStatement` is the frozen target of row S.17.  The other conjuncts are the Bellman
equation it rests on and the consequences that every lower-bound argument of the program uses:
the gap dominates policy-weighted action-value gaps, optimal values of matching pennies lie in
`[1/2, 1]`, the forcing inequality F1 (every `ε`-solution, every history), the exact Bayes step of
the posterior, and the relay step with its constants.  None of them needs existence of solutions.
-/

open P4

/-- Expected stage reward of own action `a` at `h` under the posterior predictive. -/
noncomputable def stageR (I : Instance) (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (a : I.G.Act i) : ℝ :=
  ∑ b, I.pred x i h b * (I.G.u i (I.G.join i a b) : ℝ)

/-- Bellman equation: the optimal value at `h` is the largest optimal one-step action value. -/
def BellmanEquationStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History),
    I.Vstar x i h = (((⨆ a, I.Qstar x i h a : ℝ)) : EReal)

/-- The deviation gap dominates the policy-weighted action-value gaps towards any action `a`. -/
def GapLowerBoundStatement : Prop :=
  ∀ (I : Instance), I.Valid →
    ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (a : I.G.Act i),
      ((∑ a', (x i).prob h a' * (I.Qstar x i h a - I.Qstar x i h a') : ℝ) : EReal) ≤ I.d x i h

/-- In matching pennies (any discount) every optimal value lies in `[1/2, 1]`. -/
def MPValueBoundsStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ δ : ℚ, I.G.IsMatchingPennies δ →
    ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History),
      (((1 / 2 : ℝ)) : EReal) ≤ I.Vstar x i h ∧ I.Vstar x i h ≤ ((1 : ℝ) : EReal)

/-- Forcing lemma F1: in every `ε`-solution of a matching-pennies instance, at **every** history,
the probability of an action `a'` times the stage advantage of the other action `a`, less the
continuation slack `δ/2`, is at most `ε`. -/
def ForcingStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ δ : ℚ, I.G.IsMatchingPennies δ →
    ∀ (ε : ℚ), 0 ≤ ε → ∀ x ∈ I.Sol ε,
      ∀ (i : I.G.Player) (h : I.G.History) (a a' : I.G.Act i), a ≠ a' →
        (x i).prob h a' * ((1 - (δ : ℝ)) * (stageR I x i h a - stageR I x i h a') - (δ : ℝ) / 2)
          ≤ (ε : ℝ)

/-- Exact Bayes step: after one more joint action `a`, the posterior of every type `t` times the
predictive probability of the observed opponents' action equals the old posterior times the
type's kernel.  (Own actions contribute no factor.) -/
def PosteriorStepStatement : Prop :=
  ∀ (I : Instance), I.Valid →
    ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (a : I.G.JointAction) (t : ℕ),
      I.posterior x i (h ++ [a]) t * I.pred x i h (I.G.opp i a)
        = I.posterior x i h t * I.kernel x i t h (I.G.opp i a)

/-- Relay step: matching pennies at `δ = 1/2` with prior `(1/8, 1/8, 3/4)`.  At a history of
length `≥ 2` at which the tree type has likelihood `1` and predicts the opponents' action `b` with
probability `≥ 1505/1536`, every `ε`-solution with `ε ≤ 1/128` plays the action that loses against
`b` with probability at most `1/10`. -/
def RelayStepStatement : Prop :=
  ∀ (I : Instance), I.Valid → I.G.IsMatchingPennies (1 / 2) →
    (∀ i, I.w i 0 = 1 / 8) → (∀ i, I.w i 1 = 1 / 8) → (∀ i, I.w i 2 = 3 / 4) →
    (∀ i t, I.w i (t + 3) = 0) →
    ∀ (ε : ℚ), 0 ≤ ε → ε ≤ eTol → ∀ x ∈ I.Sol ε,
      ∀ (i : I.G.Player) (h : I.G.History) (b : I.G.OppAction i) (a : I.G.Act i),
        2 ≤ h.length →
        I.lik x i 2 h = 1 →
        ((1505 : ℝ) / 1536) ≤ I.kernel x i 2 h b →
        I.G.u i (I.G.join i a b) = 1 →
        ∀ a', a' ≠ a → (x i).prob h a' ≤ 1 / 10

/-- S.17 (exactly as frozen in `P4.Targets`) ∧ the Bellman equation ∧ the forcing package. -/
def BellmanStatement : Prop :=
  SResidualStatement ∧ BellmanEquationStatement ∧ GapLowerBoundStatement ∧
  MPValueBoundsStatement ∧ ForcingStatement ∧ PosteriorStepStatement ∧ RelayStepStatement

namespace Proof

open scoped Topology
open Filter

variable {I : Instance} {x : Profile I.G} {i : I.G.Player}

private theorem pred_dist (hv : I.Valid) (h : I.G.History) :
    (∀ b, 0 ≤ I.pred x i h b) ∧ ∑ b, I.pred x i h b = 1 :=
  (P4.BayesSpine.main_result.2.2.2.1 I hv x i h).2.2

private theorem delta_nonneg : 0 ≤ (I.G.δ : ℝ) := by exact_mod_cast I.G.δ_nonneg
private theorem delta_lt : (I.G.δ : ℝ) < 1 := by exact_mod_cast I.G.δ_lt_one

private theorem value_real (hv : I.Valid) (ρ : Strategy I.G i) (h : I.G.History) :
    I.V x i ρ h = ((I.V x i ρ h).toReal : EReal) ∧
    0 ≤ (I.V x i ρ h).toReal ∧ (I.V x i ρ h).toReal ≤ 1 ∧
    ∀ n, I.VN x i ρ n h ≤ (I.V x i ρ h).toReal ∧
      (I.V x i ρ h).toReal - I.VN x i ρ n h ≤ (I.G.δ : ℝ)^n := by
  obtain ⟨v, e, h0, h1, ht⟩ := P4.Value.main_result.1 I hv x i ρ h
  simpa only [e, EReal.toReal_coe] using
    (show (v : EReal) = (v : EReal) ∧ 0 ≤ v ∧ v ≤ 1 ∧
      ∀ n, I.VN x i ρ n h ≤ v ∧ v - I.VN x i ρ n h ≤ (I.G.δ : ℝ)^n from
      ⟨rfl, h0, h1, fun n => (ht n).2⟩)

private theorem value_le_star (ρ : Strategy I.G i) (h : I.G.History) :
    I.V x i ρ h ≤ I.Vstar x i h := le_iSup (fun τ => I.V x i τ h) ρ

private theorem star_real (hv : I.Valid) (h : I.G.History) :
    I.Vstar x i h = ((I.Vstar x i h).toReal : EReal) ∧
    0 ≤ (I.Vstar x i h).toReal ∧ (I.Vstar x i h).toReal ≤ 1 := by
  have hlo : ((0 : ℝ) : EReal) ≤ I.Vstar x i h := by
    refine le_trans ?_ (value_le_star (x i) h)
    rw [(value_real (x := x) hv (x i) h).1, EReal.coe_le_coe_iff]
    exact (value_real (x := x) hv (x i) h).2.1
  have hhi : I.Vstar x i h ≤ ((1 : ℝ) : EReal) := by
    refine iSup_le fun ρ => ?_
    rw [(value_real (x := x) hv ρ h).1, EReal.coe_le_coe_iff]
    exact (value_real (x := x) hv ρ h).2.2.1
  have he := (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top 1) hhi)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hlo)).symm
  exact ⟨he, EReal.coe_le_coe_iff.mp (he ▸ hlo), EReal.coe_le_coe_iff.mp (he ▸ hhi)⟩

private theorem real_le_star (hv : I.Valid) (ρ : Strategy I.G i) (h : I.G.History) :
    (I.V x i ρ h).toReal ≤ (I.Vstar x i h).toReal := by
  have hh := value_le_star (x := x) ρ h
  rwa [(value_real (x := x) hv ρ h).1, (star_real hv h).1, EReal.coe_le_coe_iff] at hh

private theorem gap_real (hv : I.Valid) (h : I.G.History) :
    I.d x i h = (((I.Vstar x i h).toReal - (I.V x i (x i) h).toReal : ℝ) : EReal) := by
  rw [Instance.d, (star_real hv h).1, (value_real (x := x) hv (x i) h).1]
  simp [EReal.coe_sub]

private theorem discount_limit :
    Tendsto (fun n : ℕ => (I.G.δ : ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one delta_nonneg delta_lt

private theorem truncation_limit (hv : I.Valid) (ρ : Strategy I.G i) (h : I.G.History) :
    Tendsto (fun n => I.VN x i ρ n h) atTop (𝓝 (I.V x i ρ h).toReal) := by
  have he := (value_real (x := x) hv ρ h).2.2.2
  have hlo : Tendsto (fun n : ℕ => (I.V x i ρ h).toReal - (I.G.δ : ℝ)^n) atTop
      (𝓝 (I.V x i ρ h).toReal) := by
    simpa using tendsto_const_nhds.sub (discount_limit (I := I))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n => sub_le_comm.mp (he n).2) (fun n => (he n).1)

private noncomputable def backup (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (f : I.G.History → ℝ) (a : I.G.Act i) : ℝ :=
  ∑ b, I.pred x i h b * ((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ) +
    (I.G.δ : ℝ) * f (h ++ [I.G.join i a b]))

private noncomputable def ownMean (ρ : Strategy I.G i) (h : I.G.History)
    (f : I.G.Act i → ℝ) : ℝ := ∑ a, ρ.prob h a * f a

private theorem ownMean_mono (ρ : Strategy I.G i) (h : I.G.History)
    {f g : I.G.Act i → ℝ} (hf : ∀ a, f a ≤ g a) : ownMean ρ h f ≤ ownMean ρ h g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) (ρ.nonneg h a)

private theorem ownMean_const (ρ : Strategy I.G i) (h : I.G.History) (c : ℝ) :
    ownMean ρ h (fun _ => c) = c := by
  simp [ownMean, ← Finset.sum_mul, ρ.sum_one]

private theorem backup_mono (hv : I.Valid) (h : I.G.History) {f g : I.G.History → ℝ}
    (a : I.G.Act i) (hf : ∀ b : I.G.OppAction i, f (h ++ [I.G.join i a b]) ≤ g (h ++ [I.G.join i a b])) :
    backup x i h f a ≤ backup x i h g a :=
  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf b) (delta_nonneg (I := I))))
    ((pred_dist (x := x) hv h).1 b)

private theorem backup_sub (h : I.G.History) (f g : I.G.History → ℝ) (a : I.G.Act i) :
    backup x i h f a - backup x i h g a =
      (I.G.δ : ℝ) * ∑ b, I.pred x i h b *
        (f (h ++ [I.G.join i a b]) - g (h ++ [I.G.join i a b])) := by
  rw [backup, backup, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem value_step (hv : I.Valid) (ρ : Strategy I.G i) (h : I.G.History) :
    (I.V x i ρ h).toReal = ownMean ρ h (backup x i h (fun g => (I.V x i ρ g).toReal)) := by
  have hl := (tendsto_add_atTop_iff_nat 1).2 (truncation_limit (x := x) hv ρ h)
  refine tendsto_nhds_unique hl ?_
  simp only [Instance.VN, ownMean, backup]
  refine tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul ?_
  refine tendsto_finsetSum _ fun b _ => tendsto_const_nhds.mul (tendsto_const_nhds.add ?_)
  exact tendsto_const_nhds.mul (truncation_limit (x := x) hv ρ _)

private theorem opp_join (G : Game) (i : G.Player) (a : G.Act i) (b : G.OppAction i) :
    G.opp i (G.join i a b) = b := by
  funext j
  simp [Game.opp, Game.join, j.property]

private theorem join_own (G : Game) (i : G.Player) (a : G.Act i) (b : G.OppAction i) :
    G.join i a b i = a := by simp [Game.join]

private theorem value_local (ρ τ : Strategy I.G i) (h : I.G.History)
    (he : ∀ g, h <+: g → ρ.prob g = τ.prob g) : I.V x i ρ h = I.V x i τ h := by
  have htr (n : ℕ) (g : I.G.History) (hg : h <+: g) :
      I.VN x i ρ n g = I.VN x i τ n g := by
    induction n generalizing g with
    | zero => rfl
    | succ n ih =>
      simp only [Instance.VN, he g hg]
      congr 1
      funext a
      congr 1
      congr 1
      funext b
      rw [ih _ (hg.trans ⟨_, rfl⟩)]
  unfold Instance.V
  simp only [htr _ h (List.prefix_refl h)]

private theorem splice (h : I.G.History) (a : I.G.Act i)
    (ρ : I.G.OppAction i → Strategy I.G i) :
    ∃ τ : Strategy I.G i, (∀ a', τ.prob h a' = if a' = a then 1 else 0) ∧
      ∀ b, I.V x i τ (h ++ [I.G.join i a b]) = I.V x i (ρ b) (h ++ [I.G.join i a b]) := by
  classical
  let child (b : I.G.OppAction i) := h ++ [I.G.join i a b]
  let p (g : I.G.History) (a' : I.G.Act i) : ℝ :=
    if g = h then (if a' = a then 1 else 0)
    else if hg : ∃ b, child b <+: g then (ρ (Classical.choose hg)).prob g a'
    else (x i).prob g a'
  let τ : Strategy I.G i :=
    ⟨p, by
        intro g a'
        unfold p
        split
        · split <;> norm_num
        · split <;> apply Strategy.nonneg,
      by
        intro g
        by_cases hg : g = h
        · simp [p, hg]
        · by_cases hb : ∃ b, child b <+: g <;> simp [p, hg, hb, Strategy.sum_one]⟩
  refine ⟨τ, fun a' => by simp [τ, p], fun b => value_local (x := x) τ (ρ b) (child b) ?_⟩
  intro g hg
  have hlen := hg.length_le
  have hgh : g ≠ h := by
    intro e
    simp [e, child] at hlen
  have hb : ∃ b', child b' <+: g := ⟨b, hg⟩
  have eqchild : child (Classical.choose hb) = child b := by
    have e₁ := List.prefix_iff_eq_take.mp (Classical.choose_spec hb)
    have e₂ := List.prefix_iff_eq_take.mp hg
    exact e₁.trans (by simpa only [child, List.length_append, List.length_singleton] using e₂.symm)
  have eb : Classical.choose hb = b := by
    have ej : I.G.join i a (Classical.choose hb) = I.G.join i a b := by
      simpa [child] using eqchild
    simpa only [opp_join] using congrArg (I.G.opp i) ej
  funext a'
  simp [τ, p, hgh, hb, eb]

private theorem q_le_star (hv : I.Valid) (h : I.G.History) (a : I.G.Act i) :
    I.Qstar x i h a ≤ (I.Vstar x i h).toReal := by
  classical
  by_contra! hlt
  let e := (I.Qstar x i h a - (I.Vstar x i h).toReal) / 2
  have he : 0 < e := by dsimp [e]; linarith
  let child (b : I.G.OppAction i) := h ++ [I.G.join i a b]
  have hex (b : I.G.OppAction i) : ∃ ρ : Strategy I.G i,
      (I.Vstar x i (child b)).toReal - e < (I.V x i ρ (child b)).toReal := by
    by_contra! hh
    have hc : I.Vstar x i (child b) ≤ (((I.Vstar x i (child b)).toReal - e : ℝ) : EReal) := by
      refine iSup_le fun ρ => ?_
      rw [(value_real (x := x) hv ρ (child b)).1, EReal.coe_le_coe_iff]
      exact hh ρ
    conv at hc => lhs; rw [(star_real hv (child b)).1]
    rw [EReal.coe_le_coe_iff] at hc
    linarith
  choose ρ hρ using hex
  obtain ⟨τ, ht, hc⟩ := splice (x := x) h a ρ
  have hvτ := real_le_star (x := x) hv τ h
  rw [value_step (x := x) hv τ h] at hvτ
  simp only [ownMean, ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hvτ
  have hb := backup_mono (x := x) hv h (a := a)
    (f := fun g => (I.Vstar x i g).toReal - e) (g := fun g => (I.V x i τ g).toReal)
    (fun b => by change _ ≤ (I.V x i τ (child b)).toReal; rw [hc b]; exact (hρ b).le)
  have heq : backup x i h (fun g => (I.Vstar x i g).toReal) a -
      backup x i h (fun g => (I.Vstar x i g).toReal - e) a = (I.G.δ : ℝ) * e := by
    rw [backup_sub]
    simp only [sub_sub_cancel, ← Finset.sum_mul, (pred_dist (x := x) hv h).2, one_mul]
  change I.Qstar x i h a - _ = _ at heq
  have hde := mul_le_of_le_one_left he.le (delta_lt (I := I)).le
  dsimp [e] at heq hde
  linarith

private theorem value_le_mean_q (hv : I.Valid) (ρ : Strategy I.G i) (h : I.G.History) :
    (I.V x i ρ h).toReal ≤ ownMean ρ h (I.Qstar x i h) := by
  rw [value_step (x := x) hv ρ h]
  change ownMean ρ h _ ≤ ownMean ρ h (backup x i h (fun g => (I.Vstar x i g).toReal))
  exact ownMean_mono ρ h fun a => backup_mono (x := x) hv h a
    (fun b => real_le_star (x := x) hv ρ (h ++ [I.G.join i a b]))

private theorem bellman : BellmanEquationStatement := by
  intro I hv x i h
  let q := I.Qstar x i h
  have hne : Nonempty (I.G.Act i) := ⟨⟨0, by have := I.G.two_le_nA i; omega⟩⟩
  rw [(star_real hv h).1, EReal.coe_eq_coe_iff]
  apply le_antisymm
  · have hb : I.Vstar x i h ≤ ((⨆ a, q a : ℝ) : EReal) := by
      refine iSup_le fun ρ => ?_
      rw [(value_real (x := x) hv ρ h).1, EReal.coe_le_coe_iff]
      refine (value_le_mean_q (x := x) hv ρ h).trans ?_
      rw [← ownMean_const ρ h (⨆ a, q a)]
      exact ownMean_mono ρ h fun a => le_ciSup (Finite.bddAbove_range q) a
    rwa [(star_real hv h).1, EReal.coe_le_coe_iff] at hb
  · exact ciSup_le fun a => q_le_star (x := x) hv h a

private theorem gap_bound : GapLowerBoundStatement := by
  intro I hv x i h a
  rw [gap_real (x := x) hv h, EReal.coe_le_coe_iff]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (x i).sum_one, one_mul]
  exact sub_le_sub (q_le_star (x := x) hv h a) (value_le_mean_q (x := x) hv (x i) h)

private theorem residual_bound : SResidualStatement := by
  intro I hv x i h
  let s (g : I.G.History) := (I.Vstar x i g).toReal
  let v (g : I.G.History) := (I.V x i (x i) g).toReal
  let d (g : I.G.History) := s g - v g
  have hr (g : I.G.History) : I.residual x i g = s g - ownMean (x i) g (I.Qstar x i g) := by
    have e := bellman I hv x i g
    rw [(star_real hv g).1, EReal.coe_eq_coe_iff] at e
    unfold Instance.residual
    rw [← e]
    rfl
  constructor
  · rw [gap_real (x := x) hv h, EReal.coe_le_coe_iff, hr h]
    exact sub_le_sub_left (value_le_mean_q (x := x) hv (x i) h) _
  intro R hR
  let C := R / (1 - (I.G.δ : ℝ))
  have hC : R + (I.G.δ : ℝ) * C = C := by
    have hz : (1 - (I.G.δ : ℝ)) ≠ 0 := sub_ne_zero.mpr (ne_of_gt delta_lt)
    have hc : C * (1 - (I.G.δ : ℝ)) = R := (div_mul_cancel₀ _ hz)
    linarith
  have hc0 : 0 ≤ C := by
    apply div_nonneg _ (sub_nonneg.mpr (delta_lt (I := I)).le)
    refine le_trans ?_ (hR h (List.prefix_refl h))
    rw [hr h, sub_nonneg]
    rw [← ownMean_const (x i) h (s h)]
    exact ownMean_mono (x i) h (q_le_star (x := x) hv h)
  have he (g : I.G.History) :
      d g = I.residual x i g + ownMean (x i) g (fun a =>
        (I.G.δ : ℝ) * ∑ b, I.pred x i g b * d (g ++ [I.G.join i a b])) := by
    have hmean : ownMean (x i) g (I.Qstar x i g) - v g =
        ownMean (x i) g (fun a => (I.G.δ : ℝ) * ∑ b, I.pred x i g b * d (g ++ [I.G.join i a b])) := by
      dsimp only [v]
      rw [value_step (x := x) hv (x i) g]
      simp only [ownMean, ← Finset.sum_sub_distrib, ← mul_sub]
      exact Finset.sum_congr rfl fun a _ => congrArg ((x i).prob g a * ·) (backup_sub (x := x) (i := i) g s v a)
    rw [hr g, ← hmean]
    dsimp [d]
    ring
  have hiter (n : ℕ) (g : I.G.History) (hg : h <+: g) : d g ≤ C + (I.G.δ : ℝ)^n := by
    induction n generalizing g with
    | zero =>
      have h₁ := (star_real (x := x) (i := i) hv g).2.2
      have h₀ := (value_real (x := x) hv (x i) g).2.1
      simp only [d, s, v, pow_zero]
      linarith
    | succ n ih =>
      rw [he g]
      calc
        _ ≤ R + (I.G.δ : ℝ) * (C + (I.G.δ : ℝ)^n) := by
          refine add_le_add (hR g hg) ?_
          rw [← ownMean_const (x i) g ((I.G.δ : ℝ) * (C + (I.G.δ : ℝ)^n))]
          refine ownMean_mono (x i) g fun a => mul_le_mul_of_nonneg_left ?_ delta_nonneg
          calc
            _ ≤ ∑ b, I.pred x i g b * (C + (I.G.δ : ℝ)^n) :=
              Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left (ih _ (hg.trans ⟨_, rfl⟩)) ((pred_dist (x := x) hv g).1 b)
            _ = _ := by rw [← Finset.sum_mul, (pred_dist (x := x) hv g).2, one_mul]
        _ = _ := by rw [pow_succ', mul_add, ← add_assoc, hC]
  rw [gap_real (x := x) hv h, EReal.coe_le_coe_iff]
  have hl : Tendsto (fun n : ℕ => C + (I.G.δ : ℝ)^n) atTop (𝓝 C) := by
    simpa using tendsto_const_nhds.add (discount_limit (I := I))
  exact ge_of_tendsto' hl fun n => hiter n h (List.prefix_refl h)

private theorem two_actions {G : Game} {i : G.Player} (hn : G.nA i = 2)
    {a a' : G.Act i} (ha : a ≠ a') :
    (Finset.univ : Finset (G.Act i)) = {a, a'} := by
  classical
  ext c
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hneq : a.val ≠ a'.val := fun e => ha (Fin.ext e)
  have h₁ := a.isLt
  have h₂ := a'.isLt
  have h₃ := c.isLt
  by_cases e : c.val = a.val
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Fin.ext (by omega))

private theorem mp_opp_card {G : Game} {δ : ℚ} (hm : G.IsMatchingPennies δ)
    (i : G.Player) : Fintype.card (G.OppAction i) = 2 := by
  classical
  obtain ⟨hk, hn, _, _⟩ := hm
  have hc : Fintype.card (G.Opp i) = 1 := by
    calc
      Fintype.card (G.Opp i) = Fintype.card (Fin G.k) - 1 :=
        @Set.card_ne_eq (Fin G.k) inferInstance i (inferInstance : Fintype (G.Opp i))
      _ = 1 := by rw [Fintype.card_fin, hk]
  change Fintype.card ((j : G.Opp i) → Fin (G.nA j.1)) = 2
  rw [Fintype.card_pi]
  simp [hn, hc]

private theorem mp_complement {G : Game} {δ : ℚ} (hm : G.IsMatchingPennies δ)
    {i : G.Player} {a a' : G.Act i} (ha : a ≠ a') (b : G.OppAction i) :
    G.u i (G.join i a b) + G.u i (G.join i a' b) = 1 := by
  classical
  obtain ⟨hk, hn, _, hu⟩ := hm
  let j₀ : G.Player := ⟨0, by omega⟩
  let j₁ : G.Player := ⟨1, by omega⟩
  have h01 : j₀ ≠ j₁ := by intro e; have := congrArg Fin.val e; contradiction
  have hi : i = j₀ ∨ i = j₁ := by
    have h := i.isLt
    by_cases h0 : i.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (show i.val = 1 by omega))
  have flip (k : ℕ) (hk' : k < 2) :
      a.val = k ↔ a'.val ≠ k := by
    have hneq : a.val ≠ a'.val := fun e => ha (Fin.ext e)
    have h₁ := a.isLt
    have h₂ := a'.isLt
    have hni := hn i
    omega
  rcases hi with rfl | rfl
  · let c := b ⟨j₁, h01.symm⟩
    have hjoin (z : G.Act j₀) : G.join j₀ z b j₁ = c := by simp [Game.join, h01.symm, c]
    have hpay (z : G.Act j₀) :
        G.u j₀ (G.join j₀ z b) = if z.val = c.val then 1 else 0 := by
      have h := (hu (G.join j₀ z b)).1
      change G.u j₀ (G.join j₀ z b) =
        (if (G.join j₀ z b j₀).val = (G.join j₀ z b j₁).val then 1 else 0) at h
      simpa only [join_own, hjoin] using h
    have hc : c.val < 2 := by simpa [hn] using c.isLt
    by_cases e : a'.val = c.val <;> simp [hpay, flip _ hc, e]
  · let c := b ⟨j₀, h01⟩
    have hjoin (z : G.Act j₁) : G.join j₁ z b j₀ = c := by simp [Game.join, h01, c]
    have hpay (z : G.Act j₁) :
        G.u j₁ (G.join j₁ z b) = if z.val = c.val then 0 else 1 := by
      have h := (hu (G.join j₁ z b)).2
      change G.u j₁ (G.join j₁ z b) =
        (if (G.join j₁ z b j₀).val = (G.join j₁ z b j₁).val then 0 else 1) at h
      simpa only [join_own, hjoin, eq_comm (a := c.val)] using h
    have hc : c.val < 2 := by simpa [hn] using c.isLt
    by_cases e : a'.val = c.val <;> simp [hpay, flip _ hc, e]

private theorem stage_complement {δ : ℚ} (hv : I.Valid) (hm : I.G.IsMatchingPennies δ)
    (h : I.G.History) {a a' : I.G.Act i} (ha : a ≠ a') :
    stageR I x i h a + stageR I x i h a' = 1 := by
  unfold stageR
  rw [← Finset.sum_add_distrib, ← (pred_dist (x := x) hv h).2]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : (I.G.u i (I.G.join i a b) : ℝ) + (I.G.u i (I.G.join i a' b) : ℝ) = 1 := by
    exact_mod_cast mp_complement hm ha b
  rw [← mul_add, hb, mul_one]

private theorem mp_value : MPValueBoundsStatement := by
  intro I hv δ hm x i h
  classical
  have hn := hm.choose_spec.1 i
  let a₀ : I.G.Act i := ⟨0, by omega⟩
  let a₁ : I.G.Act i := ⟨1, by omega⟩
  have ha : a₀ ≠ a₁ := by intro e; have := congrArg Fin.val e; contradiction
  have hu := two_actions hn ha
  let ρ : Strategy I.G i := ⟨fun _ _ => 1/2, by intros; norm_num,
    by intro g; rw [hu, Finset.sum_insert (by simpa using ha), Finset.sum_singleton]; norm_num⟩
  have hstep (g : I.G.History) (a : I.G.Act i) (c : ℝ) :
      backup x i g (fun _ => c) a = (1 - (I.G.δ : ℝ)) * stageR I x i g a + (I.G.δ : ℝ) * c := by
    simp only [backup, stageR, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [← Finset.sum_mul, (pred_dist (x := x) hv g).2, one_mul]
  have htr (n : ℕ) (g : I.G.History) : (1 - (I.G.δ : ℝ)^n) / 2 ≤ I.VN x i ρ n g := by
    induction n generalizing g with
    | zero => simp [Instance.VN]
    | succ n ih =>
      let c := (1 - (I.G.δ : ℝ)^n) / 2
      change _ ≤ ownMean ρ g (backup x i g (I.VN x i ρ n))
      have hmono : ownMean ρ g (backup x i g (fun _ => c)) ≤
          ownMean ρ g (backup x i g (I.VN x i ρ n)) :=
        ownMean_mono ρ g fun a => backup_mono hv g a (fun b => ih _)
      refine le_trans ?_ hmono
      unfold ownMean
      rw [hu, Finset.sum_insert (by simpa using ha), Finset.sum_singleton, hstep, hstep]
      change _ ≤ (1/2 : ℝ) * _ + (1/2 : ℝ) * _
      have hs := stage_complement (x := x) hv hm g ha
      calc
        _ = (1 - (I.G.δ : ℝ)) * (stageR I x i g a₀ + stageR I x i g a₁) / 2 +
            (I.G.δ : ℝ) * c := by rw [hs, pow_succ']; dsimp [c]; ring
        _ ≤ (1/2 : ℝ) * ((1 - (I.G.δ : ℝ)) * stageR I x i g a₀ + (I.G.δ : ℝ) * c) +
            (1/2 : ℝ) * ((1 - (I.G.δ : ℝ)) * stageR I x i g a₁ + (I.G.δ : ℝ) * c) :=
          le_of_eq (by ring)
  have hl : Tendsto (fun n : ℕ => (1 - (I.G.δ : ℝ)^n) / 2) atTop (𝓝 (1/2 : ℝ)) := by
    simpa using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (discount_limit (I := I))).div_const (2 : ℝ)
  rw [(star_real hv h).1, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  refine ⟨le_trans ?_ (real_le_star (x := x) hv ρ h), (star_real hv h).2.2⟩
  exact le_of_tendsto_of_tendsto' hl (truncation_limit (x := x) hv ρ h) fun n => htr n h

private theorem forcing : ForcingStatement := by
  intro I hv δ hm ε _ x hx i h a a' ha
  classical
  have hd := hm.choose_spec.2.1
  have hu := two_actions (hm.choose_spec.1 i) ha
  have hg := gap_bound I hv x i h a
  have he := EReal.coe_le_coe_iff.mp (hg.trans (hx i h))
  rw [hu, Finset.sum_insert (by simpa using ha), Finset.sum_singleton, sub_self, mul_zero,
    zero_add] at he
  have hc (g : I.G.History) := mp_value I hv δ hm x i g
  have hlo (g : I.G.History) : (1/2 : ℝ) ≤ (I.Vstar x i g).toReal := by
    have hg := (hc g).1
    rwa [(star_real hv g).1, EReal.coe_le_coe_iff] at hg
  have hq : (1 - (δ : ℝ)) * (stageR I x i h a - stageR I x i h a') - (δ : ℝ) / 2
      ≤ I.Qstar x i h a - I.Qstar x i h a' := by
    have eq (z : I.G.Act i) : I.Qstar x i h z =
        (1 - (δ : ℝ)) * stageR I x i h z +
        (δ : ℝ) * ∑ b, I.pred x i h b * (I.Vstar x i (h ++ [I.G.join i z b])).toReal := by
      simp only [Instance.Qstar, stageR, hd, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq, eq]
    have hb (z : I.G.Act i) :
        (∑ b, I.pred x i h b * (I.Vstar x i (h ++ [I.G.join i z b])).toReal) ≥ 1/2 ∧
        (∑ b, I.pred x i h b * (I.Vstar x i (h ++ [I.G.join i z b])).toReal) ≤ 1 := by
      obtain ⟨hn, hs⟩ := pred_dist (x := x) (i := i) hv h
      constructor
      · calc
          _ = ∑ b, I.pred x i h b * (1/2 : ℝ) := by rw [← Finset.sum_mul, hs, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hlo _) (hn b)
      · calc
          _ ≤ ∑ b, I.pred x i h b * 1 := Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (star_real hv _).2.2 (hn b)
          _ = _ := by simp only [mul_one, hs]
    have hδ : 0 ≤ (δ : ℝ) := by rw [← hd]; exact delta_nonneg
    linarith [mul_le_mul_of_nonneg_left (hb a).1 hδ, mul_le_mul_of_nonneg_left (hb a').2 hδ]
  exact (mul_le_mul_of_nonneg_left hq ((x i).nonneg h a')).trans he

private theorem kernel_dist (x : Profile I.G) (i : I.G.Player) (t : ℕ) (h : I.G.History) :
    (∀ b, 0 ≤ I.kernel x i t h b) ∧ ∑ b, I.kernel x i t h b = 1 :=
  P4.BayesSpine.main_result.2.2.1 I x i t h

private theorem evidence_pos (hv : I.Valid) (h : I.G.History) : 0 < I.Z x i h := by
  have hcard : 0 < (Fintype.card (I.G.OppAction i) : ℝ) := by
    have : Nonempty (I.G.OppAction i) :=
      ⟨fun j => ⟨0, by have := I.G.two_le_nA j.1; omega⟩⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (I.G.OppAction i))
  exact lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos (inv_pos.mpr hcard) _))
    (P4.BayesSpine.main_result.1 I hv x i h)

private theorem lik_append (h : I.G.History) (t : ℕ) (e : I.G.JointAction) :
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

private theorem posterior_step : PosteriorStepStatement := by
  intro I hv x i h a t
  have ej : I.G.join i (a i) (I.G.opp i a) = a := by
    classical
    funext j
    by_cases hji : j = i
    · subst j
      exact join_own I.G i (a i) _
    · simp [Game.join, Game.opp, hji]
  have hz := P4.BayesSpine.main_result.2.2.2.2 I hv x i h (a i) (I.G.opp i a)
  rw [ej] at hz
  have hz₀ := (evidence_pos (x := x) (i := i) hv h).ne'
  have hz₁ := (evidence_pos (x := x) (i := i) hv (h ++ [a])).ne'
  have hp : I.pred x i h (I.G.opp i a) ≠ 0 := by
    intro e
    apply hz₁
    simp [hz, e]
  rw [Instance.posterior, Instance.posterior, lik_append, hz]
  field_simp

private theorem tsum_three (f : ℕ → ℝ) (hf : ∀ t, f (t + 3) = 0) :
    ∑' t, f t = f 0 + f 1 + f 2 := by
  rw [tsum_eq_sum (s := Finset.range 3) (fun t ht => ?_)]
  · norm_num [Finset.sum_range_succ]
  · have hle : 3 ≤ t := by simpa using ht
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hle
    rw [hn, Nat.add_comm, hf]

private theorem relay_step : RelayStepStatement := by
  intro I hv hm hw₀ hw₁ hw₂ hwt ε hε he x hx i h b a hlen htree hK hwin a' ha'
  have hk := mp_opp_card hm i
  have hnoise (g : I.G.History) (b' : I.G.OppAction i) :
      I.kernel x i 1 g b' = 1/2 := by norm_num [Instance.kernel, hk]
  have hlik : I.lik x i 1 h = (1/2 : ℝ)^h.length := by
    simp [Instance.lik, hnoise]
  have hy : I.lik x i 1 h ≤ 1/4 := by
    rw [hlik]
    calc
      _ ≤ (1/2 : ℝ)^2 := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hlen
        rw [hn, pow_add]
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num))
      _ = _ := by norm_num
  have hl₀n : 0 ≤ I.lik x i 0 h :=
    Finset.prod_nonneg fun s _ => (kernel_dist x i 0 (h.take s)).1 _
  have hl₀ : I.lik x i 0 h ≤ 1 := by
    apply Finset.prod_le_one₀
    · exact fun s _ => (kernel_dist x i 0 (h.take s)).1 _
    · intro s _
      obtain ⟨hn, hs⟩ := kernel_dist x i 0 (h.take s)
      rw [← hs]
      exact Finset.single_le_sum (fun b' _ => hn b') (Finset.mem_univ _)
  have hweights (t : ℕ) : (I.w i (t + 3) : ℝ) = 0 := by exact_mod_cast hwt i t
  have eZ : I.Z x i h = I.lik x i 0 h / 8 + I.lik x i 1 h / 8 + 3/4 := by
    unfold Instance.Z
    rw [tsum_three _ (fun t => by simp [hweights t])]
    push_cast [hw₀ i, hw₁ i, hw₂ i]
    rw [htree]
    ring
  have ep : I.pred x i h b * I.Z x i h =
      I.lik x i 0 h * I.kernel x i 0 h b / 8 + I.lik x i 1 h / 16 +
        3/4 * I.kernel x i 2 h b := by
    unfold Instance.pred
    rw [tsum_three _ (fun t => by simp [Instance.posterior, hweights t])]
    simp only [Instance.posterior, hw₀ i, hw₁ i, hw₂ i, htree, hnoise h b]
    push_cast
    field_simp [(evidence_pos (x := x) (i := i) hv h).ne']
    ring
  have hp : (53/64 : ℝ) ≤ I.pred x i h b := by
    apply le_of_mul_le_mul_right _ (evidence_pos (x := x) (i := i) hv h)
    rw [ep, eZ]
    linarith [mul_nonneg hl₀n ((kernel_dist x i 0 h).1 b)]
  have hs : I.pred x i h b ≤ stageR I x i h a := by
    unfold stageR
    have ht := Finset.single_le_sum
      (f := fun b' => I.pred x i h b' * (I.G.u i (I.G.join i a b') : ℝ))
      (fun b' _ => mul_nonneg ((pred_dist (x := x) hv h).1 b') (by exact_mod_cast I.G.u_nonneg i _))
      (Finset.mem_univ b)
    simpa [hwin] using ht
  have hcomp := stage_complement (x := x) hv hm h (Ne.symm ha')
  have hf := forcing I hv (1/2) hm ε hε x hx i h a a' ha'.symm
  have hb : (5/64 : ℝ) ≤
      (1 - ((1/2 : ℚ) : ℝ)) * (stageR I x i h a - stageR I x i h a') -
        ((1/2 : ℚ) : ℝ) / 2 := by norm_num; linarith
  have hεr : (ε : ℝ) ≤ (1/128 : ℝ) := by
    have hh : (ε : ℝ) ≤ ((1/128 : ℚ) : ℝ) := Rat.cast_le.mpr he
    push_cast at hh
    exact hh
  have hp' := (mul_le_mul_of_nonneg_left hb ((x i).nonneg h a')).trans hf
  linarith

end Proof

theorem main_result : BellmanStatement :=
  ⟨Proof.residual_bound, Proof.bellman, Proof.gap_bound, Proof.mp_value,
    Proof.forcing, Proof.posterior_step, Proof.relay_step⟩

end P4.Bellman
