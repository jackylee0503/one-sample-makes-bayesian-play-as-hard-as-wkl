import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value


namespace P4.Continuity

/-!
# Continuity — continuity of the Bayesian object in the profile: moduli, closedness, finite witnesses

Four frozen targets of `Library/P4/Targets.lean`, unchanged:

* `UPosteriorModulusStatement` (U.5): explicit modulus of posterior and predictive in the kernels;
* `UTypeTruncationStatement` (U.7 b): truncation of the type series at the supplied tail modulus;
* `ULimitClosedStatement` (U.9): `Sol` is closed under coordinatewise limits, tolerance included;
* `UFiniteViolationStatement` (U.4): a profile outside `Sol_ε` is excluded by an open condition
  on finitely many coordinates, with a rational margin.
-/

open P4

/-- U.5 ∧ U.7(b) ∧ U.9 ∧ U.4, each exactly as frozen in `P4.Targets`. -/
def UContStatement : Prop :=
  UPosteriorModulusStatement ∧ UTypeTruncationStatement ∧ ULimitClosedStatement ∧
  UFiniteViolationStatement

namespace PosteriorModulusProof

open scoped BigOperators

private lemma mul_difference (a b c d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    |a * b - c * d| ≤ a * |b - d| + |a - c| * d := by
  calc
    |a * b - c * d| = |a * (b - d) + (a - c) * d| := by
      congr 1
      ring
    _ ≤ _ := by
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hd] using
        abs_add_le (a * (b - d)) ((a - c) * d)

private lemma prod_difference {n : ℕ} (u v : Fin n → ℝ)
    (hu : ∀ s, 0 ≤ u s ∧ u s ≤ 1) (hv : ∀ s, 0 ≤ v s ∧ v s ≤ 1) :
    |(∏ s, u s) - ∏ s, v s| ≤ ∑ s, |u s - v s| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hv₀ : 0 ≤ ∏ s : Fin n, v s.succ :=
      Finset.prod_nonneg fun s _ => (hv s.succ).1
    have hv₁ : (∏ s : Fin n, v s.succ) ≤ 1 :=
      Finset.prod_le_one₀ (fun s _ => (hv s.succ).1) (fun s _ => (hv s.succ).2)
    calc
      _ ≤ u 0 * |(∏ s : Fin n, u s.succ) - ∏ s : Fin n, v s.succ| +
          |u 0 - v 0| * (∏ s : Fin n, v s.succ) :=
        mul_difference _ _ _ _ (hu 0).1 hv₀
      _ ≤ |(∏ s : Fin n, u s.succ) - ∏ s : Fin n, v s.succ| + |u 0 - v 0| :=
        add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hu 0).2)
          (mul_le_of_le_one_right (abs_nonneg _) hv₁)
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add_right (ih _ _ (fun s => hu s.succ) (fun s => hv s.succ)) _

private lemma abs_tsum_bound {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (h : ∀ t, |f t| ≤ g t) : |∑' t, f t| ≤ ∑' t, g t := by
  rw [abs_le]
  constructor
  · have hneg : ∀ t, -g t ≤ f t := fun t => (abs_le.mp (h t)).1
    simpa only [tsum_neg] using hg.neg.tsum_le_tsum hneg hf
  · exact hf.tsum_le_tsum (fun t => (abs_le.mp (h t)).2) hg

private lemma kernel_unit (I : Instance) (z : Profile I.G) (i : I.G.Player)
    (t : ℕ) (g : I.G.History) (b : I.G.OppAction i) :
    0 ≤ I.kernel z i t g b ∧ I.kernel z i t g b ≤ 1 := by
  obtain ⟨hn, hs⟩ := P4.BayesSpine.main_result.2.2.1 I z i t g
  refine ⟨hn b, ?_⟩
  rw [← hs]
  exact Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ b)

private lemma modulus : UPosteriorModulusStatement := by
  intro I valid x y i h η H
  let A : ℝ := Fintype.card (I.G.OppAction i)
  let C : ℝ := 16 * A ^ h.length
  let d : ℝ := (h.length : ℝ) * η
  let w (t : ℕ) : ℝ := I.w i t
  let p (z : Profile I.G) (t : ℕ) := I.posterior z i h t
  have oppNonempty : Nonempty (I.G.OppAction i) :=
    ⟨fun j => ⟨0, lt_of_lt_of_le Nat.zero_lt_two (I.G.two_le_nA j.1)⟩⟩
  have hA : 1 ≤ A := by
    dsimp [A]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero :
      1 ≤ Fintype.card (I.G.OppAction i))
  have hC : 1 ≤ C := by
    have hpow : 1 ≤ A ^ h.length := one_le_pow₀ hA
    dsimp [C]
    linarith
  have hη : 0 ≤ η := (abs_nonneg _).trans (H 0 0 (Nat.zero_le _) (Classical.choice oppNonempty))
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) hη
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hw (t : ℕ) : 0 ≤ w t := by
    dsimp [w]
    exact_mod_cast valid.w_nonneg i t
  have hwSum : HasSum w 1 := valid.w_sum i
  have hp (z) : (∀ t, 0 ≤ p z t) ∧ HasSum (p z) 1 :=
    let dist := P4.BayesSpine.main_result.2.2.2.1 I valid z i h
    ⟨dist.1, dist.2.1⟩
  -- The uniform-noise type supplies the same inverse-evidence bound for both profiles.
  have hfloor (z) : 1 / C ≤ I.Z z i h := by
    have noise := P4.BayesSpine.main_result.1 I valid z i h
    have hA₀ : A ≠ 0 := (zero_lt_one.trans_le hA).ne'
    convert noise using 1
    change 1 / (16 * A ^ h.length) = (1 / 16) * (A⁻¹) ^ h.length
    rw [inv_pow]
    field_simp
  have hZpos (z) : 0 < I.Z z i h :=
    (div_pos one_pos (zero_lt_one.trans_le hC)).trans_le (hfloor z)
  have hinv (z) : 1 / I.Z z i h ≤ C := by
    apply (div_le_iff₀ (hZpos z)).2
    simpa only [mul_comm] using (div_le_iff₀ (zero_lt_one.trans_le hC)).1 (hfloor z)
  have hlik (t : ℕ) : |I.lik x i t h - I.lik y i t h| ≤ d := by
    unfold Instance.lik
    refine (prod_difference _ _ (fun s => kernel_unit I x i t _ _)
      (fun s => kernel_unit I y i t _ _)).trans ?_
    calc
      _ ≤ ∑ _s : Fin h.length, η := Finset.sum_le_sum fun s _ => H t s s.isLt.le _
      _ = d := by simp [d, nsmul_eq_mul]
  have hweighted (z) : Summable (fun t => w t * I.lik z i t h) := by
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg (hw t) ?_)
      (fun t => mul_le_of_le_one_right (hw t) ?_) hwSum.summable
    · exact Finset.prod_nonneg fun s _ => (kernel_unit I z i t _ _).1
    · exact Finset.prod_le_one₀ (fun s _ => (kernel_unit I z i t _ _).1)
        (fun s _ => (kernel_unit I z i t _ _).2)
  have hZdiff : |I.Z x i h - I.Z y i h| ≤ d := by
    unfold Instance.Z
    change |(∑' t, w t * I.lik x i t h) - ∑' t, w t * I.lik y i t h| ≤ d
    rw [← (hweighted x).tsum_sub (hweighted y)]
    calc
      _ ≤ ∑' t, w t * d := by
        apply abs_tsum_bound ((hweighted x).sub (hweighted y)) (hwSum.summable.mul_right d)
        intro t
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw t)]
        exact mul_le_mul_of_nonneg_left (hlik t) (hw t)
      _ = d := by rw [tsum_mul_right, hwSum.tsum_eq, one_mul]
  -- Keep the weights in the posterior bound so it can also be summed over types.
  have hpost (t : ℕ) : |p x t - p y t| ≤ (w t + p y t) * (d * C) := by
    have identity : p x t - p y t =
        (w t * (I.lik x i t h - I.lik y i t h) + p y t * (I.Z y i h - I.Z x i h)) /
          I.Z x i h := by
      dsimp [p, w, Instance.posterior]
      field_simp [(hZpos x).ne', (hZpos y).ne']
      ring
    have hyx : |I.Z y i h - I.Z x i h| ≤ d := by rwa [abs_sub_comm]
    calc
      _ ≤ (w t * d + p y t * d) / I.Z x i h := by
        rw [identity, abs_div, abs_of_nonneg (hZpos x).le]
        apply div_le_div_of_nonneg_right _ (hZpos x).le
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hw t), abs_of_nonneg ((hp y).1 t)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hlik t) (hw t))
          (mul_le_mul_of_nonneg_left hyx ((hp y).1 t))
      _ = ((w t + p y t) * d) * (1 / I.Z x i h) := by ring
      _ ≤ ((w t + p y t) * d) * C :=
        mul_le_mul_of_nonneg_left (hinv x) (mul_nonneg (add_nonneg (hw t) ((hp y).1 t)) hd)
      _ = _ := by ring
  have hmodulus : η + 2 * (d * C) ≤
      16 * (2 * (h.length : ℝ) + 1) * A ^ h.length * η := by
    calc
      _ ≤ η * C + 2 * (d * C) := by
        exact add_le_add_left (by simpa using mul_le_mul_of_nonneg_left hC hη) _
      _ = _ := by dsimp [d, C]; ring
  change (∀ t, |p x t - p y t| ≤ _) ∧ _
  constructor
  · intro t
    have hw₁ : w t ≤ 1 := by
      rw [← hwSum.tsum_eq]
      exact hwSum.summable.le_tsum t (fun s _ => hw s)
    have hp₁ : p y t ≤ 1 := by
      rw [← (hp y).2.tsum_eq]
      exact (hp y).2.summable.le_tsum t (fun s _ => (hp y).1 s)
    calc
      _ ≤ (w t + p y t) * (d * C) := hpost t
      _ ≤ 2 * (d * C) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hd hC₀)
      _ ≤ η + 2 * (d * C) := le_add_of_nonneg_left hη
      _ ≤ _ := hmodulus
  · intro b
    let k (z : Profile I.G) (t : ℕ) := I.kernel z i t h b
    have hk (z) (t) : 0 ≤ k z t ∧ k z t ≤ 1 := kernel_unit I z i t h b
    have hkdiff (t) : |k x t - k y t| ≤ η := by
      simpa only [List.take_length] using H t h.length le_rfl b
    have hpred (z) : Summable (fun t => p z t * k z t) :=
      Summable.of_nonneg_of_le (fun t => mul_nonneg ((hp z).1 t) (hk z t).1)
        (fun t => mul_le_of_le_one_right ((hp z).1 t) (hk z t).2) (hp z).2.summable
    have hsum : Summable (fun t => p x t * η + (w t + p y t) * (d * C)) :=
      (((hp x).2.summable).mul_right η).add
        ((hwSum.summable.add (hp y).2.summable).mul_right (d * C))
    change |(∑' t, p x t * k x t) - ∑' t, p y t * k y t| ≤ _
    rw [← (hpred x).tsum_sub (hpred y)]
    calc
      _ ≤ ∑' t, (p x t * η + (w t + p y t) * (d * C)) := by
        apply abs_tsum_bound ((hpred x).sub (hpred y)) hsum
        intro t
        refine (mul_difference _ _ _ _ ((hp x).1 t) (hk y t).1).trans ?_
        exact add_le_add (mul_le_mul_of_nonneg_left (hkdiff t) ((hp x).1 t))
          ((mul_le_of_le_one_right (abs_nonneg _) (hk y t).2).trans (hpost t))
      _ = η + 2 * (d * C) := by
        rw [(((hp x).2.summable).mul_right η).tsum_add
          ((hwSum.summable.add (hp y).2.summable).mul_right (d * C))]
        rw [tsum_mul_right, tsum_mul_right, hwSum.summable.tsum_add (hp y).2.summable,
          (hp x).2.tsum_eq, hwSum.tsum_eq, (hp y).2.tsum_eq, one_mul]
        norm_num
      _ ≤ _ := hmodulus

end PosteriorModulusProof

lemma posterior_modulus : UPosteriorModulusStatement :=
  PosteriorModulusProof.modulus

namespace TypeTruncationProof

open scoped BigOperators

theorem truncation_bounds {f w : ℕ → ℝ} (hw : Summable w)
    (hf₀ : ∀ t, 0 ≤ f t) (hfw : ∀ t, f t ≤ w t) (m : ℕ) {bound : ℝ}
    (htail : (∑' t, w (t + m)) ≤ bound) :
    0 ≤ (∑' t, f t) - ∑ t ∈ Finset.range m, f t ∧
      (∑' t, f t) - ∑ t ∈ Finset.range m, f t ≤ bound := by
  have hf : Summable f := Summable.of_nonneg_of_le hf₀ hfw hw
  have hdiff : (∑' t, f t) - ∑ t ∈ Finset.range m, f t = ∑' t, f (t + m) := by
    rw [← hf.sum_add_tsum_nat_add m, add_sub_cancel_left]
  rw [hdiff]
  have hf_tail := (summable_nat_add_iff m).2 hf
  have hw_tail := (summable_nat_add_iff m).2 hw
  exact ⟨tsum_nonneg (fun t => hf₀ (t + m)),
    (hf_tail.tsum_le_tsum (fun t => hfw (t + m)) hw_tail).trans htail⟩

end TypeTruncationProof

open scoped BigOperators in
lemma type_truncation : UTypeTruncationStatement := by
  intro I hV x i h n
  have hkernel : SKernelStatement := P4.BayesSpine.main_result.2.2.1
  have kernel_le_one (t : ℕ) (g : I.G.History) (b : I.G.OppAction i) :
      I.kernel x i t g b ≤ 1 := by
    obtain ⟨hn, hs⟩ := hkernel I x i t g
    calc
      I.kernel x i t g b ≤ ∑ a, I.kernel x i t g a :=
        Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ b)
      _ = 1 := hs
  have weight_nonneg (t : ℕ) : 0 ≤ (I.w i t : ℝ) :=
    Rat.cast_nonneg.mpr (hV.w_nonneg i t)
  have weighted_lik_nonneg (t : ℕ) : 0 ≤ (I.w i t : ℝ) * I.lik x i t h :=
    mul_nonneg (weight_nonneg t)
      (Finset.prod_nonneg fun s _ => (hkernel I x i t (h.take s)).1 _)
  have weighted_lik_le (t : ℕ) : (I.w i t : ℝ) * I.lik x i t h ≤ (I.w i t : ℝ) :=
    mul_le_of_le_one_right (weight_nonneg t)
      (Finset.prod_le_one₀
        (fun s _ => (hkernel I x i t (h.take s)).1 _)
        (fun s _ => kernel_le_one t (h.take s) _))
  obtain ⟨evidence_nonneg, evidence_le⟩ :=
    TypeTruncationProof.truncation_bounds (hV.w_sum i).summable
      weighted_lik_nonneg weighted_lik_le (I.tailMod i n) (hV.tail i n)
  refine ⟨evidence_nonneg, evidence_le, ?_⟩
  intro b
  have card_pos : 0 < (Fintype.card (I.G.OppAction i) : ℝ) := by
    have : Nonempty (I.G.OppAction i) := ⟨b⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (I.G.OppAction i))
  have noise_lower : SEvidenceNoiseBoundStatement := P4.BayesSpine.main_result.1
  have evidence_pos : 0 < I.Z x i h :=
    lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos (inv_pos.mpr card_pos) _))
      (noise_lower I hV x i h)
  have pred_mul_evidence :
      I.pred x i h b * I.Z x i h =
        ∑' t, (I.w i t : ℝ) * I.lik x i t h * I.kernel x i t h b := by
    unfold Instance.pred Instance.posterior
    simp only [div_mul_eq_mul_div, tsum_div_const, div_mul_cancel₀ _ evidence_pos.ne']
  have weighted_kernel_nonneg (t : ℕ) :
      0 ≤ (I.w i t : ℝ) * I.lik x i t h * I.kernel x i t h b :=
    mul_nonneg (weighted_lik_nonneg t) ((hkernel I x i t h).1 b)
  have weighted_kernel_le (t : ℕ) :
      (I.w i t : ℝ) * I.lik x i t h * I.kernel x i t h b ≤ (I.w i t : ℝ) :=
    (mul_le_of_le_one_right (weighted_lik_nonneg t) (kernel_le_one t h b)).trans
      (weighted_lik_le t)
  obtain ⟨pred_nonneg, pred_le⟩ :=
    TypeTruncationProof.truncation_bounds (hV.w_sum i).summable
      weighted_kernel_nonneg weighted_kernel_le (I.tailMod i n) (hV.tail i n)
  rw [pred_mul_evidence, abs_of_nonneg pred_nonneg]
  exact pred_le

namespace LimitClosedProof

open Filter Topology
open scoped BigOperators

private def Converges {G : Game} (xs : ℕ → Profile G) (x : Profile G) : Prop :=
  ∀ (i : G.Player) (h : G.History) (a : G.Act i),
    Tendsto (fun n => (xs n i).prob h a) atTop (𝓝 ((x i).prob h a))

private theorem eval_tendsto {G : Game} {i : G.Player} {xs : ℕ → Profile G} {x : Profile G}
    (hx : Converges xs x) (t : DTree G i) (b : G.OppAction i) :
    Tendsto (fun n => t.eval (xs n) b) atTop (𝓝 (t.eval x b)) := by
  classical
  induction t with
  | leaf a => simpa only [DTree.eval] using tendsto_const_nhds
  | coin q hq lo hi hlo hhi =>
      exact (tendsto_const_nhds.mul hlo).add (tendsto_const_nhds.mul hhi)
  | sample j g kids ih =>
      exact tendsto_finsetSum _ fun a _ => (hx j g a).mul (ih a)

variable {I : Instance} {xs : ℕ → Profile I.G} {x : Profile I.G}

private theorem kernel_tendsto (hx : Converges xs x) (i : I.G.Player)
    (t : ℕ) (h : I.G.History) (b : I.G.OppAction i) :
    Tendsto (fun n => I.kernel (xs n) i t h b) atTop (𝓝 (I.kernel x i t h b)) := by
  match t with
  | 0 => exact tendsto_finsetProd _ fun j _ => hx j.1 h (b j)
  | 1 => exact tendsto_const_nhds
  | t + 2 => exact eval_tendsto hx (I.tree i t h) b

private theorem evidence_tendsto (valid : I.Valid) (hx : Converges xs x)
    (i : I.G.Player) (h : I.G.History) :
    Tendsto (fun n => I.Z (xs n) i h) atTop (𝓝 (I.Z x i h)) := by
  have distribution : SKernelStatement := P4.BayesSpine.main_result.2.2.1
  unfold Instance.Z
  apply tendsto_tsum_of_dominated_convergence (valid.w_sum i).summable
  · intro t
    exact tendsto_const_nhds.mul
      (tendsto_finsetProd _ fun s _ => kernel_tendsto hx i t (h.take s) (I.G.opp i (h.get s)))
  · exact Eventually.of_forall fun n t => by
      have hw : 0 ≤ (I.w i t : ℝ) := Rat.cast_nonneg.mpr (valid.w_nonneg i t)
      have hk (s : Fin h.length) :=
        distribution I (xs n) i t (h.take s)
      have hnonneg : 0 ≤ I.lik (xs n) i t h :=
        Finset.prod_nonneg fun s _ => (hk s).1 _
      have hle : I.lik (xs n) i t h ≤ 1 := by
        refine Finset.prod_le_one₀ (fun s _ => (hk s).1 _) fun s _ => ?_
        rw [← (hk s).2]
        exact Finset.single_le_sum (fun b _ => (hk s).1 b) (Finset.mem_univ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw hnonneg)]
      exact mul_le_of_le_one_right hw hle

private theorem predictive_tendsto (valid : I.Valid) (hx : Converges xs x)
    (i : I.G.Player) (h : I.G.History) (b : I.G.OppAction i) :
    Tendsto (fun n => I.pred (xs n) i h b) atTop (𝓝 (I.pred x i h b)) := by
  let a : I.G.Act i := ⟨0, lt_of_lt_of_le Nat.zero_lt_two (I.G.two_le_nA i)⟩
  have noise_lower : SEvidenceNoiseBoundStatement := P4.BayesSpine.main_result.1
  have intervention : SInterventionStatement := P4.BayesSpine.main_result.2.2.2.2
  have : Nonempty (I.G.OppAction i) := ⟨b⟩
  have hc : 0 < (Fintype.card (I.G.OppAction i) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (I.G.OppAction i))
  have hz (y : Profile I.G) : 0 < I.Z y i h :=
    (mul_pos (by norm_num) (pow_pos (inv_pos.mpr hc) _)).trans_le (noise_lower I valid y i h)
  have hp (y : Profile I.G) :
      I.Z y i (h ++ [I.G.join i a b]) / I.Z y i h = I.pred y i h b := by
    rw [intervention I valid y i h a b, mul_comm, mul_div_cancel_right₀ _ (hz y).ne']
  simpa only [Pi.div_def, hp] using
    (evidence_tendsto valid hx i (h ++ [I.G.join i a b])).div
      (evidence_tendsto valid hx i h) (hz x).ne'

private theorem truncation_tendsto (valid : I.Valid) (hx : Converges xs x) (i : I.G.Player)
    {ρs : ℕ → Strategy I.G i} {ρ : Strategy I.G i}
    (hρ : ∀ h a, Tendsto (fun n => (ρs n).prob h a) atTop (𝓝 (ρ.prob h a)))
    (N : ℕ) (h : I.G.History) :
    Tendsto (fun n => I.VN (xs n) i (ρs n) N h) atTop (𝓝 (I.VN x i ρ N h)) := by
  induction N generalizing h with
  | zero => exact tendsto_const_nhds
  | succ N ih =>
      simp only [Instance.VN]
      refine tendsto_finsetSum _ fun a _ => (hρ h a).mul ?_
      refine tendsto_finsetSum _ fun b _ => (predictive_tendsto valid hx i h b).mul ?_
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul (ih _))

end LimitClosedProof

open Filter Topology LimitClosedProof in
lemma limit_closed : ULimitClosedStatement := by
  intro I valid ε εs xs x hsol hε hx i h
  have value : SValueStatement := P4.Value.main_result.1
  have gap : SGapStatement := P4.Value.main_result.2.1
  obtain ⟨v, hv, _, _, hvN⟩ := value I valid x i (x i) h
  apply ((gap I valid x i h).2 (ε : ℝ)).mpr
  intro ρ
  rw [Instance.V, hv, ← EReal.coe_add]
  refine iSup_le fun N => EReal.coe_le_coe_iff.mpr ?_
  -- Keep the deviation horizon fixed while passing to the profile limit.
  have hN := truncation_tendsto valid hx i (ρs := fun _ => ρ)
    (fun _ _ => tendsto_const_nhds) N h
  have bound (M : ℕ) : I.VN x i ρ N h ≤ v + (ε : ℝ) + (I.G.δ : ℝ) ^ M := by
    have hM := truncation_tendsto valid hx i (fun g a => hx i g a) M h
    have step (n : ℕ) : I.VN (xs n) i ρ N h ≤
        I.VN (xs n) i (xs n i) M h + (εs n : ℝ) + (I.G.δ : ℝ) ^ M := by
      obtain ⟨u, hu, _, _, huN⟩ := value I valid (xs n) i (xs n i) h
      have hdev := ((gap I valid (xs n) i h).2 (εs n : ℝ)).mp (hsol n i h) ρ
      rw [hu, ← EReal.coe_add] at hdev
      have hfin : (I.VN (xs n) i ρ N h : EReal) ≤ I.V (xs n) i ρ h :=
        le_iSup (fun k => (I.VN (xs n) i ρ k h : EReal)) N
      have := EReal.coe_le_coe_iff.mp (hfin.trans hdev)
      linarith [(huN M).2.2]
    have hlimit := le_of_tendsto_of_tendsto hN
      ((hM.add hε).add tendsto_const_nhds) (Eventually.of_forall step)
    linarith [(hvN M).2.1]
  have hδ₀ : 0 ≤ (I.G.δ : ℝ) := by exact_mod_cast I.G.δ_nonneg
  have hδ₁ : (I.G.δ : ℝ) < 1 := by exact_mod_cast I.G.δ_lt_one
  have htail := tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀ hδ₁
  have hbase : Tendsto (fun _ : ℕ => v + (ε : ℝ)) atTop (𝓝 (v + (ε : ℝ))) :=
    tendsto_const_nhds
  simpa only [add_zero] using ge_of_tendsto' (hbase.add htail) bound

lemma uniform_approx_continuous {X : Type} [TopologicalSpace X] {ι : Type} (g : ι → X → ℝ) (gN : ℕ → ι → X → ℝ) (hcont : ∀ N σ, Continuous (gN N σ)) (hunif : ∀ σ, ∀ κ > (0:ℝ), ∃ N, ∀ y, |g σ y - gN N σ y| ≤ κ) : ∀ σ, Continuous (g σ) := by
  intro σ
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  have hthird : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨N, hN⟩ := hunif σ (ε / 3) hthird
  have happ (y : X) : dist (g σ y) (gN N σ y) ≤ ε / 3 := by
    simpa only [Real.dist_eq] using hN y
  have hAt : ContinuousAt (gN N σ) x := (hcont N σ).continuousAt
  filter_upwards [Metric.continuousAt_iff'.mp hAt (ε / 3) hthird] with y hy
  calc
    dist (g σ y) (g σ x) ≤ dist (g σ y) (gN N σ y) + dist (gN N σ y) (g σ x) :=
      dist_triangle _ _ _
    _ ≤ dist (g σ y) (gN N σ y) +
        (dist (gN N σ y) (gN N σ x) + dist (gN N σ x) (g σ x)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by
      rw [dist_comm (gN N σ x) (g σ x)]
      linarith [happ y, happ x]

lemma lsc_iSup_ereal {X : Type} [TopologicalSpace X] {ι : Type} (g : ι → X → ℝ) (hg : ∀ σ, Continuous (g σ)) : LowerSemicontinuous (fun y => ⨆ σ, ((g σ y : ℝ) : EReal)) := by
  exact lowerSemicontinuous_iSup fun σ =>
    (continuous_coe_real_ereal.comp (hg σ)).lowerSemicontinuous

namespace FiniteViolationCoreProof

open scoped BigOperators
open Filter

private abbrev Coord (G : Game) := Σ j : G.Player, G.History × G.Act j

private def coord {G : Game} (x : Profile G) (c : Coord G) : ℝ :=
  (x c.1).prob c.2.1 c.2.2

local instance profileTopology (G : Game) : TopologicalSpace (Profile G) :=
  TopologicalSpace.induced (coord (G := G)) inferInstance

private lemma continuous_prob {G : Game} (j : G.Player) (h : G.History) (a : G.Act j) :
    Continuous (fun x : Profile G => (x j).prob h a) := by
  have hc : Continuous (coord (G := G)) := continuous_induced_dom
  exact (continuous_apply (⟨j, h, a⟩ : Coord G)).comp hc

private lemma continuous_tree {G : Game} {i : G.Player} (tree : DTree G i) (b : G.OppAction i) :
    Continuous (fun x : Profile G => tree.eval x b) := by
  classical
  induction tree with
  | leaf a =>
    simpa only [DTree.eval] using
      (continuous_const : Continuous (fun _ : Profile G => if b = a then (1 : ℝ) else 0))
  | coin q hq lo hi hlo hhi =>
    simp only [DTree.eval]
    exact (continuous_const.mul hlo).add (continuous_const.mul hhi)
  | sample j h kids ih =>
    simp only [DTree.eval]
    exact continuous_finsetSum _ (fun a _ => (continuous_prob j h a).mul (ih a))

private lemma continuous_kernel (I : Instance) (i : I.G.Player) (t : ℕ)
    (h : I.G.History) (b : I.G.OppAction i) :
    Continuous (fun x : Profile I.G => I.kernel x i t h b) := by
  match t with
  | 0 =>
    simp only [Instance.kernel]
    exact continuous_finsetProd _ (fun j _ => continuous_prob j.1 h (b j))
  | 1 => exact continuous_const
  | n + 2 => exact continuous_tree (I.tree i n h) b

private lemma continuous_evidence (I : Instance) (valid : I.Valid)
    (hT : UTypeTruncationStatement)
    (approx : ∀ {X : Type} [TopologicalSpace X] {ι : Type}
      (g : ι → X → ℝ) (gN : ℕ → ι → X → ℝ),
      (∀ N σ, Continuous (gN N σ)) →
      (∀ σ, ∀ κ > (0 : ℝ), ∃ N, ∀ y, |g σ y - gN N σ y| ≤ κ) →
      ∀ σ, Continuous (g σ))
    (i : I.G.Player) (h : I.G.History) :
    Continuous (fun x : Profile I.G => I.Z x i h) := by
  refine approx (fun (_ : Unit) x => I.Z x i h)
    (fun n _ x => ∑ t ∈ Finset.range (I.tailMod i n), (I.w i t : ℝ) * I.lik x i t h)
    ?_ ?_ ()
  · intro n u
    refine continuous_finsetSum _ fun t _ => continuous_const.mul ?_
    change Continuous (fun x : Profile I.G =>
      ∏ s : Fin h.length, I.kernel x i t (h.take s) (I.G.opp i (h.get s)))
    exact continuous_finsetProd Finset.univ fun (s : Fin h.length) _ =>
      continuous_kernel I i t (h.take s) (I.G.opp i (h.get s))
  · intro u κ hκ
    obtain ⟨n, hn⟩ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (by norm_num)).eventually_lt_const hκ).exists
    refine ⟨n, fun y => ?_⟩
    obtain ⟨hnonneg, htail, _⟩ := hT I valid y i h n
    exact (abs_of_nonneg hnonneg).trans_le (htail.trans hn.le)

private lemma continuous_predictive (I : Instance) (valid : I.Valid)
    (hZ : ∀ i h, Continuous (fun x : Profile I.G => I.Z x i h))
    (i : I.G.Player) (h : I.G.History) (b : I.G.OppAction i) :
    Continuous (fun x : Profile I.G => I.pred x i h b) := by
  have ha (j : I.G.Player) : 0 < I.G.nA j :=
    Nat.zero_lt_two.trans_le (I.G.two_le_nA j)
  let a : I.G.Act i := ⟨0, ha i⟩
  let : Nonempty (I.G.OppAction i) := ⟨fun j => ⟨0, ha j.1⟩⟩
  have hcard : 0 < (Fintype.card (I.G.OppAction i) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (I.G.OppAction i))
  have hz (x : Profile I.G) : I.Z x i h ≠ 0 :=
    (lt_of_lt_of_le (by positivity)
      (P4.BayesSpine.main_result.1 I valid x i h)).ne'
  have heq : (fun x : Profile I.G => I.pred x i h b) =
      fun x => I.Z x i (h ++ [I.G.join i a b]) / I.Z x i h := by
    funext x
    rw [P4.BayesSpine.main_result.2.2.2.2 I valid x i h a b, mul_comm]
    exact (mul_div_cancel_right₀ _ (hz x)).symm
  rw [heq]
  exact (hZ i _).div (hZ i h) hz

private lemma continuous_truncation (I : Instance)
    (hp : ∀ i h b, Continuous (fun x : Profile I.G => I.pred x i h b))
    (i : I.G.Player) (ρ : Profile I.G → Strategy I.G i)
    (hρ : ∀ h a, Continuous (fun x => (ρ x).prob h a))
    (n : ℕ) (h : I.G.History) :
    Continuous (fun x : Profile I.G => I.VN x i (ρ x) n h) := by
  induction n generalizing h with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [Instance.VN]
    refine continuous_finsetSum _ fun a _ => (hρ h a).mul ?_
    exact continuous_finsetSum _ fun b _ =>
      (hp i h b).mul (continuous_const.add (continuous_const.mul (ih _)))

private lemma value_tail (I : Instance) (valid : I.Valid) (x : Profile I.G)
    (i : I.G.Player) (ρ : Strategy I.G i) (h : I.G.History) (n : ℕ) :
    I.V x i ρ h = ((I.V x i ρ h).toReal : EReal) ∧
      0 ≤ (I.V x i ρ h).toReal - I.VN x i ρ n h ∧
      (I.V x i ρ h).toReal - I.VN x i ρ n h ≤ (I.G.δ : ℝ) ^ n := by
  obtain ⟨v, hv, _, _, htail⟩ := P4.Value.main_result.1 I valid x i ρ h
  obtain ⟨_, hle, herr⟩ := htail n
  simpa only [hv, EReal.toReal_coe, sub_nonneg] using
    (show (v : EReal) = (v : EReal) ∧ I.VN x i ρ n h ≤ v ∧
      v - I.VN x i ρ n h ≤ (I.G.δ : ℝ) ^ n from ⟨rfl, hle, herr⟩)

private lemma rational_radius {ι : Type} (F : Finset ι) (r : ι → ℝ)
    (hr : ∀ c, 0 < r c) : ∃ η : ℚ, 0 < η ∧ ∀ c ∈ F, (η : ℝ) < r c := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | insert c F _ ih =>
    obtain ⟨η, hη, hF⟩ := ih
    obtain ⟨q, hq, hmin⟩ := exists_rat_btwn
      (lt_min (hr c) (show (0 : ℝ) < (η : ℝ) by exact_mod_cast hη))
    refine ⟨q, by exact_mod_cast hq, fun d hd => ?_⟩
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hmin.trans_le (min_le_left _ _)
    · exact (hmin.trans_le (min_le_right _ _)).trans (hF d hd)

private lemma finite_coordinates {G : Game} {s : Set (Profile G)} {x : Profile G}
    (hs : s ∈ nhds x) :
    ∃ (η : ℚ) (F : Finset (Coord G)), 0 < η ∧ ∀ y : Profile G,
      (∀ c ∈ F, |coord y c - coord x c| ≤ (η : ℝ)) → y ∈ s := by
  classical
  obtain ⟨u, hu, hus⟩ := (mem_nhds_induced coord x s).mp hs
  rw [nhds_pi] at hu
  obtain ⟨F, t, ht, htu⟩ := Filter.mem_pi'.mp hu
  choose r hr hrt using fun c => Metric.mem_nhds_iff.mp (ht c)
  obtain ⟨η, hη, hF⟩ := rational_radius F r hr
  refine ⟨η, F, hη, fun y hy => hus (htu ?_)⟩
  intro c hc
  apply hrt c
  rw [Metric.mem_ball, Real.dist_eq]
  exact (hy c hc).trans_lt (hF c hc)

end FiniteViolationCoreProof

open FiniteViolationCoreProof in
lemma finite_violation_core (hT : UTypeTruncationStatement) (hA : ∀ {X : Type} [TopologicalSpace X] {ι : Type} (g : ι → X → ℝ) (gN : ℕ → ι → X → ℝ), (∀ N σ, Continuous (gN N σ)) → (∀ σ, ∀ κ > (0:ℝ), ∃ N, ∀ y, |g σ y - gN N σ y| ≤ κ) → ∀ σ, Continuous (g σ)) (hB : ∀ {X : Type} [TopologicalSpace X] {ι : Type} (g : ι → X → ℝ), (∀ σ, Continuous (g σ)) → LowerSemicontinuous (fun y => ⨆ σ, ((g σ y : ℝ) : EReal))) : UFiniteViolationStatement := by
  classical
  intro I valid ε _ x hx
  let := profileTopology I.G
  change ¬ (∀ i h, I.d x i h ≤ ((ε : ℝ) : EReal)) at hx
  obtain ⟨i, h, hbad⟩ : ∃ i h, ((ε : ℝ) : EReal) < I.d x i h := by
    simpa only [not_forall, not_le] using hx
  let gain (ρ : Strategy I.G i) (y : Profile I.G) : ℝ :=
    (I.V y i ρ h).toReal - (I.V y i (y i) h).toReal
  let gainN (n : ℕ) (ρ : Strategy I.G i) (y : Profile I.G) : ℝ :=
    I.VN y i ρ n h - I.VN y i (y i) n h
  have hp := continuous_predictive I valid (continuous_evidence I valid hT hA)
  have hc : ∀ ρ, Continuous (gain ρ) := by
    refine hA gain gainN ?_ ?_
    · intro n ρ
      exact (continuous_truncation I hp i (fun _ => ρ) (fun _ _ => continuous_const) n h).sub
        (continuous_truncation I hp i (fun y => y i) (continuous_prob i) n h)
    · intro ρ κ hκ
      have hδ₀ : 0 ≤ (I.G.δ : ℝ) := by exact_mod_cast I.G.δ_nonneg
      have hδ₁ : (I.G.δ : ℝ) < 1 := by exact_mod_cast I.G.δ_lt_one
      obtain ⟨n, hn⟩ :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀ hδ₁).eventually_lt_const hκ).exists
      refine ⟨n, fun y => ?_⟩
      obtain ⟨_, h₁, h₂⟩ := value_tail I valid y i ρ h n
      obtain ⟨_, h₃, h₄⟩ := value_tail I valid y i (y i) h n
      change |(I.V y i ρ h).toReal - (I.V y i (y i) h).toReal -
        (I.VN y i ρ n h - I.VN y i (y i) n h)| ≤ κ
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have violation (y : Profile I.G) :
      ((ε : ℝ) : EReal) < (⨆ ρ, (gain ρ y : EReal)) ↔ ((ε : ℝ) : EReal) < I.d y i h := by
    rw [← not_le, ← not_le]
    apply not_congr
    rw [iSup_le_iff, (P4.Value.main_result.2.1 I valid y i h).2 (ε : ℝ)]
    apply forall_congr'
    intro ρ
    rw [(value_tail I valid y i ρ h 0).1, (value_tail I valid y i (y i) h 0).1, ← EReal.coe_add]
    change ((gain ρ y : ℝ) : EReal) ≤ ((ε : ℝ) : EReal) ↔ _
    rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    dsimp only [gain]
    rw [sub_le_iff_le_add, add_comm]
  have hopen := (hB gain hc).isOpen_preimage ((ε : ℝ) : EReal)
  obtain ⟨η, F, hη, hF⟩ := finite_coordinates
    (hopen.mem_nhds (show x ∈ (fun y => ⨆ ρ, (gain ρ y : EReal)) ⁻¹' Set.Ioi _ from
      (violation x).mpr hbad))
  exact ⟨i, h, η, F, hη, fun y hy => (violation y).mp (hF y hy)⟩

lemma finite_violation_of_trunc (hT : UTypeTruncationStatement) : UFiniteViolationStatement :=
  by exact finite_violation_core hT (fun g gN h1 h2 => uniform_approx_continuous g gN h1 h2) (fun g hg => lsc_iSup_ereal g hg)

namespace TypeTruncationAvailProof

open scoped BigOperators

private lemma kernel_unit (I : Instance) (x : Profile I.G) (i : I.G.Player) (t : ℕ)
    (g : I.G.History) (b : I.G.OppAction i) :
    0 ≤ I.kernel x i t g b ∧ I.kernel x i t g b ≤ 1 := by
  obtain ⟨hn, hs⟩ := P4.BayesSpine.main_result.2.2.1 I x i t g
  refine ⟨hn b, ?_⟩
  rw [← hs]
  exact Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ b)

private lemma tail_bounds {f w : ℕ → ℝ} (hw : Summable w) (hf₀ : ∀ t, 0 ≤ f t)
    (hfw : ∀ t, f t ≤ w t) (M : ℕ) :
    0 ≤ (∑' t, f t) - ∑ t ∈ Finset.range M, f t ∧
    (∑' t, f t) - ∑ t ∈ Finset.range M, f t ≤ ∑' t, w (t + M) := by
  have hf := Summable.of_nonneg_of_le hf₀ hfw hw
  have htail : (∑' t, f t) - ∑ t ∈ Finset.range M, f t = ∑' t, f (t + M) := by
    rw [← hf.sum_add_tsum_nat_add M, add_sub_cancel_left]
  rw [htail]
  exact ⟨tsum_nonneg (fun t => hf₀ (t + M)),
    ((summable_nat_add_iff M).2 hf).tsum_le_tsum (fun t => hfw (t + M))
      ((summable_nat_add_iff M).2 hw)⟩

private lemma truncation : UTypeTruncationStatement := by
  intro I valid x i h n
  let w (t : ℕ) : ℝ := I.w i t
  let a (t : ℕ) : ℝ := w t * I.lik x i t h
  let M := I.tailMod i n
  have hw₀ (t : ℕ) : 0 ≤ w t := by
    dsimp [w]
    exact_mod_cast valid.w_nonneg i t
  have hw : Summable w := (valid.w_sum i).summable
  have hlik (t : ℕ) : 0 ≤ I.lik x i t h ∧ I.lik x i t h ≤ 1 := by
    have hb (s : Fin h.length) := kernel_unit I x i t (h.take s) (I.G.opp i (h.get s))
    exact ⟨Finset.prod_nonneg (fun s _ => (hb s).1),
      Finset.prod_le_one₀ (fun s _ => (hb s).1) (fun s _ => (hb s).2)⟩
  have ha₀ (t : ℕ) : 0 ≤ a t := mul_nonneg (hw₀ t) (hlik t).1
  have haw (t : ℕ) : a t ≤ w t := mul_le_of_le_one_right (hw₀ t) (hlik t).2
  obtain ⟨haLower, haUpper⟩ := tail_bounds hw ha₀ haw M
  refine ⟨haLower, haUpper.trans (valid.tail i n), ?_⟩
  intro b
  let c (t : ℕ) : ℝ := a t * I.kernel x i t h b
  have hc₀ (t : ℕ) : 0 ≤ c t := mul_nonneg (ha₀ t) (kernel_unit I x i t h b).1
  have hca (t : ℕ) : c t ≤ a t := mul_le_of_le_one_right (ha₀ t) (kernel_unit I x i t h b).2
  have hcw (t : ℕ) : c t ≤ w t := (hca t).trans (haw t)
  have hpred : I.pred x i h b * I.Z x i h = ∑' t, c t := by
    by_cases hz : I.Z x i h = 0
    · have ha := Summable.of_nonneg_of_le ha₀ haw hw
      have hc := Summable.of_nonneg_of_le hc₀ hca ha
      have hsum : (∑' t, c t) ≤ I.Z x i h := hc.tsum_le_tsum hca ha
      rw [hz, mul_zero]
      exact le_antisymm (tsum_nonneg hc₀) (hsum.trans_eq hz)
    · have hfactor : I.pred x i h b = (∑' t, c t) * (I.Z x i h)⁻¹ := by
        rw [← tsum_mul_right]
        apply tsum_congr
        intro t
        change (a t / I.Z x i h) * I.kernel x i t h b = c t * (I.Z x i h)⁻¹
        simp only [c, div_eq_mul_inv, mul_right_comm]
      rw [hfactor, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  obtain ⟨hcLower, hcUpper⟩ := tail_bounds hw hc₀ hcw M
  change |I.pred x i h b * I.Z x i h - ∑ t ∈ Finset.range M, c t| ≤ (1 / 2 : ℝ) ^ n
  rw [hpred, abs_of_nonneg hcLower]
  exact hcUpper.trans (valid.tail i n)

end TypeTruncationAvailProof

lemma type_truncation_avail : UTypeTruncationStatement :=
  TypeTruncationAvailProof.truncation

lemma finite_violation : UFiniteViolationStatement :=
  finite_violation_of_trunc type_truncation_avail

theorem main_result : UContStatement :=
  by
  unfold UContStatement
  exact ⟨posterior_modulus, type_truncation, limit_closed, finite_violation⟩

end P4.Continuity
