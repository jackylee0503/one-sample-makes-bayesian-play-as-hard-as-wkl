import Library.P4.Hard.ExactCells
import Library.P4.Upper.TreeReduction
import Library.P4.UniqueZeroInHilbertCubeIsComputable

/-!
# Without samples, every positive tolerance is computable

`RobustSelectionOnSampleFreeSliceIsComputable` proves this for the one tolerance `1/128`. Its proof never needs that number.
Below are the three theorems it rests on, word for word, with `1/128` replaced by `1/k` for any natural number `k > 0`
(a bonus of at most `1/k` for mixing), and from them the theorem for every rational tolerance `ε > 0`.
-/

namespace P4.SampleFreeSelectionIsComputableAtEveryTolerance

open P4

set_option linter.unusedSectionVars false

/-- The bonus for mixing is worth at most `1/k`. -/
class Bonus where
  k : ℕ
  pos : 0 < k

/-- `1/k`. -/
noncomputable def lam [Bonus] : ℝ := 1 / (Bonus.k : ℝ)

theorem lam_pos [Bonus] : 0 < lam := by
  have : (0 : ℝ) < Bonus.k := by exact_mod_cast Bonus.pos
  unfold lam; positivity

theorem lam_le_one [Bonus] : lam ≤ 1 := by
  have h : (1 : ℝ) ≤ Bonus.k := by exact_mod_cast Nat.succ_le_of_lt Bonus.pos
  unfold lam; rw [div_le_one (by linarith)]; exact h

namespace Exists

variable [Bonus]

/-- `x` with values `W` is an exact solution when player `i` gets the extra stage reward
`(1/k) * posterior(noise) * (1 - sum of squares of the own mixed action)`. -/
def Reg (I : Instance) (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ) : Prop :=
  ∀ (i : I.G.Player) (h : I.G.History),
    let κ : ℝ := lam * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1
    let Q : I.G.Act i → ℝ := P4.Existence.Proof.actionValue x i h (W i)
    0 ≤ W i h ∧ W i h ≤ 2 ∧
    W i h = ∑ a, (x i).prob h a * Q a + κ * (1 - ∑ a, (x i).prob h a ^ 2) ∧
    ∀ a, Q a - 2 * κ * (x i).prob h a ≤
      ∑ a', (x i).prob h a' * (Q a' - 2 * κ * (x i).prob h a')

namespace Aux_target

open P4.Existence.Proof Set Filter
open scoped Topology

noncomputable section

variable {I : Instance}

def coeff (x : Profile I.G) (i : I.G.Player) (h : I.G.History) : ℝ :=
  lam * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1

def bonus (x : Profile I.G) (i : I.G.Player) (h : I.G.History) : ℝ :=
  coeff x i h * (1 - ∑ a, (x i).prob h a ^ 2)

theorem coeff_bounds (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :
    0 ≤ coeff x i h ∧ coeff x i h ≤ lam * (1 - (I.G.δ : ℝ)) := by
  obtain ⟨hn, hs, _⟩ := P4.BayesSpine.main_result.2.2.2.1 I v x i h
  have hp : I.posterior x i h 1 ≤ 1 := hs.tsum_eq ▸ hs.summable.le_tsum 1 (fun t _ => hn t)
  have hd : 0 ≤ lam * (1 - (I.G.δ : ℝ)) :=
    mul_nonneg lam_pos.le (sub_nonneg.mpr (discount_lt_one I).le)
  exact ⟨mul_nonneg hd (hn 1), mul_le_of_le_one_right hd hp⟩

theorem bonus_bounds (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :
    0 ≤ bonus x i h ∧ bonus x i h ≤ lam * (1 - (I.G.δ : ℝ)) := by
  have hs : ∑ a, (x i).prob h a ^ 2 ≤ 1 := by
    calc
      _ ≤ ∑ a, (x i).prob h a := by
        refine Finset.sum_le_sum fun a _ => ?_
        have ha : (x i).prob h a ≤ 1 := by
          rw [← (x i).sum_one h]
          exact Finset.single_le_sum (fun b _ => (x i).nonneg h b) (Finset.mem_univ a)
        rw [sq]
        exact mul_le_of_le_one_right ((x i).nonneg h a) ha
      _ = 1 := (x i).sum_one h
  obtain ⟨hk, hu⟩ := coeff_bounds v x i h
  exact ⟨mul_nonneg hk (sub_nonneg.mpr hs),
    (mul_le_of_le_one_right hk (sub_le_self _ (Finset.sum_nonneg fun a _ => sq_nonneg _))).trans hu⟩

theorem continuous_coeff (v : I.Valid) (i : I.G.Player) (h : I.G.History) :
    Continuous (fun z : Coordinates I.G => coeff (profile z) i h) := by
  let w (z : Coordinates I.G) (t : ℕ) := (I.w i t : ℝ) * I.lik (profile z) i t h
  have hc (t : ℕ) : Continuous (fun z => w z t) :=
    continuous_const.mul (continuous_finsetProd (Finset.univ : Finset (Fin h.length)) fun s _ =>
      continuous_kernel i t (h.take s) (I.G.opp i (h.get s)))
  have hz : Continuous (fun z : Coordinates I.G => I.Z (profile z) i h) :=
    continuous_tsum hc (v.w_sum i).summable fun t z => by
      have hw : 0 ≤ (I.w i t : ℝ) := by exact_mod_cast v.w_nonneg i t
      obtain ⟨hl, hu⟩ := lik_bounds (profile z) i t h
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw hl)]
      exact mul_le_of_le_one_right hw hu
  let : Nonempty (I.G.OppAction i) := ⟨fun j => Classical.choice inferInstance⟩
  have hp : 0 < (Fintype.card (I.G.OppAction i) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (I.G.OppAction i))
  exact continuous_const.mul ((hc 1).div hz fun z =>
    ((mul_pos (by norm_num) (pow_pos (inv_pos.mpr hp) _)).trans_le
      (P4.BayesSpine.main_result.1 I v (profile z) i h)).ne')

def step (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (F : I.G.History → ℝ) :=
  average i (x i) h (actionValue x i h F) + bonus x i h

theorem avg_le (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (ρ : Strategy I.G i) {F H : I.G.History → ℝ} {r : ℝ} (hr : ∀ g, F g ≤ H g + r) :
    average i ρ h (actionValue x i h F) ≤
      average i ρ h (actionValue x i h H) + (I.G.δ : ℝ) * r := by
  rw [← average_add_const]
  exact average_mono i ρ h fun a => actionValue_le_add v x i h a hr

theorem step_le (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    {F H : I.G.History → ℝ} {r : ℝ} (hr : ∀ g, F g ≤ H g + r) :
    step x i h F ≤ step x i h H + (I.G.δ : ℝ) * r := by
  unfold step
  linarith only [avg_le v x i h (x i) hr]

def R (x : Profile I.G) (i : I.G.Player) : ℕ → I.G.History → ℝ
  | 0, _ => 0
  | n + 1, h => step x i h (R x i n)

theorem continuous_R (v : I.Valid) (i : I.G.Player) (n : ℕ) (h : I.G.History) :
    Continuous (fun z : Coordinates I.G => R (profile z) i n h) := by
  induction n generalizing h with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [R, step, average, actionValue, bonus, sq]
    exact (continuous_finsetSum _ fun a _ => (continuous_prob i h a).mul
      (continuous_finsetSum _ fun b _ => (continuous_pred v i h b).mul
        (continuous_const.add (continuous_const.mul (ih _))))).add
      ((continuous_coeff v i h).mul (continuous_const.sub
        (continuous_finsetSum (f := fun a (z : Coordinates I.G) => (profile z i).prob h a * (profile z i).prob h a) Finset.univ fun a _ => (continuous_prob i h a).mul (continuous_prob i h a))))

theorem step_bounds (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (F : I.G.History → ℝ) (hf : ∀ g, 0 ≤ F g ∧ F g ≤ 2) :
    0 ≤ step x i h F ∧ step x i h F ≤ 2 := by
  obtain ⟨hn, hs⟩ := (P4.BayesSpine.main_result.2.2.2.1 I v x i h).2.2
  obtain ⟨hb, hu⟩ := bonus_bounds v x i h
  have hd := discount_nonneg I
  have hd' := sub_nonneg.mpr (discount_lt_one I).le
  constructor
  · refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg ((x i).nonneg h a)
      (Finset.sum_nonneg fun b _ => mul_nonneg (hn b) (add_nonneg ?_ ?_))) hb
    · exact mul_nonneg hd' (by exact_mod_cast I.G.u_nonneg i (I.G.join i a b))
    · exact mul_nonneg hd (hf _).1
  · have ha : average i (x i) h (actionValue x i h F) ≤
        (1 - (I.G.δ : ℝ)) * 1 + (I.G.δ : ℝ) * 2 := by
      rw [← average_const i (x i) h ((1 - (I.G.δ : ℝ)) * 1 + (I.G.δ : ℝ) * 2)]
      refine average_mono i (x i) h fun a => ?_
      calc
        _ ≤ ∑ b, I.pred x i h b * ((1 - (I.G.δ : ℝ)) * 1 + (I.G.δ : ℝ) * 2) := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hn b)
          · exact mul_le_mul_of_nonneg_left (by exact_mod_cast I.G.u_le_one i (I.G.join i a b)) hd'
          · exact mul_le_mul_of_nonneg_left (hf _).2 hd
        _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
    unfold step
    have hl := mul_le_of_le_one_left hd' lam_le_one
    linarith

theorem R_bounds (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (n : ℕ) (h : I.G.History) :
    0 ≤ R x i n h ∧ R x i n h ≤ 2 := by
  induction n generalizing h with
  | zero => simp [R]
  | succ n ih => exact step_bounds v x i h _ ih

theorem R_tail (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (n m : ℕ) (h : I.G.History) :
    R x i m h ≤ R x i n h + 2 * (I.G.δ : ℝ) ^ n := by
  induction n generalizing m h with
  | zero => simpa [R] using (R_bounds v x i m h).2
  | succ n ih =>
    cases m with
    | zero =>
      rw [R]
      exact add_nonneg (R_bounds v x i _ h).1 (mul_nonneg (by norm_num) (pow_nonneg (discount_nonneg I) _))
    | succ m =>
      rw [R, R, pow_succ']
      convert step_le v x i h (ih m) using 1
      ring

def value (x : Profile I.G) (i : I.G.Player) (h : I.G.History) : ℝ :=
  ⨆ n, R x i n h

theorem R_approx (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (n : ℕ) (h : I.G.History) :
    R x i n h ≤ value x i h ∧ value x i h ≤ R x i n h + 2 * (I.G.δ : ℝ) ^ n := by
  exact ⟨le_ciSup (f := fun m => R x i m h) ⟨2, by
    rintro _ ⟨m, rfl⟩
    exact (R_bounds v x i m h).2⟩ n, ciSup_le fun m => R_tail v x i n m h⟩

theorem continuous_value (v : I.Valid) (i : I.G.Player) (h : I.G.History) :
    Continuous (fun z : Coordinates I.G => value (profile z) i h) := by
  apply TendstoUniformly.continuous (p := atTop) (F := fun n (z : Coordinates I.G) => R (profile z) i n h)
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [(tendsto_order.mp (discount_limit I)).2 (ε / 2) (by linarith)] with n hn z
    obtain ⟨hl, hu⟩ := R_approx v (profile z) i n h
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · exact (Eventually.of_forall fun n => continuous_R v i n h).frequently

theorem value_eq (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :
    value x i h = step x i h (value x i) := by
  apply le_antisymm
  · apply ciSup_le
    intro m
    cases m with
    | zero => exact (step_bounds v x i h _ fun g =>
        ⟨(R_approx v x i 0 g).1, ciSup_le fun n => (R_bounds v x i n g).2⟩).1
    | succ m =>
      have hl := step_le v x i h (r := 0) (F := R x i m) (H := value x i)
        (fun g => by simpa using (R_approx v x i m g).1)
      simpa [R] using hl
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using (((discount_limit I).const_mul 2).const_mul (I.G.δ : ℝ)).const_add (value x i h))
    exact Eventually.of_forall fun n =>
      (step_le v x i h (fun g => (R_approx v x i n g).2)).trans
        (add_le_add (R_approx v x i (n + 1) h).1 le_rfl)

def adjusted (z : Coordinates I.G) (i : I.G.Player) (h : I.G.History) (a : I.G.Act i) :=
  actionValue (profile z) i h (value (profile z) i) a -
    2 * coeff (profile z) i h * (profile z i).prob h a

theorem continuous_adjusted (v : I.Valid) (i : I.G.Player) (h : I.G.History) (a : I.G.Act i) :
    Continuous (fun z : Coordinates I.G => adjusted z i h a) := by
  unfold adjusted actionValue
  exact (continuous_finsetSum _ fun b _ => (continuous_pred v i h b).mul
    (continuous_const.add (continuous_const.mul (continuous_value v i _)))).sub
      ((continuous_const.mul (continuous_coeff v i h)).mul (continuous_prob i h a))

def constraint (I : Instance) (c : Block I.G) : Set (Coordinates I.G) :=
  {z | ∀ a, adjusted z c.1 c.2 a ≤ score (z c) (adjusted z c.1 c.2)}

theorem closed_constraint (v : I.Valid) (c : Block I.G) : IsClosed (constraint I c) := by
  have he : constraint I c = ⋂ a, {z : Coordinates I.G |
      adjusted z c.1 c.2 a ≤ score (z c) (adjusted z c.1 c.2)} := by
    ext z
    simp only [constraint, mem_iInter, mem_ofPred_eq]
  rw [he]
  refine isClosed_iInter fun a => isClosed_le (continuous_adjusted v _ _ _) ?_
  exact continuous_finsetSum _ fun j _ =>
    (continuous_prob c.1 c.2 j).mul (continuous_adjusted v _ _ _)

theorem finite_constraints (valid : I.Valid) (S : Finset (Block I.G)) :
    (⋂ c ∈ S, constraint I c).Nonempty := by
  classical
  let A := Σ c : ↥S, I.G.Act c.1.1
  let embed (y : Cube A) : Coordinates I.G := fun c =>
    if hc : c ∈ S then
      normalize (fun a => y.1 ⟨⟨c, hc⟩, a⟩) (fun a => y.2.1 ⟨⟨c, hc⟩, a⟩)
    else normalize (fun _ => 0) (fun _ => le_rfl)
  have he : Continuous embed := by
    apply continuous_pi
    intro c
    by_cases hc : c ∈ S
    · simp only [embed, dite_eq_left hc]
      exact continuous_normalize _ _ fun a =>
        (continuous_apply (⟨⟨c, hc⟩, a⟩ : A)).comp continuous_subtype_val
    · simpa only [embed, dite_eq_right hc] using
        (continuous_const : Continuous (fun _ : Cube A =>
          normalize (fun _ : I.G.Act c.1 => 0) (fun _ => le_rfl)))
  let next (y : Cube A) (c : ↥S) : Simplex (I.G.Act c.1.1) :=
    update (embed y c.1) (adjusted (embed y) c.1.1 c.1.2)
  have hnext (c : ↥S) : Continuous (fun y => next y c) :=
    continuous_update _ _ ((continuous_apply c.1).comp he) fun a =>
      (continuous_adjusted valid c.1.1 c.1.2 a).comp he
  let f (y : Cube A) : Cube A :=
    ⟨fun j => next y j.1 j.2,
      ⟨fun j => (simplex_bounds (next y j.1) j.2).1,
        fun j => (simplex_bounds (next y j.1) j.2).2⟩⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_pi fun j : A => (continuous_apply j.2).comp
      (continuous_subtype_val.comp (hnext j.1))
  obtain ⟨y, hy⟩ := cube_fixed f hf
  refine ⟨embed y, mem_iInter.mpr fun c => mem_iInter.mpr fun hc => ?_⟩
  have hfix : next y ⟨c, hc⟩ = embed y c := by
    have hraw (a : I.G.Act c.1) : y.1 (⟨⟨c, hc⟩, a⟩ : A) = next y ⟨c, hc⟩ a :=
      (congrArg (fun q : Cube A => q.1 ⟨⟨c, hc⟩, a⟩) hy).symm
    let block : Simplex (I.G.Act c.1) :=
      ⟨fun a => y.1 ⟨⟨c, hc⟩, a⟩, fun a => y.2.1 ⟨⟨c, hc⟩, a⟩, by
        simpa only [hraw] using ((next y ⟨c, hc⟩).2.2 : ∑ a, next y ⟨c, hc⟩ a = 1)⟩
    have hb : block = next y ⟨c, hc⟩ := Subtype.ext (funext hraw)
    have heq : embed y c = normalize block.1 block.2.1 := by
      simp only [embed, dite_eq_left hc, block]
    rw [heq, hb]
    exact Subtype.ext (funext fun a => (normalize_eq (next y ⟨c, hc⟩) a).symm)
  exact best_of_fixed _ _ hfix

theorem exists_reg (v : I.Valid) :
    ∃ (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ), Reg I x W := by
  obtain ⟨z, hz⟩ := CompactSpace.iInter_nonempty (closed_constraint v) (finite_constraints v)
  refine ⟨profile z, value (profile z), fun i h => ?_⟩
  exact ⟨(R_approx v (profile z) i 0 h).1, ciSup_le fun n => (R_bounds v (profile z) i n h).2,
    value_eq v (profile z) i h, mem_iInter.mp hz (i, h)⟩

theorem deviation_le (v : I.Valid) (x : Profile I.G)
    (W : I.G.Player → I.G.History → ℝ) (hw : Reg I x W)
    (i : I.G.Player) (h : I.G.History) (ρ : Strategy I.G i) :
    average i ρ h (actionValue x i h (W i)) ≤ W i h := by
  let Q := actionValue x i h (W i)
  let κ := coeff x i h
  let p := (x i).prob h
  let q := ρ.prob h
  have hb : ∀ a, Q a - 2 * κ * p a ≤ ∑ b, p b * (Q b - 2 * κ * p b) :=
    (hw i h).2.2.2
  have he : W i h = ∑ a, p a * Q a + κ * (1 - ∑ a, p a ^ 2) := (hw i h).2.2.1
  have hk : 0 ≤ κ := (coeff_bounds v x i h).1
  have hs : ∑ a, q a * (Q a - 2 * κ * p a) ≤ ∑ b, p b * (Q b - 2 * κ * p b) := by
    calc
      _ ≤ ∑ a, q a * (∑ b, p b * (Q b - 2 * κ * p b)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb a) (ρ.nonneg h a)
      _ = _ := by rw [← Finset.sum_mul, show ∑ a, q a = 1 from ρ.sum_one h, one_mul]
  have hsq : ∑ a, q a * Q a ≤
      (∑ a, q a * (Q a - 2 * κ * p a)) + κ * (∑ a, p a ^ 2 + ∑ a, q a ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    nlinarith only [mul_nonneg hk (sq_nonneg (p a - q a))]
  have hq : ∑ a, q a ^ 2 ≤ 1 := by
    calc
      _ ≤ ∑ a, q a := by
        refine Finset.sum_le_sum fun a _ => ?_
        have ha : q a ≤ 1 := by
          rw [← ρ.sum_one h]
          exact Finset.single_le_sum (fun b _ => ρ.nonneg h b) (Finset.mem_univ a)
        rw [sq]
        exact mul_le_of_le_one_right (ρ.nonneg h a) ha
      _ = 1 := ρ.sum_one h
  have hp : (∑ a, p a * (Q a - 2 * κ * p a)) =
      (∑ a, p a * Q a) - 2 * κ * ∑ a, p a ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  change ∑ a, q a * Q a ≤ W i h
  linarith only [hs, hsq, hp, he, mul_le_mul_of_nonneg_left hq hk]

theorem robust (v : I.Valid) (x : Profile I.G)
    (W : I.G.Player → I.G.History → ℝ) (hw : Reg I x W) : x ∈ I.Sol (1 / (Bonus.k : ℚ)) := by
  intro i h
  have upper (ρ : Strategy I.G i) (n : ℕ) (g : I.G.History) :
      I.VN x i ρ n g ≤ W i g + 2 * (I.G.δ : ℝ) ^ n := by
    induction n generalizing g with
    | zero => simp [Instance.VN]; linarith [(hw i g).1]
    | succ n ih =>
      change average i ρ g (actionValue x i g (I.VN x i ρ n)) ≤ _
      have ha := avg_le v x i g ρ ih
      rw [pow_succ']
      linarith only [ha, deviation_le v x W hw i g ρ]
  have lower (n : ℕ) (g : I.G.History) :
      W i g ≤ I.VN x i (x i) n g + lam + 2 * (I.G.δ : ℝ) ^ n := by
    induction n generalizing g with
    | zero => simp [Instance.VN]; linarith [(hw i g).2.1, lam_pos]
    | succ n ih =>
      have he : W i g = average i (x i) g (actionValue x i g (W i)) + bonus x i g :=
        (hw i g).2.2.1
      have ha := avg_le v x i g (x i) (F := W i) (H := I.VN x i (x i) n)
        (r := lam + 2 * (I.G.δ : ℝ) ^ n) (fun b => by linarith [ih b])
      change _ ≤ average i (x i) g (actionValue x i g (I.VN x i (x i) n)) + _ + _
      rw [pow_succ']
      linarith only [ha, he, (bonus_bounds v x i g).2]
  have hu : (I.Vstar x i h).toReal ≤ W i h := by
    rw [← EReal.coe_le_coe_iff, vstar_coe v]
    refine iSup_le fun ρ => ?_
    obtain ⟨u, hu, _, _, ht⟩ := P4.Value.main_result.1 I v x i ρ h
    rw [hu, EReal.coe_le_coe_iff]
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using (((discount_limit I).const_mul 2).add (discount_limit I)).const_add (W i h))
    exact Eventually.of_forall fun n => by linarith only [(ht n).2.2, upper ρ n h]
  obtain ⟨u, hv, _, _, ht⟩ := P4.Value.main_result.1 I v x i (x i) h
  have hl : W i h ≤ u + lam := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using ((discount_limit I).const_mul 2).const_add (u + lam))
    exact Eventually.of_forall fun n => by linarith only [(ht n).2.1, lower n h]
  change I.Vstar x i h - I.V x i (x i) h ≤ (((1 / (Bonus.k : ℚ) : ℚ) : ℝ) : EReal)
  rw [← vstar_coe v, hv, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  push_cast
  unfold lam at hl
  linarith

end
end Aux_target

theorem target : ∀ (I : Instance), I.Valid →
    (∃ (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ), Reg I x W) ∧
    ∀ (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ), Reg I x W → x ∈ I.Sol (1 / (Bonus.k : ℚ)) := by
  intro I v
  exact ⟨Aux_target.exists_reg v, Aux_target.robust v⟩


end Exists

namespace Unique

variable [Bonus]

/-- `x` with values `W` is an exact solution when player `i` gets the extra stage reward
`(1/k) * posterior(noise) * (1 - sum of squares of the own mixed action)`. -/
def Reg (I : Instance) (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ) : Prop :=
  ∀ (i : I.G.Player) (h : I.G.History),
    let κ : ℝ := lam * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1
    let Q : I.G.Act i → ℝ := P4.Existence.Proof.actionValue x i h (W i)
    0 ≤ W i h ∧ W i h ≤ 2 ∧
    W i h = ∑ a, (x i).prob h a * Q a + κ * (1 - ∑ a, (x i).prob h a ^ 2) ∧
    ∀ a, Q a - 2 * κ * (x i).prob h a ≤
      ∑ a', (x i).prob h a' * (Q a' - 2 * κ * (x i).prob h a')

namespace Aux_target

open Existence.Proof Filter
open scoped Topology
noncomputable section

variable {I : Instance} {x y : Profile I.G} {W W' : I.G.Player → I.G.History → ℝ}
  {i : I.G.Player} (hd : I.InD 0 (1 / 2))

def K (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :=
  lam * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1

def bonus (ρ : Strategy I.G i) (h : I.G.History) :=
  1 - ∑ a, ρ.prob h a ^ 2

def gap (ρ σ : Strategy I.G i) (h : I.G.History) :=
  ∑ a, (ρ.prob h a - σ.prob h a) ^ 2

def T (x : Profile I.G) (i : I.G.Player) (t : ℕ) (ρ : Strategy I.G i) :
    ℕ → I.G.History → ℝ
  | 0, _ => 0
  | n+1, h =>
    average i ρ h (fun a => ∑ b, I.kernel x i t h b *
      ((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ) +
        (I.G.δ : ℝ) * T x i t ρ n (h ++ [I.G.join i a b]))) +
      if t = 1 then lam * (1 - (I.G.δ : ℝ)) * bonus ρ h else 0

def R (x : Profile I.G) (i : I.G.Player) (ρ : Strategy I.G i) (n : ℕ) (h : I.G.History) :=
  ∑ t ∈ Finset.range 3, I.posterior x i h t * T x i t ρ n h

include hd in
theorem K_pos (x : Profile I.G) (i : I.G.Player) (h : I.G.History) : 0 < K x i h := by
  have hc : 0 < Fintype.card (I.G.OppAction i) := Fintype.card_pos
  have hz : 0 < I.Z x i h := lt_of_lt_of_le (by positivity)
    (BayesSpine.main_result.1 I hd.valid x i h)
  have hd' := discount_lt_one I
  unfold K Instance.posterior Instance.lik
  simp only [hd.w1, Instance.kernel, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have := lam_pos
  positivity

include hd in
theorem R_step (x : Profile I.G) (i : I.G.Player) (ρ : Strategy I.G i)
    (n : ℕ) (h : I.G.History) :
    R x i ρ (n+1) h = average i ρ h (actionValue x i h (R x i ρ n)) +
      K x i h * bonus ρ h := by
  have hp (b : I.G.OppAction i) : I.pred x i h b =
      ∑ t ∈ Finset.range 3, I.posterior x i h t * I.kernel x i t h b := by
    unfold Instance.pred
    exact tsum_eq_sum (fun t ht => by
      have ht' : 3 ≤ t := by simpa using ht
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'
      simp [Instance.posterior, Nat.add_comm 3, hd.w_rest])
  have hb (a : I.G.Act i) (b : I.G.OppAction i) (t : ℕ) :
      I.pred x i h b * I.posterior x i (h ++ [I.G.join i a b]) t =
        I.posterior x i h t * I.kernel x i t h b := by
    have he : I.G.opp i (I.G.join i a b) = b := by
      funext j
      simp [Game.opp, Game.join, j.property]
    simpa only [he, mul_comm (I.pred x i h b)] using
      Bellman.main_result.2.2.2.2.2.1 I hd.valid x i h (I.G.join i a b) t
  unfold R
  simp only [T, mul_add (I.posterior x i h _), Finset.sum_add_distrib]
  congr 1
  · simp only [average, actionValue, Finset.mul_sum, mul_left_comm (I.posterior x i h _) (ρ.prob h _)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [hp b, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    · apply Finset.sum_congr rfl
      intro t _
      rw [mul_left_comm (I.pred x i h b) (I.G.δ : ℝ), ← mul_assoc (I.pred x i h b), hb]
      ring
  · simp [K, mul_ite, mul_assoc, mul_comm, mul_left_comm]

theorem local_bound (hx : Reg I x W) (i : I.G.Player) (h : I.G.History)
    (ρ : Strategy I.G i) :
    average i ρ h (actionValue x i h (W i)) + K x i h * bonus ρ h +
      K x i h * gap (x i) ρ h ≤ W i h := by
  let Q := actionValue x i h (W i)
  let k := K x i h
  let p := (x i).prob h
  let q := ρ.prob h
  have H := average_mono i ρ h (hx i h).2.2.2
  rw [average_const] at H
  change (∑ a, q a * (Q a - 2 * k * p a)) ≤ ∑ a, p a * (Q a - 2 * k * p a) at H
  rw [(hx i h).2.2.1]
  change (∑ a, q a * Q a) + k * (1 - ∑ a, q a ^ 2) +
    k * (∑ a, (p a - q a)^2) ≤ (∑ a, p a * Q a) + k * (1 - ∑ a, p a ^ 2)
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib] at H ⊢
  have he : (∑ a, k * (p a - q a)^2) =
      (∑ a, k * p a ^ 2) + (∑ a, k * q a ^ 2) - ∑ a, q a * (2 * k * p a) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have he' : (∑ a, p a * (2 * k * p a)) = 2 * ∑ a, k * p a ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  linarith


def err (I : Instance) (n : ℕ) := 2 * (I.G.δ : ℝ)^n

include hd in
theorem bounds (hx : Reg I x W) (i : I.G.Player) (ρ : Strategy I.G i)
    (n : ℕ) (h : I.G.History) :
    R x i ρ n h + K x i h * gap (x i) ρ h ≤ W i h + err I n +
      (if n = 0 then K x i h * gap (x i) ρ h else 0) ∧
    W i h ≤ R x i (x i) n h + err I n := by
  induction n generalizing h with
  | zero =>
    simp [R, T, err, (hx i h).2.1, add_nonneg (hx i h).1 (by norm_num : (0:ℝ) ≤ 2)]
  | succ n ih =>
    have he : err I (n+1) = (I.G.δ : ℝ) * err I n := by unfold err; rw [pow_succ]; ring
    rw [R_step hd, R_step hd, he, ite_eq_right (Nat.succ_ne_zero _), add_zero]
    constructor
    · have hle (g : I.G.History) : R x i ρ n g ≤ W i g + err I n := by
        have h0 : 0 ≤ K x i g * gap (x i) ρ g :=
          mul_nonneg (K_pos hd x i g).le (Finset.sum_nonneg fun a _ => sq_nonneg _)
        have H := (ih g).1
        split at H <;> linarith
      have A := average_mono i ρ h (fun a => actionValue_le_add hd.valid x i h a hle)
      rw [average_add_const] at A
      linarith [local_bound hx i h ρ]
    · have A := average_mono i (x i) h
        (fun a => actionValue_le_add hd.valid x i h a (fun g => (ih g).2))
      rw [average_add_const] at A
      have E : W i h = average i (x i) h (actionValue x i h (W i)) +
          K x i h * bonus (x i) h := (hx i h).2.2.1
      linarith

def D (x y : Profile I.G) (i : I.G.Player) (n : ℕ) (h : I.G.History) :=
  R x i (x i) n h - R x i (y i) n h + (R y i (y i) n h - R y i (x i) n h)

include hd in
theorem D_bound (hx : Reg I x W) (hy : Reg I y W') (i : I.G.Player)
    (n : ℕ) (hn : n ≠ 0) (h : I.G.History) :
    K x i h * gap (x i) (y i) h ≤ D x y i n h + 4 * err I n := by
  have A := bounds hd hx i (y i) n h
  have B := bounds hd hy i (x i) n h
  simp only [ite_eq_right hn, add_zero] at A B
  have h0 : 0 ≤ K y i h * gap (y i) (x i) h :=
    mul_nonneg (K_pos hd y i h).le (Finset.sum_nonneg fun a _ => sq_nonneg _)
  unfold D
  linarith

include hd in
theorem identify (hx : Reg I x W) (hy : Reg I y W') (i : I.G.Player)
    (h : I.G.History) (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (j : I.G.Player) (H : ∀ n, p * D x y i n h + q * D x y j n h = 0) :
    (x i).prob h = (y i).prob h := by
  have lim : Tendsto (fun n => (p+q) * (4 * err I (n+1))) atTop (𝓝 0) := by
    simpa [err] using (((discount_limit I).comp (tendsto_add_atTop_nat 1)).const_mul 2
      |>.const_mul 4 |>.const_mul (p+q))
  have L : p * (K x i h * gap (x i) (y i) h) ≤ 0 := by
    apply ge_of_tendsto' lim
    intro n
    have A := mul_le_mul_of_nonneg_left (D_bound hd hx hy i (n+1) (by omega) h) hp.le
    have B := mul_le_mul_of_nonneg_left (D_bound hd hx hy j (n+1) (by omega) h) hq
    have h0 : 0 ≤ K x j h * gap (x j) (y j) h :=
      mul_nonneg (K_pos hd x j h).le (Finset.sum_nonneg fun a _ => sq_nonneg _)
    linarith [H (n+1), mul_nonneg hq h0]
  have hg : gap (x i) (y i) h ≤ 0 :=
    nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right L hp) (K_pos hd x i h)
  funext a
  have ha := Finset.single_le_sum (f := fun b => ((x i).prob h b - (y i).prob h b)^2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  unfold gap at hg
  nlinarith

def splitEquiv (G : Game) (i : G.Player) :
    G.JointAction ≃ G.Act i × G.OppAction i where
  toFun e := (e i, G.opp i e)
  invFun ab := G.join i ab.1 ab.2
  left_inv e := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [Game.join]
    · simp [Game.join, Game.opp, hj]
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · simp [Game.join]
    · funext j
      simp [Game.opp, Game.join, j.property]

theorem joint_sum (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (f : I.G.JointAction → ℝ) :
    (∑ e, (∏ j, (x j).prob h (e j)) * f e) =
      ∑ a, (x i).prob h a * ∑ b, I.kernel x i 0 h b * f (I.G.join i a b) := by
  rw [← (splitEquiv I.G i).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  let e := I.G.join i a b
  let w := fun j => (x j).prob h (e j)
  change (∏ j, w j) * f e = _
  rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i),
    Finset.prod_subtype (p := fun j => j ≠ i) (F := inferInstance) _ (by simp) w]
  have own : w i = (x i).prob h a := by simp [w, e, Game.join]
  have opp : (∏ j : I.G.Opp i, w j.1) = I.kernel x i 0 h b := by
    rw [Instance.kernel]
    apply Finset.prod_congr rfl
    intro j _
    simp [w, e, Game.join, j.property]
  rw [own, opp, mul_assoc]

theorem peer_sum (x : Profile I.G) (i j : I.G.Player)
    (hu : ∀ e, (I.G.u i e : ℝ) + (I.G.u j e : ℝ) = 1)
    (n : ℕ) (g : I.G.History) :
    T x i 0 (x i) n g + T x j 0 (x j) n g = 1 - (I.G.δ : ℝ)^n := by
  have mass (g : I.G.History) : ∑ e : I.G.JointAction, ∏ k, (x k).prob g (e k) = 1 := by
    have H := joint_sum x i g (fun _ => 1)
    have A := (BayesSpine.main_result.2.2.1 I x i 0 g).2
    simpa [A, (x i).sum_one g] using H
  have step (k : I.G.Player) (m : ℕ) (h : I.G.History) :
      T x k 0 (x k) (m+1) h =
        ∑ e, (∏ l, (x l).prob h (e l)) *
          ((1 - (I.G.δ : ℝ)) * (I.G.u k e : ℝ) +
            (I.G.δ : ℝ) * T x k 0 (x k) m (h ++ [e])) := by
    rw [T, ite_eq_right (by decide : (0:ℕ) ≠ 1), add_zero]
    exact (joint_sum x k h (fun e => (1 - (I.G.δ : ℝ)) * (I.G.u k e : ℝ) +
      (I.G.δ : ℝ) * T x k 0 (x k) m (h ++ [e]))).symm
  induction n generalizing g with
  | zero => simp [T]
  | succ n ih =>
    rw [step, step, ← Finset.sum_add_distrib, ← one_mul (1 - (I.G.δ : ℝ)^(n+1)),
      ← mass g, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_add, add_add_add_comm, ← mul_add, ← mul_add, hu, ih, pow_succ]
    ring

def Free (I : Instance) := ∀ i n h, (I.tree i n h).sampleDepth = 0

theorem tree_eq {G : Game} {i : G.Player} (x y : Profile G) (t : DTree G i)
    (ht : t.sampleDepth = 0) (b : G.OppAction i) : t.eval x b = t.eval y b := by
  induction t with
  | leaf => simp [DTree.eval]
  | coin q hq lo hi ihlo ihhi =>
    simp [DTree.sampleDepth] at ht
    rw [DTree.eval, DTree.eval, ihlo ht.1, ihhi ht.2]
  | sample => simp [DTree.sampleDepth] at ht

theorem fixed_kernel (sf : Free I) (x y : Profile I.G) (i : I.G.Player)
    (t : ℕ) (ht : t ≠ 0) (g : I.G.History) (b : I.G.OppAction i) :
    I.kernel x i t g b = I.kernel y i t g b := by
  match t with
  | 0 => contradiction
  | 1 => rfl
  | m+2 => exact tree_eq x y _ (sf i m g) b

theorem T_eq (ρ : Strategy I.G i) (t : ℕ) (n : ℕ) (h : I.G.History)
    (hk : ∀ g, h <+: g → ∀ b, I.kernel x i t g b = I.kernel y i t g b) :
    T x i t ρ n h = T y i t ρ n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [T, T]
    congr 1
    unfold average
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    have hl : h <+: h ++ [I.G.join i a b] := ⟨_, rfl⟩
    rw [hk h List.prefix_rfl, ih _ (fun g hg => hk g (hl.trans hg))]

def Past (x y : Profile I.G) (h : I.G.History) :=
  ∀ g, g <+: h → g.length < h.length → ∀ i, (x i).prob g = (y i).prob g

theorem post_eq (sf : Free I) {h : I.G.History} (hp : Past x y h)
    (i : I.G.Player) (t : ℕ) :
    I.posterior x i h t = I.posterior y i h t := by
  have E (u : ℕ) : I.lik x i u h = I.lik y i u h := by
    unfold Instance.lik
    apply Finset.prod_congr rfl
    intro s _
    by_cases hz : u = 0
    · subst u
      rw [Instance.kernel, Instance.kernel]
      apply Finset.prod_congr rfl
      intro j _
      rw [hp _ (List.take_prefix _ _) (by simp [s.isLt])]
    · exact fixed_kernel sf x y i u hz _ _
  simp only [Instance.posterior, Instance.Z, E]

def cross (x y : Profile I.G) (i : I.G.Player) (n : ℕ) (h : I.G.History) :=
  T x i 0 (x i) n h - T x i 0 (y i) n h + (T y i 0 (y i) n h - T y i 0 (x i) n h)

theorem exchange (sf : Free I) {h : I.G.History} (i : I.G.Player)
    (hp : ∀ t, I.posterior x i h t = I.posterior y i h t) (n : ℕ) :
    D x y i n h = I.posterior x i h 0 * cross x y i n h := by
  have E (ρ : Strategy I.G i) (t : ℕ) (ht : t ≠ 0) :
      T x i t ρ n h = T y i t ρ n h :=
    T_eq ρ t n h (fun g _ => fixed_kernel sf x y i t ht g)
  simp only [D, R, cross, hp, Finset.sum_range_succ, Finset.sum_range_zero,
    E _ 1 (by decide), E _ 2 (by decide)]
  ring

theorem peer_eq (x y : Profile I.G) (i : I.G.Player) (g : I.G.History)
    (he : ∀ j, j ≠ i → (x j).prob g = (y j).prob g)
    (b : I.G.OppAction i) : I.kernel x i 0 g b = I.kernel y i 0 g b := by
  rw [Instance.kernel, Instance.kernel]
  exact Finset.prod_congr rfl fun j _ => congrFun (he j.1 j.property) _

theorem cross_sum (x y : Profile I.G) (i j : I.G.Player) (hij : i ≠ j)
    (hall : ∀ k, k = i ∨ k = j)
    (hu : ∀ e, (I.G.u i e : ℝ) + (I.G.u j e : ℝ) = 1)
    (n : ℕ) (h : I.G.History) :
    cross x y i n h + cross x y j n h = 0 := by
  let z (x y : Profile I.G) : Profile I.G := Function.update x i (y i)
  have A (x y : Profile I.G) :
      T x i 0 (y i) n h + T y j 0 (x j) n h = 1 - (I.G.δ : ℝ)^n := by
    have H := peer_sum (z x y) i j hu n h
    have zi : z x y i = y i := by simp [z]
    have zj : z x y j = x j := by simp [z, hij.symm]
    rw [zi, zj] at H
    rw [← T_eq (y := z x y) (y i) 0 n h (fun g _ => peer_eq x (z x y) i g
      (fun k hk => by simp [z, hk])), ← T_eq (y := z x y) (x j) 0 n h
      (fun g _ => peer_eq y (z x y) j g (fun k hk => by
        have : k = i := (hall k).resolve_right hk
        subst k
        rw [zi]))] at H
    exact H
  unfold cross
  linarith [A x y, A y x, peer_sum x i j hu n h, peer_sum y i j hu n h]

include hd in
theorem zero_lik (x : Profile I.G) (i : I.G.Player) {h : I.G.History}
    (hz : I.posterior x i h 0 = 0) {g : I.G.History} (hg : h <+: g) :
    I.lik x i 0 g = 0 := by
  obtain ⟨l, rfl⟩ := hg
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    have hc : 0 < Fintype.card (I.G.OppAction i) := Fintype.card_pos
    have H : 0 < I.Z x i h := lt_of_lt_of_le (by positivity)
      (BayesSpine.main_result.1 I hd.valid x i h)
    rw [Instance.posterior, div_eq_zero_iff, hd.w0, mul_eq_zero] at hz
    exact (hz.resolve_right H.ne').resolve_left (by norm_num)
  | append_singleton l e ih =>
    rw [← List.append_assoc, ExactCells.Proof.likelihood_append, ih, zero_mul]

include hd in
theorem zero_agree (sf : Free I) (hx : Reg I x W) (hy : Reg I y W')
    (i : I.G.Player) {h : I.G.History}
    (hz : I.posterior x i h 0 = 0) (hz' : I.posterior y i h 0 = 0)
    (g : I.G.History) (hg : h <+: g) :
    (x i).prob g = (y i).prob g := by
  have E (t : ℕ) : I.lik x i t g = I.lik y i t g := by
    by_cases ht : t = 0
    · subst t
      rw [zero_lik hd x i hz hg, zero_lik hd y i hz' hg]
    · unfold Instance.lik
      exact Finset.prod_congr rfl fun s _ => fixed_kernel sf x y i t ht _ _
  have P (t : ℕ) : I.posterior x i g t = I.posterior y i g t := by
    simp only [Instance.posterior, Instance.Z, E]
  apply identify hd hx hy i g 1 0 (by norm_num) le_rfl i
  intro n
  rw [exchange sf i P, Instance.posterior, zero_lik hd x i hz hg]
  simp

include hd in
theorem agree (sf : Free I) (hx : Reg I x W) (hy : Reg I y W')
    (i j : I.G.Player) (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j)
    (hu : ∀ e, (I.G.u i e : ℝ) + (I.G.u j e : ℝ) = 1)
    (h : I.G.History) (hp : Past x y h) :
    (x i).prob h = (y i).prob h := by
  have A := (BayesSpine.main_result.2.2.2.1 I hd.valid x i h).1 0
  have B := (BayesSpine.main_result.2.2.2.1 I hd.valid x j h).1 0
  rcases B.eq_or_lt with hz | hz
  · have H := zero_agree hd sf hx hy j hz.symm ((post_eq sf hp j 0).symm.trans hz.symm)
    apply identify hd hx hy i h 1 0 (by norm_num) le_rfl i
    intro n
    have E (ρ : Strategy I.G i) : T x i 0 ρ n h = T y i 0 ρ n h := by
      apply T_eq
      intro g hg
      apply peer_eq
      intro k hk
      rw [(hall k).resolve_left hk]
      exact H g hg
    rw [exchange sf i (post_eq sf hp i)]
    simp [cross, E]
  · apply identify hd hx hy i h _ _ hz A j
    intro n
    rw [exchange sf i (post_eq sf hp i), exchange sf j (post_eq sf hp j)]
    linear_combination I.posterior x i h 0 * I.posterior x j h 0 * cross_sum x y i j hij hall hu n h

theorem strategy_eq (ρ σ : Strategy I.G i) (E : ρ.prob = σ.prob) : ρ = σ := by
  cases ρ
  cases σ
  cases E
  rfl

include hd in
theorem unique (sf : Free I) (hx : Reg I x W) (hy : Reg I y W') :
    x = y ∧ W = W' := by
  obtain ⟨hk, _, _, hu⟩ := hd.mp
  let r : I.G.Player := ⟨0, by omega⟩
  let c : I.G.Player := ⟨1, by omega⟩
  have hall (i : I.G.Player) : i = r ∨ i = c := by
    have hi : i.val < 2 := hk ▸ i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hrc : r ≠ c := fun he => by
    have H := congrArg Fin.val he
    exact Nat.zero_ne_one H
  have pay (e : I.G.JointAction) : (I.G.u r e : ℝ) + (I.G.u c e : ℝ) = 1 := by
    rw [(hu e).1, (hu e).2]
    split <;> norm_num
  have A (n : ℕ) (h : I.G.History) (hn : h.length = n) :
      ∀ i, (x i).prob h = (y i).prob h := by
    induction n using Nat.strong_induction_on generalizing h with
    | ind n ih =>
      have hp : Past x y h := fun g _ hg => ih g.length (hg.trans_eq hn) g rfl
      intro i
      rcases hall i with rfl | rfl
      · exact agree hd sf hx hy r c hrc hall pay h hp
      · exact agree hd sf hx hy c r hrc.symm (fun k => (hall k).symm)
          (fun e => by rw [add_comm]; exact pay e) h hp
  have he : x = y := by
    funext i
    exact strategy_eq _ _ (funext fun h => A h.length h rfl i)
  subst y
  refine ⟨rfl, ?_⟩
  funext i h
  have lim : Tendsto (fun n => 2 * err I n) atTop (𝓝 0) := by
    simpa [err] using ((discount_limit I).const_mul 2).const_mul 2
  have L (U V : I.G.Player → I.G.History → ℝ) (hu : Reg I x U) (hv : Reg I x V) :
      U i h - V i h ≤ 0 := by
    apply ge_of_tendsto' lim
    intro n
    have H := (bounds hd hv i (x i) n h).1
    simp [gap] at H
    linarith [(bounds hd hu i (x i) n h).2]
  linarith [L W W' hx hy, L W' W hy hx]

end
end Aux_target

open Aux_target

theorem target : ∀ (I : Instance), I.InD 0 (1 / 2) →
    (∀ (i : I.G.Player) (n : ℕ) (h : I.G.History), (I.tree i n h).sampleDepth = 0) →
    ∀ (x y : Profile I.G) (W W' : I.G.Player → I.G.History → ℝ),
      Reg I x W → Reg I y W' → x = y ∧ W = W' := by
  intro I hd sf x y W W' hx hy
  exact unique hd sf hx hy

end Unique

namespace ZeroSet

variable [Bonus]

/-- `x` with values `W` is an exact solution when player `i` gets the extra stage reward
`(1/k) * posterior(noise) * (1 - sum of squares of the own mixed action)`. -/
def Reg (I : Instance) (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ) : Prop :=
  ∀ (i : I.G.Player) (h : I.G.History),
    let κ : ℝ := lam * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1
    let Q : I.G.Act i → ℝ := P4.Existence.Proof.actionValue x i h (W i)
    0 ≤ W i h ∧ W i h ≤ 2 ∧
    W i h = ∑ a, (x i).prob h a * Q a + κ * (1 - ∑ a, (x i).prob h a ^ 2) ∧
    ∀ a, Q a - 2 * κ * (x i).prob h a ≤
      ∑ a', (x i).prob h a' * (Q a' - 2 * κ * (x i).prob h a')

/-- Profile at the even places, half of the values at the odd places. -/
noncomputable def table (G : Game) (x : Profile G) (W : G.Player → G.History → ℝ) : ℕ → ℝ :=
  fun n => if n % 2 = 0 then P4.TreeReduction.profTable G x (n / 2)
    else W (G.decodePlayer (n / 2).unpair.1) (G.decodeHist (n / 2).unpair.2) / 2

namespace Aux_target

open P4.TreeReduction P4.TreeReduction.Proof P4.TreeReduction.Proof.Enclosure
open P4.TreeReduction.Proof.Fraction (value)
open P4.TreeReduction.Proof.Program (Runs)
open P4.Representations.Proof (primLeft primRight)
open Filter Topology
noncomputable section

abbrev Stream := ℕ → ℕ
abbrev Cube (z : ℕ → ℝ) := ∀ j, 0 ≤ z j ∧ z j ≤ 1

def prob {G : Game} (z : ℕ → ℝ) (i : G.Player) (h : G.History) (a : G.Act i) :=
  z (2 * canonIdx i h a)

def valIdx (i h : ℕ) := 2 * Nat.pair i h + 1

def vals {G : Game} (z : ℕ → ℝ) (i : G.Player) (h : G.History) :=
  2 * z (valIdx i (codeHist h))

def base (G : Game) : Profile G := fun i =>
  { prob := fun _ _ => (G.nA i : ℝ)⁻¹
    nonneg := fun _ _ => by positivity
    sum_one := fun _ => by
      have hn : 0 < G.nA i := by have := G.two_le_nA i; omega
      simp [Game.Act, ne_of_gt hn] }

variable {I : Instance} {z : ℕ → ℝ}

def kern (I : Instance) (z : ℕ → ℝ) (i : I.G.Player) :
    ℕ → I.G.History → I.G.OppAction i → ℝ
  | 0, h, b => ∏ j : I.G.Opp i, prob z j.1 h (b j)
  | 1, _, _ => (Fintype.card (I.G.OppAction i) : ℝ)⁻¹
  | n + 2, h, b => (I.tree i n h).eval (base I.G) b

def mass (I : Instance) (z : ℕ → ℝ) (i : I.G.Player) (h : I.G.History) (t : ℕ) :=
  (I.w i t : ℝ) * ∏ s : Fin h.length, kern I z i t (h.take s) (I.G.opp i (h.get s))

def three (f : ℕ → ℝ) := f 0 + f 1 + f 2

def denom (I : Instance) (z : ℕ → ℝ) (i : I.G.Player) (h : I.G.History) :=
  three (mass I z i h)

def post (I : Instance) (z : ℕ → ℝ) (i : I.G.Player) (h : I.G.History) (t : ℕ) :=
  mass I z i h t / denom I z i h

def bonus (I : Instance) (z : ℕ → ℝ) (i : I.G.Player) (h : I.G.History) :=
  lam * (1 - (I.G.δ : ℝ)) * post I z i h 1

def actVal (I : Instance) (z : ℕ → ℝ) (i : I.G.Player) (h : I.G.History) (a : I.G.Act i) :=
  ∑ b, three (fun t => post I z i h t * kern I z i t h b) *
    ((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ) +
      (I.G.δ : ℝ) * vals z i (h ++ [I.G.join i a b]))

def score (I : Instance) (z : ℕ → ℝ) (i : I.G.Player) (h : I.G.History) (a : I.G.Act i) :=
  actVal I z i h a - 2 * bonus I z i h * prob z i h a

def test (I : Instance) (z : ℕ → ℝ) (i : I.G.Player) (h : I.G.History) (a : I.G.Act i)
    (tag : ℕ) :=
  if tag = 1 then |(∑ b, prob z i h b) - 1|
  else if tag = 2 then
    |vals z i h - ((∑ b, prob z i h b * actVal I z i h b) +
      bonus I z i h * (1 - ∑ b, prob z i h b * prob z i h b))|
  else score I z i h a - ∑ b, prob z i h b * score I z i h b

def canon (G : Game) (j : ℕ) :=
  if j % 2 = 0 then 2 * canonicalIndex G (j / 2)
  else valIdx (G.decodePlayer (j / 2).unpair.1) (codeHist (G.decodeHist (j / 2).unpair.2))

def f (p : Stream) (z : ℕ → ℝ) (k : ℕ) :=
  let I := decodeInstance p
  let j := k.unpair.2
  let i := I.G.decodePlayer j.unpair.1
  if k.unpair.1 = 0 then |z j - z (canon I.G j)|
  else test I z i (I.G.decodeHist j.unpair.2.unpair.1) (I.G.decodeAct i j.unpair.2.unpair.2) k.unpair.1

theorem tree_const {G : Game} {i : G.Player} (T : DTree G i) (h : T.sampleDepth = 0)
    (x y : Profile G) (b : G.OppAction i) : T.eval x b = T.eval y b := by
  induction T with
  | leaf => simp [DTree.eval]
  | coin q _ lo hi hl hr =>
    simp [DTree.sampleDepth] at h
    simp [DTree.eval, hl h.1, hr h.2]
  | sample => simp [DTree.sampleDepth] at h

theorem agrees {p : Stream} (hp : p ∈ ExactCells.D00) (x : Profile ((decodeInstance p).G))
    (hx : ∀ i h a, prob z i h a = (x i).prob h a) (i : ((decodeInstance p).G).Player) (h : ((decodeInstance p).G).History) :
    bonus (decodeInstance p) z i h =
      lam * (1 - (((decodeInstance p).G).δ : ℝ)) * (decodeInstance p).posterior x i h 1 ∧
    actVal (decodeInstance p) z i h =
      Existence.Proof.actionValue (I := decodeInstance p) x i h (vals z i) := by
  have hk (t : ℕ) (g : (decodeInstance p).G.History) (b : (decodeInstance p).G.OppAction i) :
      kern (decodeInstance p) z i t g b = (decodeInstance p).kernel x i t g b := by
    match t with
    | 0 => simp [kern, Instance.kernel, hx]
    | 1 => rfl
    | n + 2 => exact tree_const _ (hp.2 i n g) _ _ _
  have hm (t : ℕ) : mass (decodeInstance p) z i h t = ((decodeInstance p).w i t : ℝ) * (decodeInstance p).lik x i t h := by
    simp [mass, Instance.lik, hk]
  have hz : denom (decodeInstance p) z i h = (decodeInstance p).Z x i h := by
    unfold Instance.Z
    rw [ExactCells.Proof.tsum_three _ (fun t => by rw [hp.1.w_rest]; simp)]
    simp [denom, three, hm]
  have ht (t : ℕ) : post (decodeInstance p) z i h t = (decodeInstance p).posterior x i h t := by
    rw [post, hm, hz]; rfl
  constructor
  · exact congrArg (_ * ·) (ht 1)
  · funext a
    unfold actVal Existence.Proof.actionValue
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    unfold Instance.pred
    rw [ExactCells.Proof.tsum_three _ (fun t => by rw [Instance.posterior, hp.1.w_rest]; simp)]
    simp [three, ht, hk]

theorem zero_iff {p : Stream} (hp : p ∈ ExactCells.D00) (hz : Cube z) :
    (∀ k, f p z k ≤ 0) ↔
      ∃ (x : Profile (decodeInstance p).G)
        (W : (decodeInstance p).G.Player → (decodeInstance p).G.History → ℝ),
        Reg (decodeInstance p) x W ∧ z = table (decodeInstance p).G x W := by
  have hc (j : ℕ) (x : Profile (decodeInstance p).G) (W : (decodeInstance p).G.Player → (decodeInstance p).G.History → ℝ) :
      table (decodeInstance p).G x W (canon (decodeInstance p).G j) = table (decodeInstance p).G x W j := by
    by_cases hj : j % 2 = 0
    · rw [canon, ite_eq_left hj, table, ite_eq_left (by omega), show ∀ n : ℕ, 2 * n / 2 = n by intro; omega,
        table, ite_eq_left hj, canonicalIndex, table_canon]
      rfl
    · simp [canon, table, hj, valIdx, Game.decodeHist_codeHist, show ∀ n : ℕ, (2 * n + 1) / 2 = n by intro; omega]
  constructor
  · intro hf
    have hc' (j : ℕ) : z j = z (canon (decodeInstance p).G j) := by
      have hh := hf (Nat.pair 0 j)
      simpa only [f, Nat.unpair_pair, ite_true, abs_nonpos_iff, sub_eq_zero] using hh
    have ht (i : (decodeInstance p).G.Player) (h : (decodeInstance p).G.History) (a : (decodeInstance p).G.Act i) (n : ℕ) (hn : n ≠ 0) :
        test (decodeInstance p) z i h a n ≤ 0 := by
      have hh := hf (Nat.pair n (Nat.pair i (Nat.pair (codeHist h) a)))
      unfold f at hh
      rw [Nat.unpair_pair] at hh
      dsimp only at hh
      simp only [hn, ite_false] at hh
      generalize he : (Nat.pair (i : ℕ) (Nat.pair (codeHist h) (a : ℕ))).unpair = u at hh
      rw [Nat.unpair_pair] at he
      subst u
      simp only [Nat.unpair_pair, decode_player_val, Game.decodeHist_codeHist, decode_act_val] at hh
      generalize he : (decodeInstance p).G.decodePlayer i = j at hh
      rw [decode_player_val] at he
      subst j
      rw [decode_act_val] at hh
      exact hh
    let x : Profile (decodeInstance p).G := fun i =>
      { prob := prob z i
        nonneg := fun h a => (hz _).1
        sum_one := fun h => by
          simpa [test, abs_nonpos_iff, sub_eq_zero] using ht i h ((decodeInstance p).G.decodeAct i 0) 1 (by decide) }
    have hx : ∀ i h a, prob z i h a = (x i).prob h a := fun _ _ _ => rfl
    refine ⟨x, vals z, ?_, ?_⟩
    · intro i h
      have ha := agrees hp x hx i h
      have hh := ht i h ((decodeInstance p).G.decodeAct i 0) 2 (by decide)
      have hv := hz (valIdx i (codeHist h))
      refine ⟨by unfold vals; linarith, by unfold vals; linarith, ?_, ?_⟩
      · simpa [test, abs_nonpos_iff, sub_eq_zero, ha.1, ha.2, hx, pow_two] using hh
      · intro a
        simpa [test, score, ha.1, ha.2, hx, sub_nonpos] using ht i h a 3 (by decide)
    · funext j
      rw [hc' j]
      by_cases hj : j % 2 = 0
      · simp [canon, table, hj, profTable, canonicalIndex, x, prob]
      · simp [canon, table, hj, vals, valIdx, Game.decodeHist_codeHist]
  · rintro ⟨x, W, hr, rfl⟩ k
    have hx (i : (decodeInstance p).G.Player) (h : (decodeInstance p).G.History) (a : (decodeInstance p).G.Act i) :
        prob (table (decodeInstance p).G x W) i h a = (x i).prob h a := by
      simp [prob, table]
    have hw : vals (table (decodeInstance p).G x W) = W := by
      funext i h
      simp [vals, valIdx, table, Game.decodeHist_codeHist, show ∀ n : ℕ, (2 * n + 1) / 2 = n by intro; omega,
        show ∀ n : ℕ, (2 * n + 1) % 2 ≠ 0 by intro; omega]
      ring
    unfold f
    dsimp only
    split
    · rw [hc]; simp
    · let i := (decodeInstance p).G.decodePlayer k.unpair.2.unpair.1
      let h := (decodeInstance p).G.decodeHist k.unpair.2.unpair.2.unpair.1
      have ha := agrees hp x hx i h
      have hh := hr i h
      change test (decodeInstance p) _ i h _ _ ≤ 0
      unfold test
      split
      · simp [hx, Strategy.sum_one]
      split
      · simpa [abs_nonpos_iff, sub_eq_zero, ha.1, ha.2, hx, hw, pow_two] using hh.2.2.1
      · simpa [score, ha.1, ha.2, hx, hw, sub_nonpos] using hh.2.2.2 ((decodeInstance p).G.decodeAct i k.unpair.2.unpair.2.unpair.2)

abbrev Seq := ℕ → Bounds

structure Good (A : Seq) (x : ℝ) : Prop where
  sound : ∀ m, Contains (A m) x
  lim : Approaches atTop A x

structure OK (A : Seq) (x : ℝ) : Prop where
  sound : ∀ m, value (A m).1 ≤ x ∧ x ≤ value (A m).2
  lim : Approaches atTop A x

variable {A B : Seq} {x y : ℝ}

theorem Good.ok (ha : Good A x) : OK A x := ⟨fun m => (ha.sound m).2, ha.lim⟩

theorem Good.add (ha : Good A x) (hb : Good B y) :
    Good (fun m => plus (A m) (B m)) (x + y) :=
  ⟨fun m => contains_plus (ha.sound m) (hb.sound m), tends_plus ha.lim hb.lim⟩

theorem Good.mul (ha : Good A x) (hb : Good B y) :
    Good (fun m => times (A m) (B m)) (x * y) :=
  ⟨fun m => contains_times (ha.sound m) (hb.sound m), tends_times ha.lim hb.lim⟩

theorem Good.same (ha : Good A x) (he : ∀ m, Same (B m) (A m)) : Good B x := by
  refine ⟨fun m => ?_, ?_⟩
  · simpa only [Contains, (he m).1, (he m).2] using ha.sound m
  · unfold Approaches
    simp_rw [(he _).1, (he _).2]
    exact ha.lim

theorem constG (q : Fraction.Q) (hq : 0 ≤ value q) :
    Good (fun _ => exactBound q) (value q) :=
  ⟨fun _ => contains_exact hq, tends_exact q⟩

def minus (a b : Bounds) : Bounds := (Fraction.sub a.1 b.2, Fraction.sub a.2 b.1)
def negB (a : Bounds) : Bounds := (Fraction.neg a.2, Fraction.neg a.1)
def absB (a : Bounds) := maximum a (negB a)

theorem prim_minus : Primrec₂ minus :=
  Primrec₂.mk ((Fraction.prim_sub.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.snd)).pair (Fraction.prim_sub.comp (Primrec.snd.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)))

theorem prim_absB : Primrec absB :=
  prim_maximum.comp Primrec.id ((Fraction.prim_neg.comp Primrec.snd).pair
    (Fraction.prim_neg.comp Primrec.fst))

theorem OK.sub (ha : OK A x) (hb : OK B y) :
    OK (fun m => minus (A m) (B m)) (x - y) := by
  refine ⟨fun m => ?_, ?_⟩
  · simp only [minus, Fraction.value_sub]
    exact ⟨sub_le_sub (ha.sound m).1 (hb.sound m).2, sub_le_sub (ha.sound m).2 (hb.sound m).1⟩
  · simp only [Approaches, minus, Fraction.value_sub]
    exact ⟨ha.lim.1.sub hb.lim.2, ha.lim.2.sub hb.lim.1⟩

theorem OK.ab (ha : OK A x) : OK (fun m => absB (A m)) |x| := by
  rw [abs_eq_max_neg]
  refine ⟨fun m => ?_, ?_⟩
  · simp only [absB, maximum, negB, Fraction.value_max, Fraction.value_neg]
    exact ⟨max_le_max (ha.sound m).1 (neg_le_neg (ha.sound m).2),
      max_le_max (ha.sound m).2 (neg_le_neg (ha.sound m).1)⟩
  · simp only [Approaches, absB, maximum, negB, Fraction.value_max, Fraction.value_neg]
    exact ⟨ha.lim.1.max ha.lim.2.neg, ha.lim.2.max ha.lim.1.neg⟩

def twoB := exactBound (Fraction.nat 2)
def oneB := exactBound Fraction.one

theorem twoG : Good (fun _ => twoB) 2 := by
  simpa [twoB] using constG (Fraction.nat 2) (by simp)

theorem oneG : Good (fun _ => oneB) 1 := by
  simpa [oneB] using constG Fraction.one (by simp)

def coord (q : Stream) (j m : ℕ) : Bounds :=
  let v := Fraction.unpack (q (Nat.pair j m))
  clip (Fraction.sub v (Fraction.err m), Fraction.add v (Fraction.err m))

theorem coordG {q : Stream} (hz : Cube z) (hq : NamesTable q z) (j : ℕ) :
    Good (coord q j) (z j) := by
  have hs (m : ℕ) : Contains (coord q j m) (z j) := by
    have hh := abs_le.mp (hq j m)
    simp only [coord, clip, Contains, Fraction.value_max, Fraction.value_min,
      Fraction.value_zero, Fraction.value_one, Fraction.value_sub, Fraction.value_add,
      Fraction.value_unpack, Fraction.value_err]
    exact ⟨le_max_left _ _, max_le (hz j).1 (by linarith [hh.2]),
      le_min (hz j).2 (by linarith [hh.1])⟩
  refine ⟨hs, tends_of_width hs 2 (by norm_num) (fun m => ?_)⟩
  simp only [coord, clip, Fraction.value_max, Fraction.value_min, Fraction.value_zero,
    Fraction.value_one, Fraction.value_sub, Fraction.value_add, Fraction.value_err]
  linarith [min_le_right (1 : ℝ)
    (value (Fraction.unpack (q (Nat.pair j m))) + (1 / 2 : ℝ)^m),
    le_max_right (0 : ℝ)
      (value (Fraction.unpack (q (Nat.pair j m))) - (1 / 2 : ℝ)^m)]

def coords (q : Stream) (v : ℕ × ℕ) := coord q (2 * v.1) v.2

theorem treeG {G : Game} {i : G.Player} (T : DTree G i) (hd : T.sampleDepth = 0)
    (b : G.OppAction i) (C : ℕ → ℕ → Bounds) :
    Good (fun m => tree (C m) b T) (T.eval (base G) b) := by
  classical
  induction T with
  | leaf a =>
    by_cases h : b = a
    · simpa [tree, DTree.eval, h] using constG Fraction.one (by simp)
    · simpa [tree, DTree.eval, h] using constG Fraction.zero (by simp)
  | coin q hq lo hi hl hr =>
    simp [DTree.sampleDepth] at hd
    have h₁ := constG (ofRat (1 - q)) (by rw [value_ofRat]; exact_mod_cast sub_nonneg.mpr hq.2)
    have h₂ := constG (ofRat q) (by rw [value_ofRat]; exact_mod_cast hq.1)
    simpa only [tree, DTree.eval, value_ofRat, Rat.cast_sub, Rat.cast_one] using
      (h₁.mul (hl hd.1)).add (h₂.mul (hr hd.2))
  | sample => simp [DTree.sampleDepth] at hd

variable {p q : Stream}
abbrev Gp (p : Stream) := (decodeInstance p).G
abbrev Ip (p : Stream) := decodeInstance p

def ctx (p : Stream) (i : (Gp p).Player) (m : ℕ) := EvalContext.ofInput p m i 0
def node (p : Stream) (i : (Gp p).Player) (h : (Gp p).History) (m : ℕ) : Bellman.Node :=
  (ctx p i m, codeHist h)

theorem kerG (hp : p ∈ ExactCells.D00) (hz : Cube z) (hq : NamesTable q z)
    (i : (Gp p).Player) (h : (Gp p).History) (b : (Gp p).OppAction i) (t : ℕ) :
    Good (fun m => kernel (I := Ip p) (fun j => coords q (j,m)) i t h b)
      (kern (Ip p) z i t h b) := by
  match t with
  | 0 =>
    simp only [kernel, kern, prob, coords]
    exact ⟨fun m => contains_finProd _ _ _ (fun j _ => (coordG hz hq (2 * canonIdx j.1 h (b j))).sound m),
      tends_finProd _ _ _ (fun j _ => (coordG hz hq (2 * canonIdx j.1 h (b j))).lim)⟩
  | 1 =>
    simpa only [kernel, kern, Fraction.value_inv, Fraction.value_nat] using
      constG (Fraction.inv (Fraction.nat (Fintype.card ((Gp p).OppAction i))))
        (by simp only [Fraction.value_inv, Fraction.value_nat]; positivity)
  | n + 2 => exact treeG _ (hp.2 i n h) b _

theorem likG (hp : p ∈ ExactCells.D00) (hz : Cube z) (hq : NamesTable q z)
    (i : (Gp p).Player) (h : (Gp p).History) (t : ℕ) :
    Good (fun m => (ctx p i m).likelihood p (coords q) (codeHist h) t)
      (∏ s : Fin h.length, kern (Ip p) z i t (h.take s) ((Gp p).opp i (h.get s))) := by
  apply Good.same _ (fun m => EvalContext.likelihood_spec p (coords q) m 0 i h t)
  exact ⟨fun m => contains_finProd _ _ _ (fun s _ => (kerG hp hz hq i _ _ t).sound m),
    tends_finProd _ _ _ (fun s _ => (kerG hp hz hq i _ _ t).lim)⟩

def wt (p : Stream) (i t : ℕ) := exactBound (Fraction.unpack (p (Nat.pair 4 (Nat.pair i t))))
def mb (p q : Stream) (v : Bellman.Node) (t : ℕ) :=
  times (wt p v.1.player t) (v.1.likelihood p (coords q) v.2 t)
def tri (F : ℕ → Bounds) := plus (plus (F 0) (F 1)) (F 2)
def pb (p q : Stream) (v : Bellman.Node) (t : ℕ) :=
  ratio (mb p q v t) (tri (mb p q v)) (Bellman.floor v)

theorem triG {F : ℕ → Seq} {r : ℕ → ℝ} (h : ∀ t, Good (F t) (r t)) :
    Good (fun m => tri (fun t => F t m)) (three r) := ((h 0).add (h 1)).add (h 2)

theorem massG (hp : p ∈ ExactCells.D00) (hz : Cube z) (hq : NamesTable q z)
    (i : (Gp p).Player) (h : (Gp p).History) (t : ℕ) :
    Good (fun m => mb p q (node p i h m) t) (mass (Ip p) z i h t) := by
  have hw : Good (fun _ => wt p i t) ((Ip p).w i t : ℝ) := by
    have hh : 0 ≤ ((Ip p).w i t : ℝ) := by exact_mod_cast hp.1.valid.w_nonneg i t
    have he : value (Fraction.unpack (p (Nat.pair 4 (Nat.pair i t)))) = ((Ip p).w i t : ℝ) :=
      Fraction.value_unpack _
    rw [← he] at hh ⊢
    exact constG _ hh
  exact hw.mul (likG hp hz hq i h t)

theorem postG (hp : p ∈ ExactCells.D00) (hz : Cube z) (hq : NamesTable q z)
    (i : (Gp p).Player) (h : (Gp p).History) (t : ℕ) :
    Good (fun m => pb p q (node p i h m) t) (post (Ip p) z i h t) := by
  have hm := massG hp hz hq i h
  have hd := triG hm
  have hl : value (evidenceFloor (Ip p) i h) ≤ denom (Ip p) z i h := by
    have h0 := (hm 0).sound 0
    have h2 := (hm 2).sound 0
    have h1 : value (evidenceFloor (Ip p) i h) ≤ mass (Ip p) z i h 1 := by
      simp only [evidenceFloor, value_ofRat, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv,
        Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, mass, kern, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hp.1.valid.floor_noise i)) (by positivity)
    unfold denom three
    linarith [h0.1, h0.2.1, h2.1, h2.2.1]
  have he (m : ℕ) : value (Bellman.floor (node p i h m)) = value (evidenceFloor (Ip p) i h) :=
    Bellman.floor_spec p m 0 i h
  have hf := evidenceFloor_pos (Ip p) i h
  refine ⟨fun m => contains_ratio ((hm t).sound m) (hd.sound m) (by rw [he]; exact hf)
    (by rw [he]; exact hl), ?_⟩
  have ht := tends_ratio (hm t).lim hd.lim hf hl
  unfold Approaches ratio at ht
  unfold Approaches pb ratio
  simp only [Fraction.value_mul, Fraction.value_inv, Fraction.value_max, he]
  simp only [Fraction.value_mul, Fraction.value_inv, Fraction.value_max] at ht
  exact ht

def disc (p : Stream) := instanceDiscount (p (Nat.pair 3 0))
def remB (p : Stream) := exactBound (Fraction.sub Fraction.one (disc p))
def bonusB (p q : Stream) (v : Bellman.Node) :=
  times (times (exactBound (Fraction.inv (Fraction.nat Bonus.k))) (remB p)) (pb p q v 1)
def valB (q : Stream) (v : Bellman.Node) :=
  times twoB (coord q (valIdx v.1.player v.2) v.1.mode)
def partB (p q : Stream) (v : Bellman.Node) (a b : ℕ) :=
  let u := clampFraction (Fraction.unpack (p (Nat.pair 2 (Nat.pair v.1.player (v.1.join a b)))))
  times (tri (fun t => times (pb p q v t) (v.1.kernel p (coords q) v.2 b t)))
    (plus (times (remB p) (exactBound u))
      (times (exactBound (disc p)) (valB q (v.1, v.1.extend v.2 a b))))
def actB (p q : Stream) (v : Bellman.Node) (a : ℕ) :=
  sum (v.1.opps.map (partB p q v a))

theorem remG (p : Stream) : Good (fun _ => remB p) (1 - ((Gp p).δ : ℝ)) := by
  have he : value (Fraction.sub Fraction.one (disc p)) = 1 - ((Gp p).δ : ℝ) := by
    rw [Fraction.value_sub, Fraction.value_one, disc, instanceDiscount_value]; rfl
  rw [← he]
  apply constG
  rw [he]
  exact sub_nonneg.mpr (by exact_mod_cast (Gp p).δ_lt_one.le)

theorem bonusG (hp : p ∈ ExactCells.D00) (hz : Cube z) (hq : NamesTable q z)
    (i : (Gp p).Player) (h : (Gp p).History) :
    Good (fun m => bonusB p q (node p i h m)) (bonus (Ip p) z i h) := by
  simpa only [bonus, bonusB, lam, Gp, Ip, Fraction.value_inv, Fraction.value_nat, one_div] using
    ((constG (Fraction.inv (Fraction.nat Bonus.k)) (by simp)).mul (remG p)).mul (postG hp hz hq i h 1)

theorem valG (hz : Cube z) (hq : NamesTable q z) (i : (Gp p).Player) (h : (Gp p).History) :
    Good (fun m => valB q (node p i h m)) (vals z i h) :=
  twoG.mul (coordG hz hq (valIdx i (codeHist h)))

theorem actG (hp : p ∈ ExactCells.D00) (hz : Cube z) (hq : NamesTable q z)
    (i : (Gp p).Player) (h : (Gp p).History) (a : (Gp p).Act i) :
    Good (fun m => actB p q (node p i h m) a) (actVal (Ip p) z i h a) := by
  let L := opponents (actionCounts p) i
  let R (b : (Gp p).OppAction i) :=
    three (fun t => post (Ip p) z i h t * kern (Ip p) z i t h b) *
      ((1 - ((Gp p).δ : ℝ)) * ((Gp p).u i ((Gp p).join i a b) : ℝ) +
        ((Gp p).δ : ℝ) * vals z i (h ++ [(Gp p).join i a b]))
  let D := (Gp p).decodeOpp i
  have hg (b : ℕ) (hb : b ∈ L) :
      Good (fun m => partB p q (node p i h m) a b) (R (D b)) := by
    let j := (Gp p).join i a (D b)
    have hu : Good (fun _ => exactBound (clampFraction (Fraction.unpack
        (p (Nat.pair 2 (Nat.pair i (codeJoint j))))))) ((Gp p).u i j : ℝ) := by
      have he : value (clampFraction (Fraction.unpack (p (Nat.pair 2 (Nat.pair i (codeJoint j)))))) =
          ((Gp p).u i j : ℝ) := by rw [clampFraction_value, value_ofRat]; rfl
      rw [← he]
      apply constG
      rw [he]
      exact_mod_cast (Gp p).u_nonneg i j
    have hd : Good (fun _ => exactBound (disc p)) ((Gp p).δ : ℝ) := by
      have he : value (disc p) = ((Gp p).δ : ℝ) := instanceDiscount_value p
      rw [← he]
      apply constG
      rw [he]
      exact_mod_cast (Gp p).δ_nonneg
    have hk (t : ℕ) := (kerG hp hz hq i h (D b) t).same
      (fun m => EvalContext.kernel_spec p (coords q) m 0 i h b t)
    have ht := triG (fun t => (postG hp hz hq i h t).mul (hk t))
    have hh := ht.mul (((remG p).mul hu).add (hd.mul (valG hz hq i (h ++ [j]))))
    simp only [partB, node, ctx, valB]
    have he (m : ℕ) : (EvalContext.ofInput p m i 0).extend (codeHist h) a b =
        codeHist (h ++ [j]) := EvalContext.extend_spec p m 0 i h a hb
    have hu' (m : ℕ) : (EvalContext.ofInput p m i 0).join a b = codeJoint j :=
      EvalContext.join_spec p m 0 i a hb
    simp only [he, hu']
    simp only [node, ctx, valB, j, D] at hh
    exact hh
  have he : (L.map D).Perm (Finset.univ : Finset ((Gp p).OppAction i)).toList := opponents_perm p i
  have hs : Good (fun m => sum (L.map (partB p q (node p i h m) a))) (L.map (R ∘ D)).sum :=
    ⟨fun m => contains_sum _ _ _ (fun b hb => (hg b hb).sound m),
      tends_sum _ _ _ (fun b hb => (hg b hb).lim)⟩
  rw [← List.map_map, (he.map R).sum_eq, Finset.sum_map_toList] at hs
  exact hs

def prB (q : Stream) (v : Bellman.Node) (a : ℕ) :=
  coords q (v.1.coordinate v.1.player v.2 a)
def costB (p q : Stream) (v : Bellman.Node) (a : ℕ) :=
  times (times twoB (bonusB p q v)) (prB q v a)
def totalB (v : Bellman.Node) (F : ℕ → Bounds) := sum (v.1.acts.map F)
def checkB (p q : Stream) (v : Bellman.Node) (a tag : ℕ) :=
  let X := prB q v
  let Y := actB p q v
  let Z := costB p q v
  let A := totalB v (fun b => times (X b) (Y b))
  if tag = 1 then absB (minus (totalB v X) oneB)
  else if tag = 2 then absB (minus (valB q v) (minus (plus A (bonusB p q v))
    (times (bonusB p q v) (totalB v (fun b => times (X b) (X b))))))
  else minus (minus (Y a) (Z a)) (minus A (totalB v (fun b => times (X b) (Z b))))

theorem totalG (i : (Gp p).Player) (h : (Gp p).History) (F : ℕ → ℕ → Bounds)
    (r : (Gp p).Act i → ℝ)
    (hf : ∀ a : (Gp p).Act i, Good (F a) (r a)) :
    Good (fun m => totalB (node p i h m) (fun a => F a m)) (∑ a, r a) := by
  let L := List.range ((actionCounts p).getD i 0)
  let D := (Gp p).decodeAct i
  have hg (a : ℕ) (ha : a ∈ L) : Good (F a) (r (D a)) := by
    have he : (D a : ℕ) = a := Nat.mod_eq_of_lt (by
      have hh := List.mem_range.mp ha
      rw [actionCounts_getD p i] at hh
      exact hh)
    simpa only [he] using hf (D a)
  have he : (L.map D).Perm (Finset.univ : Finset ((Gp p).Act i)).toList := range_act_perm p i
  have hs : Good (fun m => sum (L.map (fun a => F a m))) (L.map (r ∘ D)).sum :=
    ⟨fun m => contains_sum _ _ _ (fun b hb => (hg b hb).sound m),
      tends_sum _ _ _ (fun b hb => (hg b hb).lim)⟩
  rw [← List.map_map, (he.map r).sum_eq, Finset.sum_map_toList] at hs
  exact hs

theorem checkG (hp : p ∈ ExactCells.D00) (hz : Cube z) (hq : NamesTable q z)
    (i : (Gp p).Player) (h : (Gp p).History) (a : (Gp p).Act i) (tag : ℕ) :
    OK (fun m => checkB p q (node p i h m) a tag) (test (Ip p) z i h a tag) := by
  have X (b : (Gp p).Act i) : Good (fun m => prB q (node p i h m) b) (prob z i h b) :=
    coordG hz hq (2 * canonIdx i h b)
  have Y := actG hp hz hq i h
  have K := bonusG hp hz hq i h
  have Z (b : (Gp p).Act i) : Good (fun m => costB p q (node p i h m) b)
      (2 * bonus (Ip p) z i h * prob z i h b) := (twoG.mul K).mul (X b)
  have H := totalG i h (fun b m => times (prB q (node p i h m) b) (actB p q (node p i h m) b))
    _ (fun b => (X b).mul (Y b))
  by_cases h1 : tag = 1
  · simp only [checkB, test, h1, ite_true]
    exact ((totalG i h (fun b m => prB q (node p i h m) b) _ X).ok.sub oneG.ok).ab
  by_cases h2 : tag = 2
  · simp only [checkB, test, h1, h2, ite_false, ite_true]
    have S := totalG i h (fun b m => times (prB q (node p i h m) b) (prB q (node p i h m) b))
      _ (fun b => (X b).mul (X b))
    rw [mul_sub, mul_one, ← add_sub_assoc]
    exact ((valG hz hq i h).ok.sub ((H.add K).ok.sub (K.mul S).ok)).ab
  · simp only [checkB, test, h1, h2, ite_false, score, mul_sub, Finset.sum_sub_distrib]
    have T := totalG i h (fun b m => times (prB q (node p i h m) b) (costB p q (node p i h m) b))
      _ (fun b => (X b).mul (Z b))
    exact ((Y a).ok.sub (Z a).ok).sub (H.ok.sub T.ok)

theorem rp : Runs evenPart :=
  Program.readAt (reader := fun g n => g n) Program.read (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

theorem rq : Runs oddPart := Program.readAt (reader := fun g n => g n) Program.read Hilbert.prim_oddIndex

theorem rc : Runs (fun g (v : ℕ × ℕ) => coord (oddPart g) v.1 v.2) := by
  unfold coord
  have res := Program.map prim_pointBoundsFromValue (Program.pair
    (Program.readAt rq (Primrec₂.natPair.comp Primrec.fst Primrec.snd)) (Program.pure Primrec.snd))
  exact res

theorem rcoords : Runs (fun g => coords (oddPart g)) := by
  unfold coords
  have res := Program.comp rc (Program.pure ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst).pair Primrec.snd))
  exact res

theorem rdisc : Runs (fun g (_ : ℕ) => disc (evenPart g)) := by
  unfold disc
  have res := Program.map prim_instanceDiscount (Program.readAt rp (Primrec.const (α := ℕ) (Nat.pair 3 0)))
  exact res

theorem rrem : Runs (fun g (_ : ℕ) => remB (evenPart g)) := by
  unfold remB
  have res := Program.map prim_exactBound (Program.map₂ Fraction.prim_sub (Program.constant Fraction.one) rdisc)
  exact res

theorem rmb : Runs (fun g (u : Bellman.Node × ℕ) => mb (evenPart g) (oddPart g) u.1 u.2) := by
  have hv := Primrec.fst (α := Bellman.Node) (β := ℕ)
  have hi := EvalContext.prim_player.comp (Primrec.fst.comp hv)
  have hw := Program.readAt rp (Primrec₂.natPair.comp (Primrec.const 4)
    (Primrec₂.natPair.comp hi Primrec.snd))
  unfold mb wt
  have res := Program.map₂ prim_times (Program.map (prim_exactBound.comp Fraction.prim_unpack) hw)
    (Program.comp (EvalContext.runs_likelihood rp rcoords) (Program.pure
      ((Primrec.fst.comp hv).pair ((Primrec.snd.comp hv).pair Primrec.snd))))
  exact res

theorem rtri {α : Type} [Primcodable α] {F : Stream → α → ℕ → Bounds}
    (h : Runs (fun g (u : α × ℕ) => F g u.1 u.2)) :
    Runs (fun g u => tri (F g u)) :=
  Program.map₂ prim_plus (Program.map₂ prim_plus
    (Program.comp h (Program.pure (Primrec.id.pair (Primrec.const 0))))
    (Program.comp h (Program.pure (Primrec.id.pair (Primrec.const 1)))))
    (Program.comp h (Program.pure (Primrec.id.pair (Primrec.const 2))))

theorem rpb : Runs (fun g (u : Bellman.Node × ℕ) => pb (evenPart g) (oddPart g) u.1 u.2) := by
  unfold pb
  have res := Program.map prim_ratio (Program.pair rmb (Program.pair
    (Program.comp (rtri (F := fun g => mb (evenPart g) (oddPart g)) rmb) (Program.pure Primrec.fst))
    (Program.pure (Bellman.prim_floor.comp Primrec.fst))))
  exact res

theorem rbonus : Runs (fun g v => bonusB (evenPart g) (oddPart g) v) := by
  unfold bonusB
  have res := Program.map₂ prim_times (Program.map₂ prim_times (Program.constant (exactBound (Fraction.inv (Fraction.nat Bonus.k))))
    (Program.comp rrem (Program.constant 0)))
    (Program.comp rpb (Program.pure (Primrec.id.pair (Primrec.const 1))))
  exact res

theorem pval : Primrec₂ valIdx :=
  Primrec₂.mk (Hilbert.prim_oddIndex.comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd))

theorem rval : Runs (fun g v => valB (oddPart g) v) := by
  unfold valB
  have res := Program.map₂ prim_times (Program.constant twoB) (Program.comp rc (Program.pure
    ((pval.comp (EvalContext.prim_player.comp Primrec.fst) Primrec.snd).pair
      (EvalContext.prim_mode.comp Primrec.fst))))
  exact res

abbrev Input := Bellman.Node × ℕ
abbrev PartIn := Input × ℕ

theorem rpred : Runs (fun g (u : PartIn) => tri (fun t =>
    times (pb (evenPart g) (oddPart g) u.1.1 t)
      (u.1.1.1.kernel (evenPart g) (coords (oddPart g)) u.1.1.2 u.2 t))) := by
  have hv := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst (α := PartIn) (β := ℕ)))
  have res := Program.map₂ prim_times (Program.comp rpb (Program.pure (hv.pair Primrec.snd)))
    (Program.comp (EvalContext.runs_kernel rp rcoords) (Program.pure
      ((Primrec.fst.comp hv).pair ((Primrec.snd.comp hv).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))))
  exact rtri (α := PartIn) (F := fun g u t => times (pb (evenPart g) (oddPart g) u.1.1 t) (u.1.1.1.kernel (evenPart g) (coords (oddPart g)) u.1.1.2 u.2 t)) res

theorem ract : Runs (fun g (u : Input) => actB (evenPart g) (oddPart g) u.1 u.2) := by
  have hv := Primrec.fst.comp (Primrec.fst (α := Input) (β := ℕ))
  have hi := Primrec.fst.comp hv
  have ha := Primrec.snd.comp (Primrec.fst (α := Input) (β := ℕ))
  have hj := EvalContext.prim_join.comp (hi.pair (ha.pair Primrec.snd))
  have hg := EvalContext.prim_extend.comp (hi.pair ((Primrec.snd.comp hv).pair (ha.pair Primrec.snd)))
  have hu := Program.map (prim_exactBound.comp (prim_clampFraction.comp Fraction.prim_unpack))
    (Program.readAt rp (Primrec₂.natPair.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (EvalContext.prim_player.comp hi) hj)))
  have hterm := Program.map₂ prim_times rpred (Program.map₂ prim_plus
    (Program.map₂ prim_times (Program.comp rrem (Program.constant 0)) hu)
    (Program.map₂ prim_times (Program.map prim_exactBound (Program.comp rdisc (Program.constant 0)))
      (Program.comp rval (Program.pure (hi.pair hg)))))
  unfold actB partB
  have res := Program.map prim_sum (Program.listMap (Program.pure
    (EvalContext.prim_opps.comp (Primrec.fst.comp Primrec.fst))) hterm)
  exact res

theorem rpr : Runs (fun g (u : Input) => prB (oddPart g) u.1 u.2) := by
  unfold prB
  have res := Program.comp rcoords (Program.pure (EvalContext.prim_coordinate.comp
    ((Primrec.fst.comp Primrec.fst).pair
      ((EvalContext.prim_player.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))))
  exact res

theorem rcost : Runs (fun g (u : Input) => costB (evenPart g) (oddPart g) u.1 u.2) := by
  unfold costB
  have res := Program.map₂ prim_times (Program.map₂ prim_times (Program.constant twoB)
    (Program.comp rbonus (Program.pure Primrec.fst))) rpr
  exact res

theorem rtotal {F : Stream → Bellman.Node → ℕ → Bounds}
    (hf : Runs (fun g (u : Input) => F g u.1 u.2)) :
    Runs (fun g v => totalB v (F g v)) :=
  Program.map prim_sum (Program.listMap (Program.pure (EvalContext.prim_acts.comp Primrec.fst)) hf)

abbrev Query := Input × ℕ
theorem rcheck : Runs (fun g (u : Query) =>
    checkB (evenPart g) (oddPart g) u.1.1 u.1.2 u.2) := by
  have v := Program.pure (Primrec.fst.comp (Primrec.fst (α := Input) (β := ℕ)))
  have A := Program.comp (rtotal (F := fun g w b => times (prB (oddPart g) w b) (actB (evenPart g) (oddPart g) w b)) (Program.map₂ prim_times rpr ract)) v
  have S := Program.comp (rtotal (F := fun g w b => times (prB (oddPart g) w b) (prB (oddPart g) w b)) (Program.map₂ prim_times rpr rpr)) v
  have T := Program.comp (rtotal (F := fun g w b => times (prB (oddPart g) w b) (costB (evenPart g) (oddPart g) w b)) (Program.map₂ prim_times rpr rcost)) v
  have K := Program.comp rbonus v
  have F := Program.map prim_absB (Program.map₂ prim_minus (Program.comp (rtotal rpr) v)
    (Program.constant oneB))
  have E := Program.map prim_absB (Program.map₂ prim_minus (Program.comp rval v)
    (Program.map₂ prim_minus (Program.map₂ prim_plus A K) (Program.map₂ prim_times K S)))
  have D := Program.map₂ prim_minus (Program.comp (Program.map₂ prim_minus ract rcost)
    (Program.pure Primrec.fst)) (Program.map₂ prim_minus A T)
  unfold checkB
  have res := Program.map (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1))
    (Primrec.fst.comp Primrec.snd) (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 2))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (Program.pair (Program.pure Primrec.snd) (Program.pair F (Program.pair E D)))
  exact res

def prep (s : List ℕ) (j m : ℕ) : Input :=
  let i := j.unpair.1 % s.length
  ((((s, m), i, 0), historyCode s j.unpair.2.unpair.1), j.unpair.2.unpair.2 % s.getD i 0)

theorem pprep : Primrec (fun u : List ℕ × ℕ × ℕ => prep u.1 u.2.1 u.2.2) := by
  let s := Primrec.fst (α := List ℕ) (β := ℕ × ℕ)
  let j := Primrec.fst.comp (Primrec.snd (α := List ℕ) (β := ℕ × ℕ))
  let i := Primrec.nat_mod.comp (primLeft.comp j) (Primrec.list_length.comp s)
  exact (((s.pair (Primrec.snd.comp Primrec.snd)).pair (i.pair (Primrec.const 0))).pair
    (prim_historyCode.comp s (primLeft.comp (primRight.comp j)))).pair
      (Primrec.nat_mod.comp (primRight.comp (primRight.comp j)) ((Primrec.list_getD 0).comp s i))

def canonB (s : List ℕ) (j : ℕ) :=
  if j % 2 = 0 then 2 * canonicalIndexCode s (j / 2)
  else valIdx ((j / 2).unpair.1 % s.length) (historyCode s (j / 2).unpair.2)

theorem pcanon : Primrec₂ canonB := by
  let s := Primrec.fst (α := List ℕ) (β := ℕ)
  let j := Primrec.snd (α := List ℕ) (β := ℕ)
  let r := Primrec.nat_div.comp j (Primrec.const 2)
  exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp j (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_mul.comp (Primrec.const 2) (prim_canonicalIndexCode.comp s r))
    (pval.comp (Primrec.nat_mod.comp (primLeft.comp r) (Primrec.list_length.comp s))
      (prim_historyCode.comp s (primRight.comp r))))

def result (g : Stream) (u : ℕ × ℕ) :=
  let p := evenPart g
  let q := oddPart g
  let j := u.1.unpair.2
  let s := actionCounts p
  let v := prep s j u.2
  if u.1.unpair.1 = 0 then absB (minus (coord q j u.2) (coord q (canonB s j) u.2))
  else checkB p q v.1 v.2 u.1.unpair.1

theorem rresult : Runs result := by
  have s := Program.comp (runs_actionCounts rp) (Program.constant (α := ℕ × ℕ) 0)
  have j := Program.pure (primRight.comp (Primrec.fst (α := ℕ) (β := ℕ)))
  have m := Program.pure (Primrec.snd (α := ℕ) (β := ℕ))
  have t := Program.pure (primLeft.comp (Primrec.fst (α := ℕ) (β := ℕ)))
  have F := Program.map prim_absB (Program.map₂ prim_minus (Program.comp rc (Program.pair j m))
    (Program.comp rc (Program.pair (Program.map₂ pcanon s j) m)))
  have D := Program.comp rcheck (Program.pair (Program.map pprep (Program.pair s (Program.pair j m))) t)
  unfold result
  have res := Program.map (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) (Program.pair t (Program.pair F D))
  exact res

theorem resultG (hp : p ∈ ExactCells.D00) (hz : Cube z) (hq : NamesTable q z) (k : ℕ) :
    OK (fun m => result (pairStream p q) (k,m)) (f p z k) := by
  let j := k.unpair.2
  let i := (Gp p).decodePlayer j.unpair.1
  let h := (Gp p).decodeHist j.unpair.2.unpair.1
  let a := (Gp p).decodeAct i j.unpair.2.unpair.2
  have he : canonB (actionCounts p) j = canon (Gp p) j := by
    simp only [canonB, canon, canonicalIndexCode_spec, actionCounts_length, historyCode_spec]
    rfl
  have hv (m : ℕ) : prep (actionCounts p) j m = (node p i h m, (a : ℕ)) := by
    unfold prep
    rw [actionCounts_length, historyCode_spec]
    change ((((actionCounts p, m), (i : ℕ), 0), codeHist h), j.unpair.2.unpair.2 % (actionCounts p).getD i 0) = _
    rw [actionCounts_getD p i]
    rfl
  dsimp only [j] at he hv
  by_cases ht : k.unpair.1 = 0
  · simp only [result, f, even_pair, odd_pair, ht, ite_true]
    rw [← he]
    exact ((coordG hz hq j).ok.sub (coordG hz hq (canonB (actionCounts p) j)).ok).ab
  · simp only [result, f, even_pair, odd_pair, ht, ite_false, hv]
    exact checkG hp hz hq i h a _

theorem realize : ∃ c : OCode, ∀ p ∈ ExactCells.D00, ∀ z, Cube z →
    ∀ q, NamesTable q z → ∃ v, Realizes c (pairStream p q) v ∧ NamesTable v (f p z) := by
  let pred (g : Stream) (u : ℕ × ℕ) := rejects (result g (u.1.unpair.1,u.2)) u.1.unpair.2
  have hr := Program.comp rresult (Program.pure
    ((primLeft.comp (Primrec.fst (α := ℕ) (β := ℕ))).pair Primrec.snd))
  have ht := Program.map₂ prim_rejects hr (Program.pure (primRight.comp Primrec.fst))
  obtain ⟨search, hs⟩ := Program.find (pred := pred) ht
  obtain ⟨read, hd⟩ := Program.map (Fraction.prim_pack.comp Primrec.fst) hr
  refine ⟨.comp read (.pair P4.OracleCodes.Proof.identity search), fun p hp z hz q hq => ?_⟩
  let g := pairStream p q
  have hex (j : ℕ) : ∃ m, m ∈ search.eval g j := by
    have H := resultG hp hz hq j.unpair.1
    have hw := H.lim.2.sub H.lim.1
    rw [sub_self] at hw
    obtain ⟨m, hm⟩ := (hw.eventually (gt_mem_nhds (by positivity : 0 < (1/2 : ℝ)^j.unpair.2))).exists
    have hh : decide (pred g (j,m) = 0) = true := decide_eq_true ((rejects_iff _ _).mpr (le_of_lt hm))
    obtain ⟨v, hv, _⟩ := Nat.rfind_min' (p := fun k => decide (pred g (j,k) = 0)) hh
    exact ⟨v, by rw [hs]; exact hv⟩
  choose v hv using hex
  refine ⟨fun j => Fraction.pack (result g (j.unpair.1,v j)).1, ?_, ?_⟩
  · intro j
    rw [P4.OracleCodes.Proof.eval_comp, P4.OracleCodes.Proof.eval_pair, P4.OracleCodes.Proof.eval_identity, Part.bind_some,
      Part.eq_some_iff.mpr (hv j), Part.map_some, Part.bind_some]
    exact Part.eq_some_iff.mp (hd g (j,v j))
  · intro k n
    have hh := hv (Nat.pair k n)
    rw [hs] at hh
    have hw := (rejects_iff _ _).mp (of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hh)).symm)
    simp only [Nat.unpair_pair] at hw ⊢
    rw [Fraction.value_pack]
    have H := (resultG hp hz hq k).sound (v (Nat.pair k n))
    exact abs_le.mpr ⟨by linarith [H.2], by linarith [H.1, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]⟩

end
end Aux_target

theorem target : ∃ (c : OCode) (f : (ℕ → ℕ) → (ℕ → ℝ) → ℕ → ℝ),
    (∀ p ∈ P4.ExactCells.D00, ∀ z : ℕ → ℝ, (∀ m, 0 ≤ z m ∧ z m ≤ 1) →
      ∀ q, NamesTable q z → ∃ v, Realizes c (pairStream p q) v ∧ NamesTable v (f p z)) ∧
    ∀ p ∈ P4.ExactCells.D00, ∀ z : ℕ → ℝ, (∀ m, 0 ≤ z m ∧ z m ≤ 1) →
      ((∀ k, f p z k ≤ 0) ↔
        ∃ (x : Profile (decodeInstance p).G)
          (W : (decodeInstance p).G.Player → (decodeInstance p).G.History → ℝ),
          Reg (decodeInstance p) x W ∧ z = table (decodeInstance p).G x W) := by
  obtain ⟨c, hc⟩ := Aux_target.realize
  exact ⟨c, Aux_target.f, hc, fun _ hp _ hz => Aux_target.zero_iff hp hz⟩


end ZeroSet

namespace Search

open P4.TreeReduction P4.TreeReduction.Proof
open ZeroSet

variable [Bonus]

theorem cube {I : Instance} {x : Profile I.G} {W : I.G.Player → I.G.History → ℝ}
    (hw : Reg I x W) (m : ℕ) :
    0 ≤ table I.G x W m ∧ table I.G x W m ≤ 1 := by
  unfold table
  split
  · exact table_cube x _
  · have h := hw (I.G.decodePlayer (m / 2).unpair.1) (I.G.decodeHist (m / 2).unpair.2)
    exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

def evenQuery (n : ℕ) : ℕ :=
  Nat.pair (2 * (tableQuery n).unpair.1) (tableQuery n).unpair.2

theorem prim_evenQuery : Primrec evenQuery := by
  open P4.Representations.Proof in
    exact Primrec₂.natPair.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (primLeft.comp prim_tableQuery))
      (primRight.comp prim_tableQuery)

theorem profileName {G : Game} {x : Profile G} {W : G.Player → G.History → ℝ}
    {v : ℕ → ℕ} (hv : NamesTable v (table G x W)) :
    NamesProfile G (v ∘ evenQuery) x := by
  intro i h a n
  simpa [evenQuery, tableQuery_canon, table] using hv (2 * canonIdx i h a) n

theorem solve : (SolProblem P4.ExactCells.D00 (1 / (Bonus.k : ℚ))).Computable := by
  classical
  obtain ⟨c, f, hf, hz⟩ := ZeroSet.target
  have he (p : ℕ → ℕ) (hp : p ∈ ExactCells.D00) :
      ∃ (x : Profile (decodeInstance p).G)
        (W : (decodeInstance p).G.Player → (decodeInstance p).G.History → ℝ),
        Reg (decodeInstance p) x W :=
    (Exists.target _ hp.1.valid).1
  choose x W hw using he
  let r (p : ℕ → ℕ) := if hp : p ∈ ExactCells.D00 then
    table (decodeInstance p).G (x p hp) (W p hp) else fun _ => 0
  have hr (p : ℕ → ℕ) (hp : p ∈ ExactCells.D00) :
      r p = table (decodeInstance p).G (x p hp) (W p hp) := dite_eq_left hp
  obtain ⟨b, hb⟩ := UniqueZeroInHilbertCubeIsComputable.target ExactCells.D00 c f r hf
    (by
      intro p hp
      rw [hr p hp]
      exact ⟨cube (hw p hp), (hz p hp _ (cube (hw p hp))).mpr
        ⟨x p hp, W p hp, hw p hp, rfl⟩⟩)
    (by
      intro p hp z hc hzero
      obtain ⟨y, V, hy, rfl⟩ := (hz p hp z hc).mp hzero
      obtain ⟨ey, eV⟩ := Unique.target _
        hp.1 hp.2 y (x p hp) V (W p hp) hy (hw p hp)
      rw [hr p hp, ey, eV])
  obtain ⟨j, _, hj⟩ := ExactCells.Proof.primitiveCode (Primrec.nat_iff.mp prim_evenQuery)
  refine ⟨.comp b j, fun p hp => ?_⟩
  obtain ⟨v, hv, hn⟩ := hb p hp
  rw [hr p hp] at hn
  refine ⟨v ∘ evenQuery, fun n => ?_, x p hp,
    (Exists.target _ hp.1.valid).2
      _ _ (hw p hp), profileName hn⟩
  rw [P4.OracleCodes.Proof.eval_comp, hj, Part.bind_some]
  exact hv _

end Search

/-- For every rational `ε > 0` one oracle code computes, from every name of a sample-free standard instance, a name of one
complete profile that is `ε`-optimal at all histories. -/
theorem target : ∀ ε : ℚ, 0 < ε → (SolProblem P4.ExactCells.D00 ε).Computable := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  letI : Bonus := ⟨n + 1, n.succ_pos⟩
  obtain ⟨c, hc⟩ := Search.solve
  refine ⟨c, fun p hp => ?_⟩
  obtain ⟨q, hq, x, hx, hname⟩ := hc p hp
  refine ⟨q, hq, x, fun i h => (hx i h).trans ?_, hname⟩
  have : (1 / ((n + 1 : ℕ) : ℚ)) ≤ ε := by push_cast; exact hn.le
  exact_mod_cast this

end P4.SampleFreeSelectionIsComputableAtEveryTolerance
