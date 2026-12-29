import Library.P4.Hard.ExactCells

namespace P4.RegularizedSolutionExistsAndIsRobustlyOptimal

open P4

/-- `x` with values `W` is an exact solution when player `i` gets the extra stage reward
`(1/128) * posterior(noise) * (1 - sum of squares of the own mixed action)`. -/
def Reg (I : Instance) (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ) : Prop :=
  ∀ (i : I.G.Player) (h : I.G.History),
    let κ : ℝ := (1 / 128) * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1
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
  (1 / 128) * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1

def bonus (x : Profile I.G) (i : I.G.Player) (h : I.G.History) : ℝ :=
  coeff x i h * (1 - ∑ a, (x i).prob h a ^ 2)

theorem coeff_bounds (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :
    0 ≤ coeff x i h ∧ coeff x i h ≤ (1 / 128) * (1 - (I.G.δ : ℝ)) := by
  obtain ⟨hn, hs, _⟩ := P4.BayesSpine.main_result.2.2.2.1 I v x i h
  have hp : I.posterior x i h 1 ≤ 1 := hs.tsum_eq ▸ hs.summable.le_tsum 1 (fun t _ => hn t)
  have hd : 0 ≤ (1 / 128 : ℝ) * (1 - (I.G.δ : ℝ)) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (discount_lt_one I).le)
  exact ⟨mul_nonneg hd (hn 1), mul_le_of_le_one_right hd hp⟩

theorem bonus_bounds (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :
    0 ≤ bonus x i h ∧ bonus x i h ≤ (1 / 128) * (1 - (I.G.δ : ℝ)) := by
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
    (W : I.G.Player → I.G.History → ℝ) (hw : Reg I x W) : x ∈ I.Sol eTol := by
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
      W i g ≤ I.VN x i (x i) n g + (1 / 128) + 2 * (I.G.δ : ℝ) ^ n := by
    induction n generalizing g with
    | zero => simp [Instance.VN]; linarith [(hw i g).2.1]
    | succ n ih =>
      have he : W i g = average i (x i) g (actionValue x i g (W i)) + bonus x i g :=
        (hw i g).2.2.1
      have ha := avg_le v x i g (x i) (F := W i) (H := I.VN x i (x i) n)
        (r := 1 / 128 + 2 * (I.G.δ : ℝ) ^ n) (fun b => by linarith [ih b])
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
  have hl : W i h ≤ u + 1 / 128 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using ((discount_limit I).const_mul 2).const_add (u + 1 / 128))
    exact Eventually.of_forall fun n => by linarith only [(ht n).2.1, lower n h]
  change I.Vstar x i h - I.V x i (x i) h ≤ ((eTol : ℝ) : EReal)
  rw [← vstar_coe v, hv, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  norm_num [eTol]
  linarith

end
end Aux_target

theorem target : ∀ (I : Instance), I.Valid →
    (∃ (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ), Reg I x W) ∧
    ∀ (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ), Reg I x W → x ∈ I.Sol eTol := by
  intro I v
  exact ⟨Aux_target.exists_reg v, Aux_target.robust v⟩

