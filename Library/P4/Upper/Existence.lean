import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value
import Library.P4.Reflective.ROTotalTotality
import Library.P4.Model.Representations


namespace P4.Existence

/-!
# Existence — totality: every valid instance has an exact solution

`UExistenceZeroStatement` (U.8), `UTotalityStatement` (U.1) and the four `BCellTotalStatement`s
(B.xx.0) are the frozen targets of `Library/P4/Targets.lean`, unchanged.  The extra conjunct is the
form every later reduction uses: on any domain inside MAIN and at any tolerance `ε ≥ 0` the
selection problem is total, i.e. every promised name has a solution **with a name**.

No hypothesis: in particular no fixed-point theorem is assumed.  Brouwer's theorem for the cube is
available as `P4.ROTotalTotality.main_result.2`.
-/

open P4

/-- On every domain inside MAIN and at every tolerance `ε ≥ 0`, each promised instance name has a
named `ε`-solution. -/
def MainNamedTotalStatement : Prop :=
  ∀ D : Set (ℕ → ℕ), D ⊆ MAIN → ∀ ε : ℚ, 0 ≤ ε → (SolProblem D ε).Total

/-- U.8 ∧ U.1 ∧ named totality on subdomains of MAIN ∧ B.00.0 ∧ B.0e.0 ∧ B.10.0 ∧ B.1e.0. -/
def ExistStatement : Prop :=
  UExistenceZeroStatement ∧ UTotalityStatement ∧ MainNamedTotalStatement ∧
  BCellTotalStatement 0 0 ∧ BCellTotalStatement 0 eTol ∧
  BCellTotalStatement 1 0 ∧ BCellTotalStatement 1 eTol

namespace Proof

open scoped BigOperators Topology
open Filter Set

noncomputable section

abbrev Block (G : Game) := G.Player × G.History

/-- A policy coordinate is one probability simplex for each player and history. -/
def simplexSet (α : Type) [Fintype α] : Set (α → ℝ) :=
  {y | (∀ a, 0 ≤ y a) ∧ ∑ a, y a = 1}

abbrev Simplex (α : Type) [Fintype α] := ↥(simplexSet α)

instance (α : Type) [Fintype α] : CoeFun (Simplex α) (fun _ => α → ℝ) :=
  ⟨Subtype.val⟩

theorem simplex_bounds {α : Type} [Fintype α] (y : Simplex α) (a : α) :
    0 ≤ y a ∧ y a ≤ 1 := by
  refine ⟨y.2.1 a, ?_⟩
  have hs : ∑ j, y j = 1 := y.2.2
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => y.2.1 j) (Finset.mem_univ a)

instance (α : Type) [Fintype α] : CompactSpace (Simplex α) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (0 : α → ℝ)) (b := 1)).of_isClosed_subset
  · have he : simplexSet α = (⋂ a : α, {y : α → ℝ | 0 ≤ y a}) ∩ {y : α → ℝ | ∑ a, y a = 1} := by
      ext y
      simp only [simplexSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [he]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)
  · intro y hy
    exact ⟨fun a => (simplex_bounds ⟨y, hy⟩ a).1, fun a => (simplex_bounds ⟨y, hy⟩ a).2⟩

abbrev Coordinates (G : Game) := (c : Block G) → Simplex (G.Act c.1)

instance (G : Game) (i : G.Player) : Nonempty (G.Act i) :=
  ⟨⟨0, by have := G.two_le_nA i; omega⟩⟩

def profile {G : Game} (z : Coordinates G) : Profile G :=
  fun i => ⟨fun h a => z (i, h) a, fun h => (z (i, h)).2.1, fun h => (z (i, h)).2.2⟩

theorem continuous_prob {G : Game} (i : G.Player) (h : G.History) (a : G.Act i) :
    Continuous (fun z : Coordinates G => (profile z i).prob h a) :=
  (continuous_apply a).comp (continuous_subtype_val.comp (continuous_apply (i, h)))

theorem continuous_eval {G : Game} {i : G.Player} (T : DTree G i) (b : G.OppAction i) :
    Continuous (fun z : Coordinates G => T.eval (profile z) b) := by
  induction T with
  | leaf b' =>
    classical
    simp only [DTree.eval]
    exact continuous_const
  | coin q hq lo hi hlo hhi =>
    exact (continuous_const.mul hlo).add (continuous_const.mul hhi)
  | sample j g kids ih =>
    exact continuous_finsetSum _ fun a _ => (continuous_prob j g a).mul (ih a)

variable {I : Instance}

theorem continuous_kernel (i : I.G.Player) (t : ℕ) (h : I.G.History)
    (b : I.G.OppAction i) :
    Continuous (fun z : Coordinates I.G => I.kernel (profile z) i t h b) := by
  match t with
  | 0 => exact continuous_finsetProd _ fun j _ => continuous_prob j.1 h (b j)
  | 1 => exact continuous_const
  | n + 2 => exact continuous_eval (I.tree i n h) b

theorem kernel_bounds (x : Profile I.G) (i : I.G.Player) (t : ℕ)
    (h : I.G.History) (b : I.G.OppAction i) :
    0 ≤ I.kernel x i t h b ∧ I.kernel x i t h b ≤ 1 := by
  obtain ⟨hn, hs⟩ := P4.BayesSpine.main_result.2.2.1 I x i t h
  exact ⟨hn b, hs ▸ Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ b)⟩

theorem lik_bounds (x : Profile I.G) (i : I.G.Player) (t : ℕ) (h : I.G.History) :
    0 ≤ I.lik x i t h ∧ I.lik x i t h ≤ 1 :=
  ⟨Finset.prod_nonneg fun s _ => (kernel_bounds x i t (h.take s) (I.G.opp i (h.get s))).1,
    Finset.prod_le_one₀ (fun s _ => (kernel_bounds x i t (h.take s) (I.G.opp i (h.get s))).1)
      (fun s _ => (kernel_bounds x i t (h.take s) (I.G.opp i (h.get s))).2)⟩

theorem continuous_pred (valid : I.Valid) (i : I.G.Player) (h : I.G.History)
    (b : I.G.OppAction i) :
    Continuous (fun z : Coordinates I.G => I.pred (profile z) i h b) := by
  let weight (z : Coordinates I.G) (t : ℕ) := (I.w i t : ℝ) * I.lik (profile z) i t h
  have hw (t : ℕ) : 0 ≤ (I.w i t : ℝ) := by exact_mod_cast valid.w_nonneg i t
  have hn (z : Coordinates I.G) (t : ℕ) : 0 ≤ weight z t :=
    mul_nonneg (hw t) (lik_bounds (profile z) i t h).1
  have hb (z : Coordinates I.G) (t : ℕ) : weight z t ≤ (I.w i t : ℝ) :=
    mul_le_of_le_one_right (hw t) (lik_bounds (profile z) i t h).2
  have hc (t : ℕ) : Continuous (fun z => weight z t) :=
    continuous_const.mul (continuous_finsetProd (Finset.univ : Finset (Fin h.length)) fun s _ =>
      continuous_kernel i t (h.take s) (I.G.opp i (h.get s)))
  have hz : Continuous (fun z : Coordinates I.G => I.Z (profile z) i h) :=
    continuous_tsum hc (valid.w_sum i).summable fun t z => by
      change ‖weight z t‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (hn z t)]
      exact hb z t
  let : Nonempty (I.G.OppAction i) := ⟨fun j => Classical.choice inferInstance⟩
  have hcard : 0 < (Fintype.card (I.G.OppAction i) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (I.G.OppAction i))
  have hzpos (z : Coordinates I.G) : 0 < I.Z (profile z) i h :=
    (mul_pos (by norm_num) (pow_pos (inv_pos.mpr hcard) _)).trans_le
      (P4.BayesSpine.main_result.1 I valid (profile z) i h)
  let numerator (z : Coordinates I.G) (t : ℕ) := weight z t * I.kernel (profile z) i t h b
  have hnum : Continuous (fun z => ∑' t, numerator z t) :=
    continuous_tsum (fun t => (hc t).mul (continuous_kernel i t h b))
      (valid.w_sum i).summable fun t z => by
        obtain ⟨hk0, hk1⟩ := kernel_bounds (profile z) i t h b
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn z t) hk0)]
        exact (mul_le_of_le_one_right (hn z t) hk1).trans (hb z t)
  convert hnum.div hz (fun z => (hzpos z).ne') using 1
  funext z
  change (∑' t, weight z t / I.Z (profile z) i h * I.kernel (profile z) i t h b) =
    (∑' t, numerator z t) / I.Z (profile z) i h
  rw [← tsum_div_const]
  exact tsum_congr fun t => by unfold numerator; ring

theorem discount_nonneg (I : Instance) : 0 ≤ (I.G.δ : ℝ) := by
  exact_mod_cast I.G.δ_nonneg

theorem discount_lt_one (I : Instance) : (I.G.δ : ℝ) < 1 := by
  exact_mod_cast I.G.δ_lt_one

theorem discount_limit (I : Instance) :
    Tendsto (fun n : ℕ => (I.G.δ : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (discount_nonneg I) (discount_lt_one I)

theorem actions_nonempty (i : I.G.Player) : (Finset.univ : Finset (I.G.Act i)).Nonempty :=
  Finset.univ_nonempty

def actionValue (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (F : I.G.History → ℝ) (a : I.G.Act i) : ℝ :=
  ∑ b, I.pred x i h b *
    ((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ) +
      (I.G.δ : ℝ) * F (h ++ [I.G.join i a b]))

def average (i : I.G.Player) (ρ : Strategy I.G i) (h : I.G.History)
    (Q : I.G.Act i → ℝ) : ℝ := ∑ a, ρ.prob h a * Q a

theorem average_mono (i : I.G.Player) (ρ : Strategy I.G i) (h : I.G.History)
    {Q R : I.G.Act i → ℝ} (hr : ∀ a, Q a ≤ R a) :
    average i ρ h Q ≤ average i ρ h R :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hr a) (ρ.nonneg h a)

theorem average_add_const (i : I.G.Player) (ρ : Strategy I.G i) (h : I.G.History)
    (Q : I.G.Act i → ℝ) (r : ℝ) :
    average i ρ h (fun a => Q a + r) = average i ρ h Q + r := by
  simp only [average, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ρ.sum_one, one_mul]

theorem average_const (i : I.G.Player) (ρ : Strategy I.G i) (h : I.G.History) (r : ℝ) :
    average i ρ h (fun _ => r) = r := by
  simp only [average, ← Finset.sum_mul, ρ.sum_one, one_mul]

theorem actionValue_le_add (valid : I.Valid) (x : Profile I.G) (i : I.G.Player)
    (h : I.G.History) (a : I.G.Act i) {F H : I.G.History → ℝ} {r : ℝ}
    (hr : ∀ g, F g ≤ H g + r) :
    actionValue x i h F a ≤ actionValue x i h H a + (I.G.δ : ℝ) * r := by
  obtain ⟨hn, hs⟩ := (P4.BayesSpine.main_result.2.2.2.1 I valid x i h).2.2
  unfold actionValue
  calc
    _ ≤ ∑ b, I.pred x i h b *
        (((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ) +
            (I.G.δ : ℝ) * H (h ++ [I.G.join i a b])) + (I.G.δ : ℝ) * r) := by
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hn b)
      have := mul_le_mul_of_nonneg_left (hr (h ++ [I.G.join i a b])) (discount_nonneg I)
      linarith only [this, mul_add (I.G.δ : ℝ) (H (h ++ [I.G.join i a b])) r]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]

/-- Optimal finite-horizon values computed by backward induction. -/
def optimal (x : Profile I.G) (i : I.G.Player) : ℕ → I.G.History → ℝ
  | 0, _ => 0
  | n + 1, h => Finset.univ.sup' (actions_nonempty i) (actionValue x i h (optimal x i n))

theorem continuous_optimal (valid : I.Valid) (i : I.G.Player) (n : ℕ) (h : I.G.History) :
    Continuous (fun z : Coordinates I.G => optimal (profile z) i n h) := by
  induction n generalizing h with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun z : Coordinates I.G =>
      Finset.univ.sup' (actions_nonempty i) (actionValue (profile z) i h (optimal (profile z) i n)))
    refine Continuous.finset_sup'_apply (f := fun a (z : Coordinates I.G) =>
      actionValue (profile z) i h (optimal (profile z) i n) a) (actions_nonempty i) fun a _ => ?_
    exact continuous_finsetSum _ fun b _ => (continuous_pred valid i h b).mul
      (continuous_const.add (continuous_const.mul (ih _)))

theorem vn_le_optimal (valid : I.Valid) (x : Profile I.G) (i : I.G.Player)
    (ρ : Strategy I.G i) (n : ℕ) (h : I.G.History) :
    I.VN x i ρ n h ≤ optimal x i n h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    change average i ρ h (actionValue x i h (I.VN x i ρ n)) ≤ optimal x i (n + 1) h
    rw [← average_const i ρ h (optimal x i (n + 1) h)]
    refine average_mono i ρ h fun a => ?_
    have hmono := actionValue_le_add valid x i h a (r := 0)
      (F := I.VN x i ρ n) (H := optimal x i n) (by simpa using ih)
    exact (by simpa using hmono : _ ≤ actionValue x i h (optimal x i n) a).trans
      (Finset.le_sup' _ (Finset.mem_univ a))

/-- A policy can choose the maximizing action at each remaining horizon. -/
theorem optimal_attained (x : Profile I.G) (i : I.G.Player) (n : ℕ) (h : I.G.History) :
    ∃ ρ : Strategy I.G i, I.VN x i ρ n h = optimal x i n h := by
  classical
  let T := h.length + n
  have hex (g : I.G.History) : ∃ a : I.G.Act i,
      actionValue x i g (optimal x i (T - g.length - 1)) a =
        optimal x i (T - g.length - 1 + 1) g := by
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' (actions_nonempty i)
      (actionValue x i g (optimal x i (T - g.length - 1)))
    exact ⟨b, hb.symm⟩
  choose a ha using hex
  let ρ : Strategy I.G i :=
    ⟨fun g b => if b = a g then 1 else 0,
      fun g b => by split <;> norm_num,
      fun g => by simp⟩
  have hatt (m : ℕ) (g : I.G.History) (hg : g.length + m = T) :
      I.VN x i ρ m g = optimal x i m g := by
    induction m generalizing g with
    | zero => rfl
    | succ m ih =>
      have hm : T - g.length - 1 = m := by omega
      change average i ρ g (actionValue x i g (I.VN x i ρ m)) = _
      calc
        _ = actionValue x i g (I.VN x i ρ m) (a g) := by simp [average, ρ, ite_mul]
        _ = actionValue x i g (optimal x i m) (a g) := by
          unfold actionValue
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [ih _ (by simp only [List.length_append, List.length_singleton]; omega)]
        _ = _ := by simpa only [hm] using ha g
  exact ⟨ρ, hatt n h rfl⟩

theorem vstar_coe (valid : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :
    ((I.Vstar x i h).toReal : EReal) = I.Vstar x i h := by
  have hi : I.Vstar x i h ≤ ((1 : ℝ) : EReal) := by
    refine iSup_le fun ρ => ?_
    obtain ⟨v, hv, _, hv1, _⟩ := P4.Value.main_result.1 I valid x i ρ h
    rw [hv, EReal.coe_le_coe_iff]
    exact hv1
  have lo : ((0 : ℝ) : EReal) ≤ I.Vstar x i h :=
    (le_iSup (fun n => (I.VN x i (x i) n h : EReal)) 0).trans (le_iSup (I.V x i · h) (x i))
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top 1) hi)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) lo)

theorem optimal_bounds (valid : I.Valid) (x : Profile I.G) (i : I.G.Player)
    (n : ℕ) (h : I.G.History) :
    optimal x i n h ≤ (I.Vstar x i h).toReal ∧
      (I.Vstar x i h).toReal ≤ optimal x i n h + (I.G.δ : ℝ) ^ n := by
  rw [← EReal.coe_le_coe_iff (x := optimal x i n h), ← EReal.coe_le_coe_iff
    (y := optimal x i n h + (I.G.δ : ℝ) ^ n), vstar_coe valid]
  constructor
  · obtain ⟨ρ, hρ⟩ := optimal_attained x i n h
    rw [← hρ]
    exact (le_iSup (fun m => (I.VN x i ρ m h : EReal)) n).trans (le_iSup (I.V x i · h) ρ)
  · refine iSup_le fun ρ => ?_
    obtain ⟨v, hv, _, _, htail⟩ := P4.Value.main_result.1 I valid x i ρ h
    rw [hv, EReal.coe_le_coe_iff]
    linarith [(htail n).2.2, vn_le_optimal valid x i ρ n h]

theorem continuous_vstar (valid : I.Valid) (i : I.G.Player) (h : I.G.History) :
    Continuous (fun z : Coordinates I.G => (I.Vstar (profile z) i h).toReal) := by
  apply TendstoUniformly.continuous (p := atTop) (F := fun n (z : Coordinates I.G) => optimal (profile z) i n h)
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [(tendsto_order.mp (discount_limit I)).2 ε hε] with n hn z
    obtain ⟨hl, hu⟩ := optimal_bounds valid (profile z) i n h
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · exact (Eventually.of_forall fun n => continuous_optimal valid i n h).frequently

theorem continuous_qstar (valid : I.Valid) (i : I.G.Player) (h : I.G.History) (a : I.G.Act i) :
    Continuous (fun z : Coordinates I.G => I.Qstar (profile z) i h a) :=
  continuous_finsetSum _ fun b _ => (continuous_pred valid i h b).mul
    (continuous_const.add (continuous_const.mul (continuous_vstar valid i _)))

abbrev Cube (α : Type) := ↥(Set.Icc (0 : α → ℝ) 1)

theorem cube_fixed {α : Type} [Fintype α] (f : Cube α → Cube α) (hf : Continuous f) :
    ∃ y, f y = y := by
  classical
  let e := Fintype.equivFin α
  let lift (y : Cube (Fin (Fintype.card α))) : Cube α :=
    ⟨fun a => y.1 (e a), ⟨fun a => y.2.1 (e a), fun a => y.2.2 (e a)⟩⟩
  have hc : Continuous lift := by
    apply Continuous.subtype_mk
    exact continuous_pi fun a => (continuous_apply (e a)).comp
      (continuous_subtype_val : Continuous (fun y : Cube (Fin (Fintype.card α)) => y.1))
  let g (y : Fin (Fintype.card α) → ℝ) : Fin (Fintype.card α) → ℝ :=
    if hy : y ∈ Set.Icc (0 : Fin (Fintype.card α) → ℝ) 1 then
      fun j => (f (lift ⟨y, hy⟩)).1 (e.symm j)
    else 0
  have hgc : ContinuousOn g (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun (y : Cube (Fin (Fintype.card α))) j =>
        (f (lift y)).1 (e.symm j)) :=
      continuous_pi fun j => (continuous_apply (e.symm j)).comp
        (continuous_subtype_val.comp (hf.comp hc))
    convert h using 1
    funext y
    change g y.1 = _
    simp only [g, dite_eq_left y.2]
  have hgm : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro y hy
    simp only [g, dite_eq_left hy]
    exact ⟨fun j => (f (lift ⟨y, hy⟩)).2.1 (e.symm j),
      fun j => (f (lift ⟨y, hy⟩)).2.2 (e.symm j)⟩
  obtain ⟨y, hy, hfix⟩ := P4.ROTotalTotality.main_result.2 _ g hgc hgm
  refine ⟨lift ⟨y, hy⟩, Subtype.ext (funext fun a => ?_)⟩
  have h := congrFun hfix (e a)
  simp only [g, dite_eq_left hy, Equiv.symm_apply_apply] at h
  exact h

/-- Retract the cube onto the simplex by distributing any missing mass uniformly. -/
def normalize {α : Type} [Fintype α] [Nonempty α] (y : α → ℝ) (hy : ∀ a, 0 ≤ y a) :
    Simplex α := by
  let s := ∑ a, y a
  let d := max s 1
  have hd : 0 < d := zero_lt_one.trans_le (le_max_right _ _)
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun a => (y a + max (1 - s) 0 / Fintype.card α) / d, ?_, ?_⟩
  · intro a
    exact div_nonneg (add_nonneg (hy a) (div_nonneg (le_max_right _ _) hc.le)) hd.le
  · rw [← Finset.sum_div, div_eq_iff hd.ne', Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hc.ne', one_mul]
    change s + max (1 - s) 0 = max s 1
    rcases le_total s 1 with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left h, add_zero]

theorem continuous_normalize {α X : Type} [Fintype α] [Nonempty α] [TopologicalSpace X]
    (y : X → α → ℝ) (hy : ∀ z a, 0 ≤ y z a) (hc : ∀ a, Continuous (fun z => y z a)) :
    Continuous (fun z => normalize (y z) (hy z)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun a => ?_
  have hs : Continuous (fun z => ∑ j, y z j) := continuous_finsetSum _ fun j _ => hc j
  exact ((hc a).add (((continuous_const.sub hs).max continuous_const).div_const _)).div
    (hs.max continuous_const) (fun z => (zero_lt_one.trans_le (le_max_right _ _)).ne')

def score {α : Type} [Fintype α] (y : Simplex α) (Q : α → ℝ) : ℝ :=
  ∑ a, y a * Q a

def gain {α : Type} [Fintype α] (y : Simplex α) (Q : α → ℝ) (a : α) : ℝ :=
  max (Q a - score y Q) 0

def update {α : Type} [Fintype α] (y : Simplex α) (Q : α → ℝ) : Simplex α := by
  let d := 1 + ∑ a, gain y Q a
  have hd : 0 < d := by
    have hsum : 0 ≤ ∑ a, gain y Q a := Finset.sum_nonneg fun a _ => le_max_right _ _
    dsimp [d]
    linarith
  refine ⟨fun a => (y a + gain y Q a) / d, ?_, ?_⟩
  · exact fun a => div_nonneg (add_nonneg (y.2.1 a) (le_max_right _ _)) hd.le
  · have hs : ∑ a, y a = 1 := y.2.2
    rw [← Finset.sum_div, Finset.sum_add_distrib, hs]
    exact div_self hd.ne'

theorem continuous_update {α X : Type} [Fintype α] [TopologicalSpace X]
    (y : X → Simplex α) (Q : X → α → ℝ)
    (hy : Continuous y) (hq : ∀ a, Continuous (fun z => Q z a)) :
    Continuous (fun z => update (y z) (Q z)) := by
  have hcoord (a : α) : Continuous (fun z => y z a) :=
    (continuous_apply a).comp (continuous_subtype_val.comp hy)
  have hs : Continuous (fun z => score (y z) (Q z)) :=
    continuous_finsetSum _ fun a _ => (hcoord a).mul (hq a)
  have hg (a : α) : Continuous (fun z => gain (y z) (Q z) a) :=
    ((hq a).sub hs).max continuous_const
  apply Continuous.subtype_mk
  refine continuous_pi fun a => ((hcoord a).add (hg a)).div
    (continuous_const.add (continuous_finsetSum _ fun j _ => hg j)) fun z => ?_
  have := Finset.sum_nonneg (s := Finset.univ) fun j _ => le_max_right (Q z j - score (y z) (Q z)) 0
  change 1 + ∑ j, gain (y z) (Q z) j ≠ 0
  unfold gain
  linarith

theorem best_of_fixed {α : Type} [Fintype α] (y : Simplex α) (Q : α → ℝ)
    (hfix : update y Q = y) : ∀ a, Q a ≤ score y Q := by
  classical
  let d := ∑ a, gain y Q a
  have hd : 0 ≤ d := Finset.sum_nonneg fun a _ => le_max_right _ _
  have hg (a : α) : gain y Q a = y a * d := by
    have h := congrArg (fun z : Simplex α => z a) hfix
    change (y a + gain y Q a) / (1 + d) = y a at h
    have h' := (div_eq_iff (by linarith : 1 + d ≠ 0)).mp h
    linarith only [h', mul_add (y a) 1 d, mul_one (y a)]
  have hsum : ∑ a, gain y Q a * (Q a - score y Q) = 0 := by
    have hy : ∑ a, y a = 1 := y.2.2
    simp only [hg, mul_right_comm (y _) d, ← Finset.sum_mul, mul_sub,
      Finset.sum_sub_distrib, hy, one_mul, score, sub_self, zero_mul]
  have hnonneg (a : α) : 0 ≤ gain y Q a * (Q a - score y Q) := by
    rcases le_total 0 (Q a - score y Q) with h | h
    · exact mul_nonneg (le_max_right _ _) h
    · simp [gain, max_eq_right h]
  intro a
  by_contra! h
  have hpos : 0 < Q a - score y Q := sub_pos.mpr h
  have hsingle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hnonneg j) (Finset.mem_univ a)
  rw [hsum] at hsingle
  exact (not_lt_of_ge hsingle) (mul_pos (hpos.trans_le (le_max_left _ _)) hpos)

theorem normalize_eq {α : Type} [Fintype α] [Nonempty α] (y : Simplex α) (a : α) :
    normalize (fun j => y j) y.2.1 a = y a := by
  change (y a + max (1 - ∑ j, y j) 0 / Fintype.card α) / max (∑ j, y j) 1 = _
  have hs : ∑ j, y j = 1 := y.2.2
  rw [hs]
  simp

def bestConstraint (I : Instance) (c : Block I.G) : Set (Coordinates I.G) :=
  {z | ∀ a, I.Qstar (profile z) c.1 c.2 a ≤ score (z c) (I.Qstar (profile z) c.1 c.2)}

theorem closed_bestConstraint (valid : I.Valid) (c : Block I.G) :
    IsClosed (bestConstraint I c) := by
  have he : bestConstraint I c = ⋂ a, {z : Coordinates I.G |
      I.Qstar (profile z) c.1 c.2 a ≤ score (z c) (I.Qstar (profile z) c.1 c.2)} := by
    ext z
    simp only [bestConstraint, mem_iInter, mem_ofPred_eq]
  rw [he]
  refine isClosed_iInter fun a => isClosed_le (continuous_qstar valid _ _ _) ?_
  exact continuous_finsetSum _ fun j _ =>
    (continuous_prob c.1 c.2 j).mul (continuous_qstar valid _ _ _)

/-- Enforce the one-step optimality constraints on a finite set of policy blocks. -/
theorem finite_constraints (valid : I.Valid) (S : Finset (Block I.G)) :
    (⋂ c ∈ S, bestConstraint I c).Nonempty := by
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
    update (embed y c.1) (I.Qstar (profile (embed y)) c.1.1 c.1.2)
  have hnext (c : ↥S) : Continuous (fun y => next y c) :=
    continuous_update _ _ ((continuous_apply c.1).comp he) fun a =>
      (continuous_qstar valid c.1.1 c.1.2 a).comp he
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

theorem vn_le_vstar (valid : I.Valid) (x : Profile I.G) (i : I.G.Player)
    (ρ : Strategy I.G i) (n : ℕ) (h : I.G.History) :
    I.VN x i ρ n h ≤ (I.Vstar x i h).toReal :=
  (vn_le_optimal valid x i ρ n h).trans (optimal_bounds valid x i n h).1

theorem vstar_le_average (valid : I.Valid) (x : Profile I.G) (i : I.G.Player)
    (h : I.G.History) (R : ℝ) (hR : ∀ a, I.Qstar x i h a ≤ R) :
    (I.Vstar x i h).toReal ≤ R := by
  rw [← EReal.coe_le_coe_iff, vstar_coe valid]
  refine iSup_le fun ρ => iSup_le fun n => EReal.coe_le_coe_iff.mpr ?_
  have hsucc (m : ℕ) : I.VN x i ρ (m + 1) h ≤ R := by
    change average i ρ h (actionValue x i h (I.VN x i ρ m)) ≤ R
    rw [← average_const i ρ h R]
    refine average_mono i ρ h fun a => le_trans ?_ (hR a)
    have hle := actionValue_le_add valid x i h a (r := 0)
      (F := I.VN x i ρ m) (H := fun g => (I.Vstar x i g).toReal)
      (fun g => by simpa only [add_zero] using vn_le_vstar valid x i ρ m g)
    simpa only [mul_zero, add_zero, actionValue, Instance.Qstar] using hle
  cases n with
  | zero =>
    obtain ⟨v, _, _, _, htail⟩ := P4.Value.main_result.1 I valid x i ρ h
    exact (htail 0).1.trans (hsucc 0)
  | succ n => exact hsucc n

theorem exists_exact (valid : I.Valid) : (I.Sol 0).Nonempty := by
  obtain ⟨z, hz⟩ := CompactSpace.iInter_nonempty
    (closed_bestConstraint valid) (finite_constraints valid)
  let x := profile z
  have hbest (i : I.G.Player) (h : I.G.History) :
      (I.Vstar x i h).toReal ≤ average i (x i) h (I.Qstar x i h) :=
    vstar_le_average valid x i h _ (mem_iInter.mp hz (i, h))
  -- Each further step reduces the bound on the gap by one factor of the discount.
  have herror (i : I.G.Player) (n : ℕ) (h : I.G.History) :
      (I.Vstar x i h).toReal ≤ I.VN x i (x i) n h + (I.G.δ : ℝ) ^ n := by
    induction n generalizing h with
    | zero => simpa [optimal, Instance.VN] using (optimal_bounds valid x i 0 h).2
    | succ n ih =>
      refine (hbest i h).trans ?_
      change average i (x i) h (actionValue x i h (fun g => (I.Vstar x i g).toReal)) ≤
        average i (x i) h (actionValue x i h (I.VN x i (x i) n)) + (I.G.δ : ℝ) ^ (n + 1)
      rw [← average_add_const, pow_succ']
      exact average_mono i (x i) h fun a => actionValue_le_add valid x i h a ih
  refine ⟨x, fun i h => ?_⟩
  obtain ⟨v, hv, _, _, htail⟩ := P4.Value.main_result.1 I valid x i (x i) h
  have hle : (I.Vstar x i h).toReal ≤ v := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using (discount_limit I).const_add v)
    exact Eventually.of_forall fun n => (herror i n h).trans (add_le_add (htail n).2.1 le_rfl)
  have hvstar := vstar_coe valid x i h
  change I.Vstar x i h - I.V x i (x i) h ≤ (((0 : ℚ) : ℝ) : EReal)
  rw [← hvstar, hv, ← EReal.coe_sub, Rat.cast_zero, EReal.coe_le_coe_iff]
  exact sub_nonpos.mpr hle

theorem exists_tolerance {p : ℕ → ℕ} (hp : p ∈ MAIN) {ε : ℚ} (hε : 0 ≤ ε) :
    ((decodeInstance p).Sol ε).Nonempty := by
  obtain ⟨x, hx⟩ := exists_exact (I := decodeInstance p) hp
  have hle : (((0 : ℚ) : ℝ) : EReal) ≤ ((ε : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    exact_mod_cast hε
  exact ⟨x, fun i h => (hx i h).trans hle⟩

theorem named_total : MainNamedTotalStatement := by
  intro D hD ε hε p hp
  obtain ⟨x, hx⟩ := exists_tolerance (hD hp) hε
  obtain ⟨q, hq⟩ := P4.Representations.Proof.profileSurj (decodeInstance p).G x
  exact ⟨q, x, hx, hq⟩

end
end Proof

theorem main_result : ExistStatement := by
  have he : 0 ≤ eTol := by norm_num [eTol]
  refine ⟨fun p hp => Proof.exists_exact (I := decodeInstance p) hp,
    fun _ hp _ hε _ => Proof.exists_tolerance hp hε, Proof.named_total, ?_, ?_, ?_, ?_⟩
  · exact Proof.named_total _ (Dδ_subset_MAIN 0 _) 0 le_rfl
  · exact Proof.named_total _ (Dδ_subset_MAIN 0 _) eTol he
  · exact Proof.named_total _ (Dδ_subset_MAIN 1 _) 0 le_rfl
  · exact Proof.named_total _ (Dδ_subset_MAIN 1 _) eTol he

end P4.Existence
