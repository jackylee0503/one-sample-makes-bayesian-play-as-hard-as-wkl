import Library.P4.Targets


namespace P4.ROTotalTotality

/-!
# ROTotalTotality — totality of RO-total, with Brouwer's theorem for the cube

`ROTotalTotalityStatement` is the frozen target of row R.7.  The second conjunct is the
finite-dimensional fixed-point theorem that R.7 and U.8 (existence of exact solutions) both need.
Contract §8.2 forbids carrying a fixed-point theorem as a premise of a mandatory Lean root and
Mathlib has none at the pinned revision, so it is proved here, once, in the form both rows use.
-/

open P4

/-- Brouwer's fixed-point theorem for the unit cube `[0,1]^n` of `Fin n → ℝ`. -/
def BrouwerCubeStatement : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)),
    ContinuousOn f (Set.Icc (0 : Fin n → ℝ) 1) →
    Set.MapsTo f (Set.Icc (0 : Fin n → ℝ) 1) (Set.Icc (0 : Fin n → ℝ) 1) →
    ∃ x ∈ Set.Icc (0 : Fin n → ℝ) 1, f x = x

/-- R.7 (every stream of circuits and thresholds has a consistent table with a Cauchy name)
together with Brouwer's theorem for the cube. -/
def ROTotalityStatement : Prop := ROTotalTotalityStatement ∧ BrouwerCubeStatement

namespace Brouwer

private abbrev Grid (n p : ℕ) := Fin n → Fin (p + 1)
private abbrev Simplex (n p : ℕ) := (Fin n → Fin p) × Equiv.Perm (Fin n)

/-- The rank of a coordinate gives the step at which that coordinate increases. -/
private def vertex {n p : ℕ} (s : Simplex n p) (j : Fin (n + 1)) : Grid n p :=
  fun i => ⟨(s.1 i).val + (if (s.2.symm i).val < j.val then 1 else 0), by
    have := (s.1 i).isLt
    split <;> omega⟩

private def up {n p : ℕ} (s : Simplex (n + 1) p)
    (h : (s.1 (s.2 0)).val + 1 < p) : Simplex (n + 1) p :=
  (fun i => ⟨(s.1 i).val + (if i = s.2 0 then 1 else 0), by
    split_ifs with hi
    · simpa [hi] using h
    · simp⟩,
   (finRotate (n + 1)).trans s.2)

private def down {n p : ℕ} (s : Simplex (n + 1) p) : Simplex (n + 1) p :=
  (fun i => ⟨(s.1 i).val - (if i = s.2 (Fin.last n) then 1 else 0),
    (Nat.sub_le ..).trans_lt (s.1 i).isLt⟩,
   (finRotate (n + 1)).symm.trans s.2)

private theorem rotate_castSucc {n : ℕ} (j : Fin n) :
    finRotate (n + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt

private theorem rotate_symm_zero (n : ℕ) :
    (finRotate (n + 1)).symm 0 = Fin.last n :=
  (finRotate _).symm_apply_eq.mpr finRotate_last.symm

private theorem rotate_symm_succ {n : ℕ} (j : Fin n) :
    (finRotate (n + 1)).symm j.succ = j.castSucc :=
  (finRotate _).symm_apply_eq.mpr (rotate_castSucc j).symm

private theorem down_up {n p : ℕ} (s : Simplex (n + 1) p)
    (h : (s.1 (s.2 0)).val + 1 < p) : down (up s h) = s := by
  apply Prod.ext
  · funext i
    apply Fin.ext
    simp only [down, up, Equiv.trans_apply, finRotate_last]
    split <;> omega
  · apply Equiv.ext
    intro i
    simp [down, up]

private theorem up_down_valid {n p : ℕ} (s : Simplex (n + 1) p)
    (h : 0 < (s.1 (s.2 (Fin.last n))).val) :
    ((down s).1 ((down s).2 0)).val + 1 < p := by
  have hb := (s.1 (s.2 (Fin.last n))).isLt
  simp only [down, Equiv.trans_apply, rotate_symm_zero, ite_true]
  omega

private theorem up_down {n p : ℕ} (s : Simplex (n + 1) p)
    (h : 0 < (s.1 (s.2 (Fin.last n))).val) :
    up (down s) (up_down_valid s h) = s := by
  apply Prod.ext
  · funext i
    apply Fin.ext
    simp only [up, down, Equiv.trans_apply, rotate_symm_zero]
    split_ifs with hi
    · subst i
      omega
    · omega
  · apply Equiv.ext
    intro i
    simp [up, down]

private theorem up_down_positive {n p : ℕ} (s : Simplex (n + 1) p)
    (h : (s.1 (s.2 0)).val + 1 < p) :
    0 < ((up s h).1 ((up s h).2 (Fin.last n))).val := by
  simp [up]

private theorem vertex_up {n p : ℕ} (s : Simplex (n + 1) p)
    (h : (s.1 (s.2 0)).val + 1 < p) (j : Fin (n + 1)) :
    vertex (up s h) j.castSucc = vertex s j.succ := by
  funext i
  apply Fin.ext
  have hrank : ((up s h).2.symm i).val = ((finRotate (n + 1)).symm (s.2.symm i)).val := rfl
  change (s.1 i).val + (if i = s.2 0 then 1 else 0) +
    (if ((up s h).2.symm i).val < j.val then 1 else 0) =
      (s.1 i).val + (if (s.2.symm i).val < j.val + 1 then 1 else 0)
  rw [hrank]
  by_cases hi : s.2.symm i = 0
  · have hi' : i = s.2 0 := s.2.symm_apply_eq.mp hi
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    have hr₀ : ¬ ((finRotate (n + 1)).symm (s.2.symm i)).val < j.val := by
      rw [hi, rotate_symm_zero, Fin.val_last]
      omega
    have hr₁ : (s.2.symm i).val < j.val + 1 := by rw [hi, Fin.val_zero]; omega
    simp only [ite_eq_left hi', ite_eq_right hr₀, ite_eq_left hr₁, Nat.add_zero]
  · have hi' : i ≠ s.2 0 := fun h => hi (s.2.symm_apply_eq.mpr h)
    have hpos : 0 < (s.2.symm i).val := Fin.val_pos_iff.mpr ((Fin.pos_iff_ne_zero' _).mpr hi)
    rw [ite_eq_right hi', Nat.add_zero, coe_finRotate_symm_of_ne_zero hi]
    have hr : (s.2.symm i).val - 1 < j.val ↔ (s.2.symm i).val < j.val + 1 := by omega
    simp only [hr]

private def before {n : ℕ} (k : Fin (n + 2)) (h : k ≠ 0) : Fin (n + 1) :=
  k.pred h

private def after {n : ℕ} (k : Fin (n + 2)) (h : k ≠ Fin.last (n + 1)) : Fin (n + 1) :=
  k.castPred h

private def turn {n p : ℕ} (s : Simplex (n + 1) p) (k : Fin (n + 2))
    (h₀ : k ≠ 0) (h₁ : k ≠ Fin.last (n + 1)) : Simplex (n + 1) p :=
  (s.1, (Equiv.swap (before k h₀) (after k h₁)).trans s.2)

private theorem turn_turn {n p : ℕ} (s : Simplex (n + 1) p) (k : Fin (n + 2))
    (h₀ : k ≠ 0) (h₁ : k ≠ Fin.last (n + 1)) : turn (turn s k h₀ h₁) k h₀ h₁ = s := by
  apply Prod.ext
  · rfl
  apply Equiv.ext
  intro i
  simp [turn]

private theorem turn_ne {n p : ℕ} (s : Simplex (n + 1) p) (k : Fin (n + 2))
    (h₀ : k ≠ 0) (h₁ : k ≠ Fin.last (n + 1)) : turn s k h₀ h₁ ≠ s := by
  intro h
  have h' := congrArg (fun t : Simplex (n + 1) p => t.2 (before k h₀)) h
  have he := s.2.injective (by simpa [turn] using h' :
    s.2 (after k h₁) = s.2 (before k h₀))
  have hk : 0 < k.val := Fin.val_pos_iff.mpr ((Fin.pos_iff_ne_zero' _).mpr h₀)
  have hv := congrArg Fin.val he
  simp [before, after] at hv
  omega

private theorem vertex_turn {n p : ℕ} (s : Simplex (n + 1) p) (k j : Fin (n + 2))
    (h₀ : k ≠ 0) (h₁ : k ≠ Fin.last (n + 1)) (hj : j ≠ k) :
    vertex (turn s k h₀ h₁) j = vertex s j := by
  funext i
  apply Fin.ext
  let a := before k h₀
  let b := after k h₁
  let r := s.2.symm i
  have ha : a.val = k.val - 1 := rfl
  have hb : b.val = k.val := rfl
  change (s.1 i).val + (if ((Equiv.swap a b).symm r).val < j.val then 1 else 0) =
    (s.1 i).val + (if r.val < j.val then 1 else 0)
  have hk : 0 < k.val := Fin.val_pos_iff.mpr ((Fin.pos_iff_ne_zero' _).mpr h₀)
  have hjv : j.val ≠ k.val := fun h => hj (Fin.ext h)
  have hr : k.val < j.val ↔ k.val - 1 < j.val := by omega
  have hrank : ((Equiv.swap a b) r).val < j.val ↔ r.val < j.val := by
    by_cases h : r = a
    · rw [h, Equiv.swap_apply_left, ha, hb, hr]
    · by_cases h' : r = b
      · rw [h', Equiv.swap_apply_right, ha, hb, hr]
      · rw [Equiv.swap_apply_of_ne_of_ne h h']
  simp only [Equiv.symm_swap, hrank]

open scoped BigOperators Classical

/-- A door is a facet with each label below the last label occurring once. -/
private def Door {n : ℕ} (l : Fin (n + 1) → Fin (n + 1)) (k : Fin (n + 1)) : Prop :=
  Set.BijOn l {j | j ≠ k} {a | a ≠ Fin.last n}

private theorem door_congr {n : ℕ} {l l' : Fin (n + 1) → Fin (n + 1)} {k}
    (h : ∀ j, j ≠ k → l j = l' j) : Door l k ↔ Door l' k :=
  ⟨fun hd => hd.congr h, fun hd => hd.congr fun j hj => (h j hj).symm⟩

private theorem door_iff_embedding {n : ℕ} (l : Fin (n + 1) → Fin (n + 1)) (k) :
    Door l k ↔
      (∀ j : Fin n, l (k.succAbove j) ≠ Fin.last n) ∧
      Function.Injective (l ∘ k.succAbove) ∧
      (∀ a, a ≠ Fin.last n → ∃ j : Fin n, l (k.succAbove j) = a) := by
  constructor
  · intro ⟨hm, hi, hs⟩
    refine ⟨fun j => hm (Fin.succAbove_ne _ _),
      fun j t h => Fin.succAbove_right_injective (hi (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) h),
      fun a ha => ?_⟩
    obtain ⟨j, hj, hja⟩ := hs ha
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hj
    exact ⟨t, hja⟩
  · intro ⟨hm, hi, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hj
      exact hm t
    · intro j hj k hk he
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hj
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hk
      exact congrArg _ (hi he : t = u)
    · intro a ha
      obtain ⟨j, hj⟩ := hs a ha
      exact ⟨_, Fin.succAbove_ne _ _, hj⟩

private theorem full_door {n : ℕ} {l : Fin (n + 1) → Fin (n + 1)} {k}
    (h : Function.Bijective l) (hk : l k = Fin.last n) : Door l k := by
  refine ⟨fun j hj he => hj (h.1 (he.trans hk.symm)), h.1.injOn, ?_⟩
  intro a ha
  obtain ⟨j, rfl⟩ := h.2 a
  exact ⟨j, fun he => ha (he ▸ hk), rfl⟩

private theorem full_of_door {n : ℕ} {l : Fin (n + 1) → Fin (n + 1)} {k}
    (h : Door l k) (hk : l k = Fin.last n) : Function.Bijective l := by
  refine ⟨?_, ?_⟩
  · intro i j he
    by_cases hi : i = k
    · subst i
      by_contra hn
      exact h.1 (show j ≠ k from Ne.symm hn) (he.symm.trans hk)
    · by_cases hj : j = k
      · subst j
        exact False.elim (h.1 hi (he.trans hk))
      · exact h.2.1 hi hj he
  · intro a
    by_cases ha : a = Fin.last n
    · exact ⟨k, hk.trans ha.symm⟩
    · obtain ⟨i, _, hi⟩ := h.2.2 ha
      exact ⟨i, hi⟩

private theorem paired_door {n : ℕ} {l : Fin (n + 1) → Fin (n + 1)} {k t}
    (h : Door l k) (he : l t = l k) : Door l t := by
  let e := Equiv.swap t k
  have heq : ∀ j, l (e j) = l j := by
    intro j
    simp only [e, Equiv.swap_apply_def]
    split_ifs with hj hk
    · simpa only [hj] using he.symm
    · simpa only [hk] using he
    · rfl
  have hs : Set.BijOn e {j | j ≠ t} {j | j ≠ k} := by
    have het : e t = k := Equiv.swap_apply_left _ _
    refine ⟨fun j hj hj' => hj (e.injective (hj'.trans het.symm)), e.injective.injOn, ?_⟩
    intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    intro he'
    apply hj
    rw [← het, ← he', e.apply_symm_apply]
  exact (h.comp hs).congr fun j _ => heq j

private noncomputable def weight (P : Prop) : ZMod 2 := by
  classical
  exact if P then 1 else 0

private theorem sum_weight {α : Type*} [Fintype α] (P : α → Prop) :
    (∑ a, weight (P a)) = ∑ _a ∈ Finset.univ.filter P, (1 : ZMod 2) := by
  classical
  rw [Finset.sum_filter]
  rfl

private theorem one_add_one_mod_two : (1 : ZMod 2) + 1 = 0 := by decide

private theorem sum_doors {n : ℕ} (l : Fin (n + 1) → Fin (n + 1)) :
    (∑ k, weight (Door l k)) = weight (Function.Bijective l) := by
  classical
  rw [sum_weight]
  by_cases hf : Function.Bijective l
  · obtain ⟨k, hk⟩ := hf.2 (Fin.last n)
    have hset : Finset.univ.filter (Door l) = {k} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by by_contra hn; exact h.1 (show k ≠ t from Ne.symm hn) hk,
        fun h => h ▸ full_door hf hk⟩
    rw [hset, weight, ite_eq_left hf]
    simp
  · by_cases hd : ∃ k, Door l k
    · obtain ⟨k, hk⟩ := hd
      have ha : l k ≠ Fin.last n := fun h => hf (full_of_door hk h)
      obtain ⟨t, ht, he⟩ := hk.2.2 ha
      have hset : Finset.univ.filter (Door l) = {k, t} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hu
          by_contra! h
          exact ht (hu.2.1 (show t ≠ u from Ne.symm h.2) (show k ≠ u from Ne.symm h.1) he)
        · rintro (rfl | rfl)
          · exact hk
          · exact paired_door hk he
      rw [hset, weight, ite_eq_right hf]
      rw [Finset.sum_insert (by simpa using Ne.symm ht), Finset.sum_singleton, one_add_one_mod_two]
    · have hset : Finset.univ.filter (Door l) = ∅ := by
        ext t
        simpa using fun h => hd ⟨t, h⟩
      rw [hset, weight, ite_eq_right hf, Finset.sum_empty]

private abbrev Deleted (n p : ℕ) := Simplex n p × Fin (n + 1)

private def doorAt {n p : ℕ} (L : Grid n p → Fin (n + 1)) (x : Deleted n p) : Prop :=
  Door (L ∘ vertex x.1) x.2

private theorem door_up {n p : ℕ} (L : Grid (n + 1) p → Fin (n + 2))
    (s : Simplex (n + 1) p) (h : (s.1 (s.2 0)).val + 1 < p) :
    doorAt L (up s h, Fin.last (n + 1)) ↔ doorAt L (s, 0) := by
  simp only [doorAt, door_iff_embedding, Fin.succAbove_last, Fin.succAbove_zero,
    Function.comp_def, vertex_up]

private theorem door_turn {n p : ℕ} (L : Grid (n + 1) p → Fin (n + 2))
    (s : Simplex (n + 1) p) (k : Fin (n + 2)) (h₀ h₁) :
    doorAt L (turn s k h₀ h₁, k) ↔ doorAt L (s, k) :=
  door_congr fun j hj => congrArg L (vertex_turn s k j h₀ h₁ hj)

private def Active {n p : ℕ} (x : Deleted (n + 1) p) : Prop :=
  if x.2 = 0 then (x.1.1 (x.1.2 0)).val + 1 < p
  else if x.2 = Fin.last (n + 1) then 0 < (x.1.1 (x.1.2 (Fin.last n))).val
  else True

private def pivot {n p : ℕ} (x : Deleted (n + 1) p) (h : Active x) : Deleted (n + 1) p :=
  if h₀ : x.2 = 0 then (up x.1 (by simpa [Active, h₀] using h), Fin.last (n + 1))
  else if h₁ : x.2 = Fin.last (n + 1) then (down x.1, 0)
  else (turn x.1 x.2 h₀ h₁, x.2)

private theorem last_ne_zero (n : ℕ) : (Fin.last (n + 1) : Fin (n + 2)) ≠ 0 := by
  simp [Fin.ext_iff]

private theorem pivot_active {n p : ℕ} (x : Deleted (n + 1) p) (h : Active x) :
    Active (pivot x h) := by
  rcases x with ⟨s, k⟩
  by_cases h₀ : k = 0
  · subst k
    have hu : (s.1 (s.2 0)).val + 1 < p := by simpa [Active] using h
    simpa [pivot, Active, last_ne_zero] using up_down_positive s hu
  · by_cases h₁ : k = Fin.last (n + 1)
    · subst k
      have hd : 0 < (s.1 (s.2 (Fin.last n))).val := by simpa [Active, last_ne_zero] using h
      simpa only [pivot, last_ne_zero, dite_false, dite_true, Active,
        ite_true] using up_down_valid s hd
    · simp [pivot, Active, h₀, h₁]

private theorem pivot_pivot {n p : ℕ} (x : Deleted (n + 1) p) (h : Active x) :
    pivot (pivot x h) (pivot_active x h) = x := by
  rcases x with ⟨s, k⟩
  by_cases h₀ : k = 0
  · subst k
    simp [pivot, down_up]
  · by_cases h₁ : k = Fin.last (n + 1)
    · subst k
      have hd : 0 < (s.1 (s.2 (Fin.last n))).val := by simpa [Active, last_ne_zero] using h
      simpa only [pivot, last_ne_zero, dite_false, dite_true, Prod.mk.injEq,
        and_true] using up_down s hd
    · simp [pivot, h₀, h₁, turn_turn]

private theorem pivot_ne {n p : ℕ} (x : Deleted (n + 1) p) (h : Active x) :
    pivot x h ≠ x := by
  rcases x with ⟨s, k⟩
  by_cases h₀ : k = 0
  · subst k
    simp [pivot]
  · by_cases h₁ : k = Fin.last (n + 1)
    · subst k
      simp [pivot, Ne.symm (last_ne_zero n)]
    · simpa [pivot, h₀, h₁] using turn_ne s k h₀ h₁

private theorem door_pivot {n p : ℕ} (L : Grid (n + 1) p → Fin (n + 2))
    (x : Deleted (n + 1) p) (h : Active x) : doorAt L (pivot x h) ↔ doorAt L x := by
  rcases x with ⟨s, k⟩
  by_cases h₀ : k = 0
  · subst k
    have hu : (s.1 (s.2 0)).val + 1 < p := by simpa [Active] using h
    simpa [pivot] using door_up L s hu
  · by_cases h₁ : k = Fin.last (n + 1)
    · subst k
      have hd : 0 < (s.1 (s.2 (Fin.last n))).val := by simpa [Active, last_ne_zero] using h
      have he := door_up L (down s) (up_down_valid s hd)
      rw [up_down s hd] at he
      simpa [pivot, last_ne_zero] using he.symm
    · simpa [pivot, h₀, h₁] using door_turn L s k h₀ h₁

/-- The pivot pairs the interior doors, so their contribution vanishes modulo two. -/
private theorem sum_boundary {n p : ℕ} (L : Grid (n + 1) p → Fin (n + 2)) :
    (∑ x : Deleted (n + 1) p, weight (doorAt L x)) =
      ∑ _x ∈ Finset.univ.filter (fun x : Deleted (n + 1) p => ¬ Active x ∧ doorAt L x),
        (1 : ZMod 2) := by
  classical
  rw [sum_weight]
  let S := Finset.univ.filter (doorAt L)
  have hz : (∑ x ∈ S.filter Active, (1 : ZMod 2)) = 0 := by
    have hm (x) (hx : x ∈ S.filter Active) : Active x := (Finset.mem_filter.mp hx).2
    refine Finset.sum_involution (fun x hx => pivot x (hm x hx))
      (fun _ _ => one_add_one_mod_two) (fun x hx _ => pivot_ne x (hm x hx)) ?_ ?_
    · intro x hx
      have hd : doorAt L x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(door_pivot L x (hm x hx)).2 hd, pivot_active x (hm x hx)⟩
    · intro x hx
      exact pivot_pivot x (hm x hx)
  have he := Finset.sum_filter_add_sum_filter_not S Active (fun _ => (1 : ZMod 2))
  rw [hz, zero_add] at he
  rw [← he]
  have hs : S.filter (fun x => ¬ Active x) =
      Finset.univ.filter (fun x => ¬ Active x ∧ doorAt L x) := by
    ext x
    simp [S, and_comm]
  rw [hs]

private def Lower {n p : ℕ} (L : Grid n p → Fin (n + 1)) : Prop :=
  ∀ v i, (v i).val = 0 → L v ≠ i.castSucc

private def Upper {n p : ℕ} (L : Grid n p → Fin (n + 1)) : Prop :=
  ∀ v i, (v i).val = p → (L v).val ≤ i.val

/-- Every unpaired door lies on the upper face of the last coordinate. -/
private theorem boundary_shape {n p : ℕ} {L : Grid (n + 1) (p + 1) → Fin (n + 2)}
    (hl : Lower L) (hu : Upper L) (x : Deleted (n + 1) (p + 1))
    (ha : ¬ Active x) (hd : doorAt L x) :
    x.2 = 0 ∧ x.1.2 0 = Fin.last n ∧ x.1.1 (Fin.last n) = Fin.last p := by
  rcases x with ⟨s, k⟩
  by_cases hk : k = 0
  · subst k
    let c := s.2 0
    have hc : s.2.symm c = 0 := s.2.symm_apply_apply _
    have hb : (s.1 c).val = p := by
      have hb₁ := (s.1 c).isLt
      have hb₂ : ¬ (s.1 c).val + 1 < p + 1 := by simpa [Active, c] using ha
      omega
    obtain ⟨j, hj, hjl⟩ := hd.2.2 (Fin.castSucc_ne_last (Fin.last n))
    have hj0 : j ≠ 0 := hj
    have hv : (vertex s j c).val = p + 1 := by
      have hj' : 0 < j.val := Fin.val_pos_iff.mpr ((Fin.pos_iff_ne_zero' _).mpr hj0)
      simp [vertex, hb, hc, hj']
    have hh := hu (vertex s j) c hv
    change L (vertex s j) = (Fin.last n).castSucc at hjl
    rw [hjl, Fin.val_castSucc, Fin.val_last] at hh
    have hcl : c = Fin.last n := Fin.ext (by have := c.isLt; simpa using Nat.le_antisymm (Nat.le_of_lt_succ this) hh)
    exact ⟨rfl, hcl, Fin.ext (by simpa only [← hcl, Fin.val_last] using hb)⟩
  · by_cases hk' : k = Fin.last (n + 1)
    · subst k
      let c := s.2 (Fin.last n)
      have hc : s.2.symm c = Fin.last n := s.2.symm_apply_apply _
      have hb : (s.1 c).val = 0 := by
        have hn : ¬ 0 < (s.1 c).val := by simpa [Active, last_ne_zero, c] using ha
        omega
      obtain ⟨j, hj, hjl⟩ := hd.2.2 (Fin.castSucc_ne_last c)
      have hj' : j.val ≤ n := by
        have hne : j ≠ Fin.last (n + 1) := hj
        have hh := Fin.val_lt_last hne
        omega
      have hv : (vertex s j c).val = 0 := by
        have hh : ¬ n < j.val := by omega
        simp [vertex, hb, hc, hh]
      exact False.elim (hl _ _ hv hjl)
    · exact False.elim (ha (by simp [Active, hk, hk']))

private def topFace {n p : ℕ} (v : Grid n (p + 1)) : Grid (n + 1) (p + 1) :=
  Fin.snoc v (Fin.last (p + 1))

private theorem top_label_bound {n p : ℕ} {L : Grid (n + 1) (p + 1) → Fin (n + 2)}
    (h : Upper L) (v : Grid n (p + 1)) : (L (topFace v)).val < n + 1 :=
  Nat.lt_succ_of_le (h _ (Fin.last n) (by simp [topFace]))

private def topLabel {n p : ℕ} (L : Grid (n + 1) (p + 1) → Fin (n + 2))
    (h : Upper L) (v : Grid n (p + 1)) : Fin (n + 1) :=
  ⟨(L (topFace v)).val, top_label_bound h v⟩

private theorem topLabel_castSucc {n p : ℕ} {L : Grid (n + 1) (p + 1) → Fin (n + 2)}
    (h : Upper L) (v : Grid n (p + 1)) : (topLabel L h v).castSucc = L (topFace v) :=
  Fin.ext rfl

private theorem lower_topLabel {n p : ℕ} {L : Grid (n + 1) (p + 1) → Fin (n + 2)}
    (hl : Lower L) (hu : Upper L) : Lower (topLabel L hu) := by
  intro v i hi he
  apply hl (topFace v) i.castSucc (by simpa [topFace] using hi)
  rw [← topLabel_castSucc hu, he]

private theorem upper_topLabel {n p : ℕ} {L : Grid (n + 1) (p + 1) → Fin (n + 2)}
    (hu : Upper L) : Upper (topLabel L hu) := by
  intro v i hi
  exact hu (topFace v) i.castSucc (by simpa [topFace] using hi)

private def liftSimplex {n p : ℕ} (s : Simplex n (p + 1)) : Simplex (n + 1) (p + 1) :=
  (Fin.snoc s.1 (Fin.last p),
    (Equiv.Perm.decomposeFin.symm (0, s.2)).trans (finRotate (n + 1)).symm)

private theorem lift_zero {n p : ℕ} (s : Simplex n (p + 1)) :
    (liftSimplex s).2 0 = Fin.last n := by
  simp only [liftSimplex, Equiv.trans_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
    rotate_symm_zero]

private theorem lift_succ {n p : ℕ} (s : Simplex n (p + 1)) (i : Fin n) :
    (liftSimplex s).2 i.succ = (s.2 i).castSucc := by
  simp only [liftSimplex, Equiv.trans_apply, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply, rotate_symm_succ]

private theorem lift_vertex {n p : ℕ} (s : Simplex n (p + 1)) (j : Fin (n + 1)) :
    vertex (liftSimplex s) j.succ = topFace (vertex s j) := by
  funext i
  apply Fin.lastCases (motive := fun i =>
    vertex (liftSimplex s) j.succ i = topFace (vertex s j) i) ?_ (fun i => ?_) i
  · have hh : (liftSimplex s).2.symm (Fin.last n) = 0 :=
      (liftSimplex s).2.symm_apply_eq.mpr (lift_zero s).symm
    apply Fin.ext
    have hj : 0 < j.val + 1 := by omega
    simp only [vertex, topFace, hh, Fin.val_zero, Fin.val_succ, hj, ite_true, Fin.snoc_last]
    simp [liftSimplex]
  · have hh : (liftSimplex s).2.symm i.castSucc = (s.2.symm i).succ :=
      (liftSimplex s).2.symm_apply_eq.mpr (by rw [lift_succ, Equiv.apply_symm_apply])
    apply Fin.ext
    simp only [vertex, topFace, hh, Fin.val_succ, Nat.add_lt_add_iff_right, Fin.snoc_castSucc]
    simp [liftSimplex]

private theorem lift_injective {n p : ℕ} :
    Function.Injective (liftSimplex : Simplex n (p + 1) → _) := by
  intro s t h
  apply Prod.ext
  · funext i
    have hh := congrArg (fun u : Simplex (n + 1) (p + 1) => u.1 i.castSucc) h
    simpa [liftSimplex] using hh
  · apply Equiv.ext
    intro i
    have hh := congrArg (fun u : Simplex (n + 1) (p + 1) => u.2 i.succ) h
    exact Fin.castSucc_injective _ (by simpa only [lift_succ] using hh)

private theorem lift_surjective {n p : ℕ} (s : Simplex (n + 1) (p + 1))
    (h₀ : s.2 0 = Fin.last n) (h₁ : s.1 (Fin.last n) = Fin.last p) :
    ∃ t, liftSimplex t = s := by
  let e := s.2.trans (finRotate (n + 1))
  let D := Equiv.Perm.decomposeFin (n := n)
  have he : (D e).1 = 0 := by
    have h := congrArg (fun a : Equiv.Perm (Fin (n + 1)) => a 0) (D.symm_apply_apply e)
    change D.symm (D e) 0 = e 0 at h
    have hl : D.symm (D e) 0 = (D e).1 := by
      obtain ⟨i, t⟩ := D e
      exact Equiv.Perm.decomposeFin_symm_apply_zero i t
    rw [hl] at h
    simpa only [e, Equiv.trans_apply, h₀, finRotate_last] using h
  refine ⟨(Fin.init s.1, (D e).2), ?_⟩
  apply Prod.ext
  · change Fin.snoc (Fin.init s.1) (Fin.last p) = s.1
    rw [← h₁, Fin.snoc_init_self]
  · change (D.symm (0, (D e).2)).trans (finRotate (n + 1)).symm = s.2
    rw [← he, Prod.eta, D.symm_apply_apply]
    apply Equiv.ext
    intro i
    simp [e]

private theorem door_lift {n p : ℕ} {L : Grid (n + 1) (p + 1) → Fin (n + 2)}
    (hu : Upper L) (s : Simplex n (p + 1)) :
    doorAt L (liftSimplex s, 0) ↔ Function.Bijective (topLabel L hu ∘ vertex s) := by
  let f := topLabel L hu ∘ vertex s
  have he (j : Fin (n + 1)) :
      L (vertex (liftSimplex s) j.succ) = (f j).castSucc := by
    rw [lift_vertex]
    exact (topLabel_castSucc hu _).symm
  simp only [doorAt, door_iff_embedding, Fin.succAbove_zero, Function.comp_def, he]
  change (∀ j, (f j).castSucc ≠ Fin.last (n + 1)) ∧
    Function.Injective (Fin.castSucc ∘ f) ∧
    (∀ a, a ≠ Fin.last (n + 1) → ∃ j, (f j).castSucc = a) ↔ Function.Bijective f
  constructor
  · rintro ⟨_, hi, hs⟩
    refine ⟨fun j t h => hi (congrArg Fin.castSucc h), fun a => ?_⟩
    obtain ⟨j, hj⟩ := hs a.castSucc (Fin.castSucc_ne_last a)
    exact ⟨j, Fin.castSucc_injective _ hj⟩
  · intro ⟨hi, hs⟩
    refine ⟨fun j => Fin.castSucc_ne_last (f j), (Fin.castSucc_injective _).comp hi, ?_⟩
    intro a ha
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq ha
    rw [Fin.succAbove_last] at hb
    obtain ⟨j, hj⟩ := hs b
    exact ⟨j, (congrArg Fin.castSucc hj).trans hb⟩

private theorem lift_inactive {n p : ℕ} (s : Simplex n (p + 1)) :
    ¬ Active (liftSimplex s, 0) := by
  change ¬ ((liftSimplex s).1 ((liftSimplex s).2 0)).val + 1 < p + 1
  rw [lift_zero]
  simp [liftSimplex]

/-- Counting doors by simplex and by facet gives the dimension induction. -/
private theorem kuhn_parity (n p : ℕ) (L : Grid n (p + 1) → Fin (n + 1))
    (hl : Lower L) (hu : Upper L) :
    (∑ s : Simplex n (p + 1), weight (Function.Bijective (L ∘ vertex s))) = 1 := by
  induction n with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have h (s : Simplex 0 (p + 1)) : Function.Bijective (L ∘ vertex s) :=
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun i => ⟨i, Subsingleton.elim _ _⟩⟩
    have : Unique (Simplex 0 (p + 1)) :=
      ⟨⟨fun i => i.elim0, Equiv.refl _⟩, fun s => Subsingleton.elim _ _⟩
    simp only [weight, ite_eq_left (h _)]
    simp
  | succ n ih =>
    have hsum : (∑ x : Deleted (n + 1) (p + 1), weight (doorAt L x)) =
        ∑ s : Simplex (n + 1) (p + 1), weight (Function.Bijective (L ∘ vertex s)) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => sum_doors (L ∘ vertex s)
    rw [← hsum, sum_boundary]
    conv_rhs =>
      rw [← ih (topLabel L hu) (lower_topLabel hl hu) (upper_topLabel hu), sum_weight]
    symm
    refine Finset.sum_bij (fun s _ => (liftSimplex s, 0)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨lift_inactive s, (door_lift hu s).2 hs⟩
    · intro s _ t _ h
      exact lift_injective (congrArg Prod.fst h)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨hk, h₀, h₁⟩ := boundary_shape hl hu x hx.1 hx.2
      obtain ⟨s, hs⟩ := lift_surjective x.1 h₀ h₁
      have he : (liftSimplex s, 0) = x := Prod.ext hs hk.symm
      refine ⟨s, ?_, he⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (door_lift hu s).1 (he.symm ▸ hx.2)

/-- Take the first true coordinate, with the last label reserved for the all-false case. -/
private noncomputable def reduced {n p : ℕ} (lab : Grid n (p + 1) → Fin n → Prop)
    (v : Grid n (p + 1)) : Fin (n + 1) :=
  if h : ∃ i, lab v i then (Fin.find _ h).castSucc else Fin.last n

private theorem reduced_hit {n p : ℕ} {lab : Grid n (p + 1) → Fin n → Prop}
    {v : Grid n (p + 1)} {i : Fin n} (h : reduced lab v = i.castSucc) : lab v i := by
  unfold reduced at h
  split_ifs at h with hl
  · have he := Fin.castSucc_injective _ h
    exact he ▸ Fin.find_spec hl
  · exact False.elim (Fin.castSucc_ne_last i h.symm)

private theorem reduced_le {n p : ℕ} {lab : Grid n (p + 1) → Fin n → Prop}
    {v : Grid n (p + 1)} {i : Fin n} (h : lab v i) : (reduced lab v).val ≤ i.val := by
  unfold reduced
  rw [dite_eq_left ⟨i, h⟩]
  change (Fin.find (lab v) ⟨i, h⟩).val ≤ i.val
  by_contra! hi
  exact Fin.find_min ⟨i, h⟩ (show i < Fin.find (lab v) ⟨i, h⟩ from hi) h

private theorem grid_signs (n p : ℕ) (lab : Grid n (p + 1) → Fin n → Prop)
    (hl : ∀ v i, (v i).val = 0 → ¬ lab v i)
    (hu : ∀ v i, (v i).val = p + 1 → lab v i) :
    ∃ s : Simplex n (p + 1),
      (∀ i, ∃ j, lab (vertex s j) i) ∧ (∃ j, ∀ i, ¬ lab (vertex s j) i) := by
  have hh := kuhn_parity n p (reduced lab)
    (fun v i hi h => hl v i hi (reduced_hit h)) (fun v i hi => reduced_le (hu v i hi))
  have hs : ∃ s : Simplex n (p + 1), Function.Bijective (reduced lab ∘ vertex s) := by
    by_contra! hn
    simp only [weight, ite_eq_right (hn _), Finset.sum_const_zero] at hh
    exact zero_ne_one hh
  obtain ⟨s, hs⟩ := hs
  refine ⟨s, fun i => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hs.2 i.castSucc
    exact ⟨j, reduced_hit hj⟩
  · obtain ⟨j, hj⟩ := hs.2 (Fin.last n)
    refine ⟨j, fun i h => ?_⟩
    have hh := reduced_le h
    change reduced lab (vertex s j) = _ at hj
    rw [hj, Fin.val_last] at hh
    exact (Nat.not_le_of_lt i.isLt) hh

private theorem analytic : BrouwerCubeStatement := by
  intro n f hf hm
  let C := Set.Icc (0 : Fin n → ℝ) 1
  have hC : IsCompact C := isCompact_Icc
  have h0 : (0 : Fin n → ℝ) ∈ C := ⟨le_rfl, zero_le_one⟩
  have hdisp : ContinuousOn (fun a => dist (f a) a) C := by fun_prop
  obtain ⟨x, hx, hmin⟩ := hC.exists_isMinOn ⟨0, h0⟩ hdisp
  by_contra! hfix
  let d := dist (f x) x
  have hd : 0 < d := dist_pos.mpr (hfix x hx)
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hC.uniformContinuousOn_of_continuous hf) (d / 2)
      (by positivity)
  obtain ⟨p, hp⟩ := exists_nat_one_div_lt (lt_min hδ (show 0 < d / 2 by positivity))
  let scale : Grid n (p + 1) → Fin n → ℝ := fun v i => ((v i).val : ℝ) / (p + 1)
  have hp0 : (0 : ℝ) < p + 1 := by positivity
  have hscale (v) : scale v ∈ C := by
    constructor
    · intro i
      change 0 ≤ ((v i).val : ℝ) / (p + 1)
      positivity
    · intro i
      change ((v i).val : ℝ) / (p + 1) ≤ 1
      rw [div_le_iff₀ hp0, one_mul]
      exact_mod_cast Nat.le_of_lt_succ (v i).isLt
  have htop (v : Grid n (p + 1)) (i : Fin n) (hi : (v i).val = p + 1) :
      scale v i = 1 := by
    simp [scale, hi, ne_of_gt hp0]
  let lab : Grid n (p + 1) → Fin n → Prop := fun v i =>
    (v i).val = p + 1 ∨ f (scale v) i < scale v i
  obtain ⟨s, hrs, j₀, hj₀⟩ := grid_signs n p lab (by
    intro v i hi h
    rcases h with h | h
    · omega
    · have hnonneg : 0 ≤ f (scale v) i := (hm (hscale v)).1 i
      simp [scale, hi] at h
      linarith) (fun _ _ h => Or.inl h)
  let z := scale (vertex s 0)
  have hz : z ∈ C := hscale _
  have hdist (j : Fin (n + 1)) : dist (scale (vertex s j)) z ≤ 1 / (p + 1) := by
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    have hbit : ¬ (s.2.symm i).val < (0 : Fin (n + 1)).val := by simp
    rw [Real.dist_eq]
    change |((vertex s j i).val : ℝ) / (p + 1) -
      ((vertex s 0 i).val : ℝ) / (p + 1)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hp0, div_le_div_iff_of_pos_right hp0]
    simp only [vertex, hbit, ite_false, add_zero, Nat.cast_add]
    split <;> simp
  have hfx (j : Fin (n + 1)) : dist (f (scale (vertex s j))) (f z) < d / 2 :=
    huc _ (hscale _) _ hz ((hdist j).trans_lt (hp.trans_le (min_le_left _ _)))
  have hcontr : dist (f z) z < d := by
    refine (dist_pi_lt_iff hd).2 fun i => ?_
    obtain ⟨j, hj⟩ := hrs i
    have hr : f (scale (vertex s j)) i ≤ scale (vertex s j) i := by
      rcases hj with h | h
      · rw [htop _ _ h]
        exact (hm (hscale _)).2 i
      · exact h.le
    have hs : scale (vertex s j₀) i ≤ f (scale (vertex s j₀)) i :=
      le_of_not_gt fun h => hj₀ i (Or.inr h)
    have hfv (k : Fin (n + 1)) :
        |f (scale (vertex s k)) i - f z i| < d / 2 := by
      exact Real.dist_eq _ _ ▸ (dist_pi_lt_iff (by positivity)).1 (hfx k) i
    have hv (k : Fin (n + 1)) : |scale (vertex s k) i - z i| < d / 2 := by
      rw [← Real.dist_eq]
      exact ((dist_pi_le_iff (by positivity)).1 (hdist k) i).trans_lt
        (hp.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt]
    obtain ⟨ha, _⟩ := abs_lt.mp (hfv j)
    obtain ⟨_, hb⟩ := abs_lt.mp (hv j)
    obtain ⟨_, hc⟩ := abs_lt.mp (hfv j₀)
    obtain ⟨he, _⟩ := abs_lt.mp (hv j₀)
    constructor <;> linarith
  exact (not_lt_of_ge (hmin hz)) hcontr

end Brouwer

lemma brouwer : BrouwerCubeStatement :=
  Brouwer.analytic

namespace OfBrouwer

theorem continuous_acc (C : BCircuit) : Continuous (fun q : ℕ → ℝ => C.acc q) := by
  induction C with
  | leaf b => exact continuous_const
  | coin r hr lo hi hlo hhi =>
      exact (continuous_const.mul hlo).add (continuous_const.mul hhi)
  | sample m lo hi hlo hhi =>
      have hm : Continuous (fun q : ℕ → ℝ => q m) := continuous_apply m
      exact ((continuous_const.sub hm).mul hlo).add (hm.mul hhi)

def extend {N : ℕ} (c : Fin N → ℝ) (n : ℕ) : ℝ :=
  if h : n < N then c ⟨n, h⟩ else 0

theorem continuous_extend (N : ℕ) :
    Continuous (extend : (Fin N → ℝ) → (ℕ → ℝ)) := by
  apply continuous_pi
  intro n
  by_cases hn : n < N
  · simpa only [extend, dite_eq_left hn] using
      (continuous_apply (⟨n, hn⟩ : Fin N) : Continuous (fun c : Fin N → ℝ => c ⟨n, hn⟩))
  · simpa only [extend, dite_eq_right hn] using
      (continuous_const : Continuous (fun _ : Fin N → ℝ => (0 : ℝ)))

theorem clamp_fixed {x a t : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hfix : max 0 (min 1 (x + a - t)) = x) :
    (t < a → x = 1) ∧ (a < t → x = 0) := by
  constructor
  · intro h
    by_cases h₁ : 1 ≤ x + a - t
    · simpa only [min_eq_left h₁, max_eq_right zero_le_one] using hfix.symm
    · rw [min_eq_right (le_of_not_ge h₁), max_eq_right (by linarith)] at hfix
      linarith
  · intro h
    have h₁ : x + a - t ≤ 1 := by linarith
    rw [min_eq_right h₁, max_def] at hfix
    split at hfix <;> linarith

def cube : Set (ℕ → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 1)

def constraint (s : ℕ → ℕ) (n : ℕ) : Set (ℕ → ℝ) :=
  ({q | (roCircuit s n).acc q ≤ (roThreshold s n : ℝ)} ∪ {q | q n = 1}) ∩
  ({q | (roThreshold s n : ℝ) ≤ (roCircuit s n).acc q} ∪ {q | q n = 0})

def stage (s : ℕ → ℕ) (N : ℕ) : Set (ℕ → ℝ) :=
  cube ∩ ⋂ n < N, constraint s n

theorem stage_closed (s : ℕ → ℕ) (N : ℕ) : IsClosed (stage s N) := by
  refine (isClosed_set_pi (fun _ _ => isClosed_Icc)).inter (isClosed_iInter fun n => isClosed_iInter fun _ => ?_)
  have ha := continuous_acc (roCircuit s n)
  have he : Continuous (fun q : ℕ → ℝ => q n) := continuous_apply n
  exact ((isClosed_le ha continuous_const).union (isClosed_eq he continuous_const)).inter
    ((isClosed_le continuous_const ha).union (isClosed_eq he continuous_const))

theorem stage_nonempty (hB : BrouwerCubeStatement) (s : ℕ → ℕ) (N : ℕ) :
    (stage s N).Nonempty := by
  let F (c : Fin N → ℝ) (i : Fin N) :=
    max 0 (min 1 (c i + (roCircuit s i).acc (extend c) - (roThreshold s i : ℝ)))
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    exact continuous_const.max (continuous_const.min
      (((continuous_apply i).add ((continuous_acc (roCircuit s i)).comp
        (continuous_extend N))).sub continuous_const))
  have hmaps : Set.MapsTo F (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro c _
    exact ⟨fun i => le_max_left _ _, fun i => max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨c, hc, hfixed⟩ := hB N F hF.continuousOn hmaps
  refine ⟨extend c, ?_, ?_⟩
  · intro n _
    by_cases hn : n < N
    · simpa only [extend, dite_eq_left hn] using
        (show c ⟨n, hn⟩ ∈ Set.Icc (0 : ℝ) 1 from ⟨hc.1 ⟨n, hn⟩, hc.2 ⟨n, hn⟩⟩)
    · simp [extend, hn]
  · refine Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_
    have h := clamp_fixed (hc.1 ⟨n, hn⟩) (hc.2 ⟨n, hn⟩)
      (congrFun hfixed ⟨n, hn⟩)
    constructor
    · by_cases ht : (roThreshold s n : ℝ) < (roCircuit s n).acc (extend c)
      · exact Or.inr (by simpa only [Set.mem_ofPred_eq, extend, dite_eq_left hn] using h.1 ht)
      · exact Or.inl (le_of_not_gt ht)
    · by_cases ht : (roCircuit s n).acc (extend c) < (roThreshold s n : ℝ)
      · exact Or.inr (by simpa only [Set.mem_ofPred_eq, extend, dite_eq_left hn] using h.2 ht)
      · exact Or.inl (le_of_not_gt ht)

theorem consistent_exists (hB : BrouwerCubeStatement) (s : ℕ → ℕ) :
    ∃ q, ROConsistent s q := by
  have hcompact : IsCompact (stage s 0) := by
    simpa [stage, cube] using
      (isCompact_univ_pi (fun _ : ℕ => isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  have hdecreasing (N : ℕ) : stage s (N + 1) ⊆ stage s N := by
    intro q hq
    refine ⟨hq.1, Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hq.2 n) (Nat.lt_succ_of_lt hn)
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (stage s) hdecreasing (stage_nonempty hB s) hcompact (stage_closed s)
  have hstage := Set.mem_iInter.mp hq
  refine ⟨q, fun n => (hstage 0).1 n (Set.mem_univ n), fun n => ?_⟩
  have h : q ∈ constraint s n :=
    Set.mem_iInter.mp (Set.mem_iInter.mp (hstage (n + 1)).2 n) (Nat.lt_succ_self n)
  exact ⟨fun ht => h.1.resolve_left (not_le_of_gt ht),
    fun ht => h.2.resolve_left (not_le_of_gt ht)⟩

theorem rat_surjective (r : ℚ) : ∃ c, ratOfNat c = r := by
  have hden := congrArg (fun n : ℕ => (n : ℚ))
    (Nat.sub_add_cancel (Nat.succ_le_of_lt r.den_pos))
  simp only [Nat.cast_add, Nat.cast_one] at hden
  by_cases hn : 0 ≤ r.num
  · refine ⟨Nat.pair (2 * r.num.natAbs) (r.den - 1), ?_⟩
    have hz : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hn
    simp only [ratOfNat, Nat.unpair_pair, show 2 * r.num.natAbs % 2 = 0 by omega,
      ite_true, show 2 * r.num.natAbs / 2 = r.num.natAbs by omega]
    rw [hden, ← Int.cast_natCast, hz, Rat.num_div_den]
  · have hp : 0 < r.num.natAbs := by omega
    refine ⟨Nat.pair (2 * r.num.natAbs - 1) (r.den - 1), ?_⟩
    have hz : -(r.num.natAbs : ℤ) = r.num := by omega
    simp only [ratOfNat, Nat.unpair_pair, show (2 * r.num.natAbs - 1) % 2 ≠ 0 by omega,
      ite_false, show (2 * r.num.natAbs - 1 + 1) / 2 = r.num.natAbs by omega]
    rw [hden, ← Int.cast_natCast, ← Int.cast_neg, hz, Rat.num_div_den]

theorem name_exists (q : ℕ → ℝ) : ∃ r, NamesTable r q := by
  have approx (n m : ℕ) :
      ∃ c, |(ratOfNat c : ℝ) - q n| < (1 / 2 : ℝ) ^ m := by
    obtain ⟨a, ha⟩ := exists_rat_near (q n) (show 0 < (1 / 2 : ℝ) ^ m by positivity)
    obtain ⟨c, hc⟩ := rat_surjective a
    refine ⟨c, ?_⟩
    rw [hc, abs_sub_comm]
    exact ha
  refine ⟨fun k => (approx k.unpair.1 k.unpair.2).choose, ?_⟩
  intro n m
  simpa only [Nat.unpair_pair] using (approx n m).choose_spec.le

end OfBrouwer

lemma rototal_of_brouwer (hB : BrouwerCubeStatement) : ROTotalTotalityStatement := by
  intro s _
  obtain ⟨q, hq⟩ := OfBrouwer.consistent_exists hB s
  obtain ⟨r, hr⟩ := OfBrouwer.name_exists q
  exact ⟨r, q, hq, hr⟩

theorem main_result : ROTotalityStatement :=
  And.intro (rototal_of_brouwer brouwer) brouwer

end P4.ROTotalTotality
