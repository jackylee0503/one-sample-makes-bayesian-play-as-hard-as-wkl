import Library.P4.Hard.ExactCells
import Library.P4.RegularizedSolutionExistsAndIsRobustlyOptimal
import Library.P4.RegularizedSolutionIsUniqueSampleFree
import Library.P4.RegularizedSolutionsAreAnEffectiveZeroSet
import Library.P4.UniqueZeroInHilbertCubeIsComputable

namespace P4.RobustSelectionOnSampleFreeSliceIsComputable

open P4

namespace Aux_logit_approx

noncomputable section

variable {A : Type} [Fintype A] [Nonempty A]

def histories (J : Type) [Fintype J] [DecidableEq J] : ℕ → Finset (List J)
  | 0 => ∅
  | n + 1 => insert [] ((Finset.univ ×ˢ histories J n).image (fun p => p.1 :: p.2))

lemma mem_histories {J : Type} [Fintype J] [DecidableEq J] {h : List J} {n : ℕ}
    (hh : h.length < n) : h ∈ histories J n := by
  induction n generalizing h with
  | zero => omega
  | succ n ih =>
    cases h with
    | nil => simp [histories]
    | cons j h =>
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(j,h), Finset.mem_product.mpr ⟨Finset.mem_univ _, ih (by simp at hh; omega)⟩, rfl⟩

lemma box {I : Type} [Fintype I] (B : ℝ) (hB : 0 < B) (F : (I → ℝ) → I → ℝ)
    (hc : ∀ k, Continuous (fun z => F z k))
    (hb : ∀ z, (∀ k, |z k| ≤ B) → ∀ k, |F z k| ≤ B) :
    ∃ z, (∀ k, |z k| ≤ B) ∧ F z = z := by
  let e := Fintype.equivFin I
  let g := fun y : Fin (Fintype.card I) → ℝ => fun k => 2 * B * y (e k) - B
  let f := fun y => fun j => (F (g y) (e.symm j) + B) / (2 * B)
  have hg : Continuous g := continuous_pi fun k => by unfold g; fun_prop
  have hf : Continuous f := continuous_pi fun j =>
    (((hc (e.symm j)).comp hg).add continuous_const).div_const _
  have bound : ∀ y ∈ Set.Icc (0 : Fin (Fintype.card I) → ℝ) 1, ∀ k, |g y k| ≤ B := by
    intro y hy k
    have l : 0 ≤ y (e k) := hy.1 _
    have r : y (e k) ≤ 1 := hy.2 _
    dsimp [g]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  obtain ⟨y, hy, he⟩ := ROTotalTotality.brouwer _ f hf.continuousOn (by
    intro y hy
    constructor
    · intro j
      change 0 ≤ (F (g y) (e.symm j) + B) / (2 * B)
      exact div_nonneg (by linarith [(abs_le.mp (hb _ (bound y hy) (e.symm j))).1]) (by positivity)
    · intro j
      change (F (g y) (e.symm j) + B) / (2 * B) ≤ 1
      rw [div_le_iff₀ (by positivity)]
      linarith [(abs_le.mp (hb _ (bound y hy) (e.symm j))).2])
  refine ⟨g y, bound y hy, funext fun k => ?_⟩
  have eq := congrFun he (e k)
  simp only [f, e.symm_apply_apply] at eq
  rw [div_eq_iff (by positivity)] at eq
  dsimp [g]
  linarith

def total (δ : ℝ) (q : A → ℝ) := ∑ a, Real.exp (q a / δ)

def choice (δ : ℝ) (q : A → ℝ) (a : A) := Real.exp (q a / δ) / total δ q

lemma total_pos (δ : ℝ) (q : A → ℝ) : 0 < total δ q :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma choice_pos (δ : ℝ) (q : A → ℝ) (a : A) : 0 < choice δ q a :=
  div_pos (Real.exp_pos _) (total_pos _ _)

lemma choice_sum (δ : ℝ) (q : A → ℝ) : ∑ a, choice δ q a = 1 := by
  unfold choice
  rw [← Finset.sum_div]
  exact div_self (total_pos δ q).ne'

lemma choice_eq {δ : ℝ} (hd : 0 < δ) (q : A → ℝ) (a : A) :
    δ * Real.log (total δ q) + δ * Real.log (choice δ q a) = q a := by
  rw [choice, Real.log_div (Real.exp_pos _).ne' (total_pos _ _).ne', Real.log_exp]
  field_simp
  ring

def entropy (p : A → ℝ) := ∑ a, p a * Real.log (p a)

lemma entropy_bound (p : A → ℝ) (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) :
    -Real.log (Fintype.card A) ≤ entropy p ∧ entropy p ≤ 0 := by
  have hc : 0 < (Fintype.card A : ℝ) := by positivity
  constructor
  · have h : ∑ a, (p a * (-Real.log (Fintype.card A) - Real.log (p a))) ≤
        ∑ a : A, (1 / (Fintype.card A : ℝ) - p a) := by
      apply Finset.sum_le_sum
      intro a _
      have t := Real.log_le_sub_one_of_pos (div_pos (one_pos) (mul_pos hc (hp a)))
      rw [Real.log_div one_ne_zero (mul_pos hc (hp a)).ne', Real.log_one,
        Real.log_mul hc.ne' (hp a).ne'] at t
      calc
        _ ≤ p a * (1 / ((Fintype.card A : ℝ) * p a) - 1) := by
          apply mul_le_mul_of_nonneg_left _ (hp a).le
          linarith
        _ = _ := by have := hp a; field_simp
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] at h
    unfold entropy
    linarith
  · apply Finset.sum_nonpos
    intro a _
    exact mul_nonpos_of_nonneg_of_nonpos (hp a).le (Real.log_nonpos (hp a).le
      ((Finset.single_le_sum (fun b _ => (hp b).le) (Finset.mem_univ a)).trans_eq hs))

lemma weighted {J : Type} (p f : J → ℝ) [Fintype J] (hp : ∀ j, 0 ≤ p j)
    (C : ℝ) (hf : ∀ j, |f j| ≤ C) :
    |∑ j, p j * f j| ≤ (∑ j, p j) * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul, abs_of_nonneg (hp j)]
    exact mul_le_mul_of_nonneg_left (hf j) (hp j)

lemma value_bound {δ B t : ℝ} (hd : 0 < δ) (q : A → ℝ) (hq : ∀ a, |q a| ≤ B)
    (p : A → ℝ) (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |δ * Real.log (total δ q) + δ * t * entropy p| ≤ B + δ * Real.log (Fintype.card A) := by
  have avg := weighted (choice δ q) q (fun a => (choice_pos _ _ a).le) B hq
  rw [choice_sum, one_mul] at avg
  have eq : ∑ a, choice δ q a * q a =
      δ * Real.log (total δ q) + δ * entropy (choice δ q) := by
    calc
      _ = ∑ a, choice δ q a * (δ * Real.log (total δ q) + δ * Real.log (choice δ q a)) :=
        Finset.sum_congr rfl fun a _ => by rw [choice_eq hd]
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, choice_sum, one_mul,
          entropy, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
  rw [eq, abs_le] at avg
  obtain ⟨l, r⟩ := entropy_bound _ (choice_pos δ q) (choice_sum δ q)
  obtain ⟨l', r'⟩ := entropy_bound p hp hs
  have h := mul_le_mul_of_nonpos_right ht' r'
  have h' := mul_nonpos_of_nonneg_of_nonpos ht r'
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

variable [DecidableEq A]

omit [Nonempty A] in
lemma peer_sum (i : Bool) (a : A) (p : A → ℝ) (hs : ∑ b, p b = 1) :
    (∑ j : Bool → A, if j i = a then p (j (!i)) else 0) = 1 := by
  rw [← (Equiv.boolArrowEquivProd A).symm.sum_comp, Fintype.sum_prod_type]
  cases i
  · simp [Equiv.boolArrowEquivProd, hs]
  · rw [Finset.sum_comm]
    simp [Equiv.boolArrowEquivProd, hs]

def reach (x : Bool → List (Bool → A) → A → ℝ) (i : Bool) (h : List (Bool → A)) :=
  h.reverseRecOn (motive := fun _ => ℝ) 1 (fun g j r => r * x i g (j i))

omit [Fintype A] [Nonempty A] [DecidableEq A] in
lemma reach_step (x : Bool → List (Bool → A) → A → ℝ) (i : Bool) (h : List (Bool → A))
    (j : Bool → A) : reach x i (h ++ [j]) = reach x i h * x i h (j i) := by
  simp [reach]

omit [Nonempty A] in
lemma mass_sum (x : Bool → List (Bool → A) → A → ℝ) (w : Bool → ℝ)
    (D : Bool → List (Bool → A) → ℝ)
    (hs : ∀ i h, ∑ b, x i h b = 1)
    (hD : ∀ i h a, (∑ j : Bool → A, (if j i = a then D i (h ++ [j]) else 0)) = D i h)
    (i : Bool) (h : List (Bool → A)) (a : A) :
    (∑ j : Bool → A, if j i = a then w i * reach x (!i) (h ++ [j]) + D i (h ++ [j]) else 0)
      = w i * reach x (!i) h + D i h := by
  calc
    _ = ∑ j : Bool → A, (w i * reach x (!i) h * (if j i = a then x (!i) h (j (!i)) else 0) +
        (if j i = a then D i (h ++ [j]) else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [reach_step]
      split <;> simp [mul_assoc]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, peer_sum i a _ (hs _ _), mul_one, hD]

end
end Aux_logit_approx

open Aux_logit_approx

theorem logit_approx (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (δ : ℝ) (hδ : 0 < δ)
    (w : Bool → ℝ) (D : Bool → List (Bool → A) → ℝ)
    (u : Bool → List (Bool → A) → (Bool → A) → ℝ)
    (hw : ∀ i, 0 < w i) (hD0 : ∀ i h, 0 ≤ D i h) (hD1 : ∀ i, w i + D i [] = 1)
    (hD : ∀ i h a, (∑ j : Bool → A, (if j i = a then D i (h ++ [j]) else 0)) = D i h)
    (hu0 : ∀ i h j, 0 ≤ u i h j) (hu1 : ∀ h j, u true h j + u false h j = 1) (N : ℕ) :
    ∃ (x : Bool → List (Bool → A) → A → ℝ) (R V : Bool → List (Bool → A) → ℝ),
      (∀ i h a, 0 < x i h a) ∧ (∀ i h, (∑ a : A, x i h a) = 1) ∧
      (∀ i, R i [] = 1) ∧ (∀ i h j, R i (h ++ [j]) = R i h * x i h (j i)) ∧
      (∀ i h, |V i h| ≤ 2 + 2 * δ * Real.log (Fintype.card A)) ∧
      (∀ i h a, h.length < N →
        |(w i * R (!i) h + D i h) * (V i h + δ * Real.log (x i h a)) -
          ((∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
              (1 / 2 * u i h j + 1 / 2 * V i (h ++ [j])) else 0)) +
            δ * (w i * R (!i) h) * (∑ b : A, x (!i) h b * Real.log (x (!i) h b)))|
          ≤ (1 / 2 : ℝ) ^ N * (w i * R (!i) h + D i h)) := by
  let H := ↥(histories (Bool → A) N)
  let I := Bool × H × A
  let L := δ * Real.log (Fintype.card A)
  let B := 1 + L
  have hL : 0 ≤ L := mul_nonneg hδ.le (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))
  have hB : 0 < B := by unfold B; linarith
  -- Extend the finite score vector by zero at histories beyond the horizon.
  let q := fun (z : I → ℝ) (i : Bool) (h : List (Bool → A)) (a : A) =>
    if hh : h ∈ histories (Bool → A) N then z (i, ⟨h,hh⟩, a) else 0
  let x := fun z i h => choice δ (q z i h)
  let R := fun z => reach (x z)
  let m := fun z i h => w i * R z (!i) h + D i h
  let V := fun z i h => δ * Real.log (total δ (q z i h)) +
    δ * (w i * R z (!i) h / m z i h) * entropy (x z (!i) h)
  let F := fun (z : I → ℝ) (k : I) =>
    (∑ j : Bool → A, if j k.1 = k.2.2 then
      m z k.1 (k.2.1.val ++ [j]) *
        (1 / 2 * u k.1 k.2.1.val j + 1 / 2 * V z k.1 (k.2.1.val ++ [j])) else 0) /
      m z k.1 k.2.1.val
  have xp : ∀ z i h a, 0 < x z i h a := fun _ _ _ _ => choice_pos _ _ _
  have xs : ∀ z i h, ∑ a, x z i h a = 1 := fun _ _ _ => choice_sum _ _
  have rp : ∀ z i h, 0 < R z i h := by
    intro z i h
    induction h using List.reverseRecOn with
    | nil => simp [R, reach]
    | append_singleton h j ih =>
      simp only [R, reach_step]
      exact mul_pos ih (xp z i h (j i))
  have mp : ∀ z i h, 0 < m z i h := by
    intro z i h
    cases h with
    | nil => simp [m, R, reach, hD1]
    | cons j h =>
      exact add_pos_of_pos_of_nonneg (mul_pos (hw i) (rp z _ _)) (hD0 i _)
  have cq : ∀ i h a, Continuous (fun z => q z i h a) := by
    intro i h a
    unfold q
    split
    · exact continuous_apply _
    · exact continuous_const
  have ct : ∀ i h, Continuous (fun z => total δ (q z i h)) := by
    intro i h
    unfold total
    exact continuous_finsetSum _ fun a _ => ((cq i h a).div_const δ).rexp
  have cx : ∀ i h a, Continuous (fun z => x z i h a) := fun i h a =>
    ((cq i h a).div_const δ).rexp.div (ct i h) (fun _ => (total_pos _ _).ne')
  have cr : ∀ i h, Continuous (fun z => R z i h) := by
    intro i h
    induction h using List.reverseRecOn with
    | nil => simpa [R, reach] using (continuous_const (y := (1 : ℝ)) (X := I → ℝ))
    | append_singleton h j ih =>
      simp only [R, reach_step]
      exact ih.mul (cx i h (j i))
  have cm : ∀ i h, Continuous (fun z => m z i h) := fun i h =>
    (continuous_const.mul (cr (!i) h)).add continuous_const
  have cv : ∀ i h, Continuous (fun z => V z i h) := by
    intro i h
    have ce : Continuous (fun z => entropy (x z (!i) h)) := by
      unfold entropy
      exact continuous_finsetSum _ fun a _ =>
        (cx _ _ _).mul ((cx _ _ _).log (fun z => (xp z (!i) h a).ne'))
    exact (continuous_const.mul ((ct i h).log (fun _ => (total_pos _ _).ne'))).add
      ((continuous_const.mul ((continuous_const.mul (cr (!i) h)).div (cm i h)
        (fun z => (mp z i h).ne'))).mul ce)
  have cf : ∀ k, Continuous (fun z => F z k) := by
    intro k
    unfold F
    apply Continuous.div _ (cm _ _) (fun z => (mp z _ _).ne')
    apply continuous_finsetSum
    intro j _
    split
    · exact (cm _ _).mul (continuous_const.add (continuous_const.mul (cv _ _)))
    · exact continuous_const
  have vb : ∀ z, (∀ k, |z k| ≤ B) → ∀ i h, |V z i h| ≤ B + L := by
    intro z hz i h
    have hq : ∀ a, |q z i h a| ≤ B := by
      intro a
      unfold q
      split
      · exact hz _
      · simpa using hB.le
    have hp := mul_pos (hw i) (rp z (!i) h)
    exact value_bound hδ _ hq _ (xp z (!i) h) (xs z (!i) h)
      (div_nonneg hp.le (mp z i h).le)
      ((div_le_iff₀ (mp z i h)).mpr (by rw [one_mul]; exact le_add_of_nonneg_right (hD0 i h)))
  have fb : ∀ z, (∀ k, |z k| ≤ B) → ∀ k, |F z k| ≤ B := by
    rintro z hz ⟨i, h, a⟩
    let p := fun j : Bool → A => if j i = a then m z i (h.val ++ [j]) else 0
    let f := fun j => 1 / 2 * u i h.val j + 1 / 2 * V z i (h.val ++ [j])
    have hp : ∀ j, 0 ≤ p j := by
      intro j
      unfold p
      split
      · exact (mp _ _ _).le
      · exact le_rfl
    have hf : ∀ j, |f j| ≤ B := by
      intro j
      have hu : u i h.val j ≤ 1 := by
        cases i
        · linarith [hu1 h.val j, hu0 true h.val j]
        · linarith [hu1 h.val j, hu0 false h.val j]
      obtain ⟨l,r⟩ := abs_le.mp (vb z hz i (h.val ++ [j]))
      dsimp [f, B] at l r ⊢
      exact abs_le.mpr ⟨by linarith [hu0 i h.val j], by linarith⟩
    have hsum : ∑ j, p j = m z i h.val := mass_sum (x z) w D (xs z) hD i h.val a
    have bound := weighted p f hp B hf
    rw [hsum] at bound
    dsimp [F]
    rw [abs_div, abs_of_pos (mp z i h.val), div_le_iff₀ (mp z i h.val), mul_comm B]
    simpa only [p, f, ite_mul, zero_mul] using bound
  obtain ⟨z, hz, he⟩ := box B hB F cf fb
  refine ⟨x z, R z, V z, xp z, xs z, fun i => by simp [R, reach], reach_step _, ?_, ?_⟩
  · intro i h
    refine (vb z hz i h).trans ?_
    unfold B L
    linarith
  · intro i h a hh
    have hm := mp z i h
    have hfix := congrFun he (i, ⟨h, mem_histories hh⟩, a)
    dsimp [F] at hfix
    have hq : q z i h a = z (i, ⟨h, mem_histories hh⟩, a) := by
      simp [q, mem_histories hh]
    have hx : V z i h + δ * Real.log (x z i h a) =
        q z i h a + δ * (w i * R z (!i) h / m z i h) * entropy (x z (!i) h) := by
      unfold V x
      linarith [choice_eq hδ (q z i h) a]
    rw [hx, hq, ← hfix]
    change |m z i h * (_ + δ * (w i * R z (!i) h / m z i h) * entropy (x z (!i) h)) -
      (_ + δ * (w i * R z (!i) h) * entropy (x z (!i) h))| ≤ (1 / 2 : ℝ) ^ N * m z i h
    have eq : m z i h * (δ * (w i * R z (!i) h / m z i h) * entropy (x z (!i) h)) =
        δ * (w i * R z (!i) h) * entropy (x z (!i) h) := by
      field_simp
    rw [mul_add, eq, mul_div_cancel₀ _ hm.ne', sub_self, abs_zero]
    exact mul_nonneg (by positivity) hm.le

open Filter Topology

namespace Aux_logit_limit

lemma slice_sum {A : Type} [Fintype A] [DecidableEq A] (i : Bool) (a : A)
    (p : A → ℝ) (hp : ∑ b, p b = 1) :
    (∑ j : Bool → A, if j i = a then p (j (!i)) else 0) = 1 := by
  rw [← (Equiv.boolArrowEquivProd A).symm.sum_comp, Fintype.sum_prod_type]
  cases i <;> simp [Equiv.boolArrowEquivProd, hp]

lemma entropy_bound {A : Type} [Fintype A] (p : A → ℝ) (hp : ∀ b, 0 < p b) :
    -(Fintype.card A : ℝ) ≤ ∑ b, p b * Real.log (p b) := by
  calc
    _ = ∑ _b : A, (-1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp b))
      rw [Real.log_inv] at h
      have h' := mul_le_mul_of_nonneg_left h (hp b).le
      rw [mul_sub, mul_inv_cancel₀ (hp b).ne'] at h'
      linarith [hp b]

lemma lower_bound {A : Type} [Fintype A] [DecidableEq A] (i : Bool) (a : A)
    (δ C m d z v ε : ℝ) (hδ : 0 < δ) (hm : 0 < m) (hd : 0 ≤ d)
    (hz : 0 < z) (hv : v ≤ C) (hε : ε ≤ 1)
    (p : A → ℝ) (hp : ∀ b, 0 < p b)
    (M t : (Bool → A) → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hs : (∑ j, if j i = a then M j else 0) = m + d) (ht : ∀ j, -C ≤ t j)
    (he : |(m + d) * (v + δ * Real.log z) -
      ((∑ j, if j i = a then M j * t j else 0) + δ * m * (∑ b, p b * Real.log (p b)))|
      ≤ ε * (m + d)) :
    Real.exp ((-2 * C - δ * Fintype.card A - 1) / δ) ≤ z := by
  have hsum : (m + d) * (-C) ≤ ∑ j, if j i = a then M j * t j else 0 := by
    rw [← hs, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    split
    · exact mul_le_mul_of_nonneg_left (ht j) (hM j)
    · simp
  have hent : (m + d) * (-(δ * Fintype.card A)) ≤ δ * m * (∑ b, p b * Real.log (p b)) := by
    have h := mul_le_mul_of_nonneg_left (entropy_bound p hp) (mul_pos hδ hm).le
    nlinarith [mul_nonneg hd (mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card A)))]
  have htotal := add_pos_of_pos_of_nonneg hm hd
  have hlog : -2 * C - δ * Fintype.card A - 1 ≤ δ * Real.log z := by
    apply le_of_mul_le_mul_left _ htotal
    linarith [(abs_le.mp he).1, mul_le_mul_of_nonneg_right hε htotal.le,
      mul_le_mul_of_nonneg_left hv htotal.le]
  rw [← Real.exp_log hz, Real.exp_le_exp, div_le_iff₀ hδ]
  linarith

end Aux_logit_limit

open Aux_logit_limit

theorem logit_limit (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (δ : ℝ) (hδ : 0 < δ)
    (w : Bool → ℝ) (D : Bool → List (Bool → A) → ℝ)
    (u : Bool → List (Bool → A) → (Bool → A) → ℝ)
    (hw : ∀ i, 0 < w i) (hD0 : ∀ i h, 0 ≤ D i h) (hD1 : ∀ i, w i + D i [] = 1)
    (hD : ∀ i h a, (∑ j : Bool → A, (if j i = a then D i (h ++ [j]) else 0)) = D i h)
    (hu0 : ∀ i h j, 0 ≤ u i h j) (hu1 : ∀ h j, u true h j + u false h j = 1)
    (happrox : ∀ N : ℕ,
      ∃ (x : Bool → List (Bool → A) → A → ℝ) (R V : Bool → List (Bool → A) → ℝ),
        (∀ i h a, 0 < x i h a) ∧ (∀ i h, (∑ a : A, x i h a) = 1) ∧
        (∀ i, R i [] = 1) ∧ (∀ i h j, R i (h ++ [j]) = R i h * x i h (j i)) ∧
        (∀ i h, |V i h| ≤ 2 + 2 * δ * Real.log (Fintype.card A)) ∧
        (∀ i h a, h.length < N →
          |(w i * R (!i) h + D i h) * (V i h + δ * Real.log (x i h a)) -
            ((∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
                (1 / 2 * u i h j + 1 / 2 * V i (h ++ [j])) else 0)) +
              δ * (w i * R (!i) h) * (∑ b : A, x (!i) h b * Real.log (x (!i) h b)))|
            ≤ (1 / 2 : ℝ) ^ N * (w i * R (!i) h + D i h))) :
    ∃ (x : Bool → List (Bool → A) → A → ℝ) (R V : Bool → List (Bool → A) → ℝ),
      (∀ i h a, 0 < x i h a) ∧ (∀ i h, (∑ a : A, x i h a) = 1) ∧
      (∀ i, R i [] = 1) ∧ (∀ i h j, R i (h ++ [j]) = R i h * x i h (j i)) ∧
      (∀ i h, |V i h| ≤ 2 + 2 * δ * Real.log (Fintype.card A)) ∧
      (∀ i h a,
        (w i * R (!i) h + D i h) * (V i h + δ * Real.log (x i h a)) =
          (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
              (1 / 2 * u i h j + 1 / 2 * V i (h ++ [j])) else 0)) +
            δ * (w i * R (!i) h) * (∑ b : A, x (!i) h b * Real.log (x (!i) h b))) := by
  choose x R V hx hxsum hRnil hRstep hV he using happrox
  let C := 2 + 2 * δ * Real.log (Fintype.card A)
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hV 0 true [])
  have hxle (n : ℕ) (i : Bool) (h : List (Bool → A)) (a : A) : x n i h a ≤ 1 := by
    rw [← hxsum n i h]
    exact Finset.single_le_sum (fun b _ => (hx n i h b).le) (Finset.mem_univ a)
  have hR (n : ℕ) (i : Bool) (h : List (Bool → A)) : 0 < R n i h ∧ R n i h ≤ 1 := by
    induction h using List.reverseRecOn with
    | nil => simp [hRnil]
    | append_singleton h j ih =>
      rw [hRstep]
      exact ⟨mul_pos ih.1 (hx n i h _), (mul_le_mul_of_nonneg_left (hxle n i h _) ih.1.le).trans (by simpa using ih.2)⟩
  have hxlow (n : ℕ) (i : Bool) (h : List (Bool → A)) (a : A) (hn : h.length < n) :
      Real.exp ((-2 * C - δ * Fintype.card A - 1) / δ) ≤ x n i h a := by
    refine lower_bound i a δ C (w i * R n (!i) h) (D i h) _ _ _ hδ
      (mul_pos (hw i) (hR n _ _).1) (hD0 i h) (hx n i h a) (abs_le.mp (hV n i h)).2
      (pow_le_one₀ (by norm_num) (by norm_num)) (x n (!i) h) (hx n (!i) h)
      (fun j => w i * R n (!i) (h ++ [j]) + D i (h ++ [j]))
      (fun j => 1 / 2 * u i h j + 1 / 2 * V n i (h ++ [j])) ?_ ?_ ?_ (he n i h a hn)
    · exact fun j => add_nonneg (mul_pos (hw i) (hR n _ _).1).le (hD0 i _)
    · simp_rw [hRstep, ← mul_assoc, ite_add_zero, Finset.sum_add_distrib,
        ← mul_ite_zero, ← Finset.mul_sum, slice_sum i a _ (hxsum n (!i) h), hD, mul_one]
    · intro j
      have := (abs_le.mp (hV n i (h ++ [j]))).1
      change -C ≤ V n i (h ++ [j]) at this
      linarith [hu0 i h j]

  let X := {f : Bool → List (Bool → A) → A → ℝ | ∀ i h a, f i h a ∈ Set.Icc (0 : ℝ) 1}
  let Y := {f : Bool → List (Bool → A) → ℝ | ∀ i h, f i h ∈ Set.Icc (0 : ℝ) 1}
  let Z := {f : Bool → List (Bool → A) → ℝ | ∀ i h, f i h ∈ Set.Icc (-C) C}
  have hX : IsCompact X := by
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_Icc
  have hY : IsCompact Y := by
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have hZ : IsCompact Z := by
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨⟨x₀, R₀, V₀⟩, _, φ, hφ, hlim⟩ :=
    (hX.prod (hY.prod hZ)).tendsto_subseq (x := fun n => (x n, R n, V n)) fun n =>
      ⟨fun i h a => ⟨(hx n i h a).le, hxle n i h a⟩,
       fun i h => ⟨(hR n i h).1.le, (hR n i h).2⟩,
       fun i h => abs_le.mp (hV n i h)⟩
  have tx₀ : Tendsto (fun n => x (φ n)) atTop (𝓝 x₀) := hlim.fst_nhds
  have tR₀ : Tendsto (fun n => R (φ n)) atTop (𝓝 R₀) := hlim.snd_nhds.fst_nhds
  have tV₀ : Tendsto (fun n => V (φ n)) atTop (𝓝 V₀) := hlim.snd_nhds.snd_nhds
  have tx (i h a) : Tendsto (fun n => x (φ n) i h a) atTop (𝓝 (x₀ i h a)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp tx₀ i) h) a
  have tR (i h) : Tendsto (fun n => R (φ n) i h) atTop (𝓝 (R₀ i h)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp tR₀ i) h
  have tV (i h) : Tendsto (fun n => V (φ n) i h) atTop (𝓝 (V₀ i h)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp tV₀ i) h
  have hfar (h : List (Bool → A)) : ∀ᶠ n in atTop, h.length < φ n :=
    hφ.tendsto_atTop.eventually (eventually_gt_atTop h.length)
  have hpos (i h a) : 0 < x₀ i h a := by
    apply lt_of_lt_of_le (Real.exp_pos ((-2 * C - δ * Fintype.card A - 1) / δ))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (tx i h a)
      ((hfar h).mono fun n hn => hxlow (φ n) i h a hn)
  refine ⟨x₀, R₀, V₀, hpos, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    apply tendsto_nhds_unique (tendsto_finsetSum _ fun a _ => tx i h a)
    simp_rw [hxsum]
    exact tendsto_const_nhds
  · intro i
    apply tendsto_nhds_unique (tR i [])
    simp_rw [hRnil]
    exact tendsto_const_nhds
  · intro i h j
    apply tendsto_nhds_unique (tR i (h ++ [j]))
    simp_rw [hRstep]
    exact (tR i h).mul (tx i h (j i))
  · intro i h
    exact le_of_tendsto_of_tendsto (tV i h).abs tendsto_const_nhds
      (Eventually.of_forall fun n => hV (φ n) i h)
  · intro i h a
    have mass (g : List (Bool → A)) :
        Tendsto (fun n => w i * R (φ n) (!i) g + D i g) atTop (𝓝 (w i * R₀ (!i) g + D i g)) :=
      (tendsto_const_nhds.mul (tR (!i) g)).add tendsto_const_nhds
    have lhs := (mass h).mul ((tV i h).add
      (tendsto_const_nhds (x := δ) |>.mul ((tx i h a).log (hpos i h a).ne')))
    have payoff : Tendsto (fun n => ∑ j : Bool → A, if j i = a then
        (w i * R (φ n) (!i) (h ++ [j]) + D i (h ++ [j])) *
          (1 / 2 * u i h j + 1 / 2 * V (φ n) i (h ++ [j])) else 0) atTop
        (𝓝 (∑ j : Bool → A, if j i = a then
        (w i * R₀ (!i) (h ++ [j]) + D i (h ++ [j])) *
          (1 / 2 * u i h j + 1 / 2 * V₀ i (h ++ [j])) else 0)) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      by_cases hj : j i = a
      · simp only [ite_eq_left hj]
        exact (mass _).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul (tV i _)))
      · simp only [ite_eq_right hj]
        exact tendsto_const_nhds
    have entropy := tendsto_finsetSum Finset.univ fun b _ =>
      (tx (!i) h b).mul ((tx (!i) h b).log (hpos (!i) h b).ne')
    have rhs := payoff.add ((tendsto_const_nhds (x := δ) |>.mul
      (tendsto_const_nhds (x := w i) |>.mul (tR (!i) h))).mul entropy)
    have err := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).comp hφ.tendsto_atTop).mul (mass h)
    have bound := le_of_tendsto_of_tendsto (lhs.sub rhs).abs err
      ((hfar h).mono fun n hn => he (φ n) i h a hn)
    rw [zero_mul] at bound
    exact sub_eq_zero.mp (abs_nonpos_iff.mp bound)

namespace Aux_logit_stable

variable {A : Type} [Fintype A] [DecidableEq A]

lemma marginal (i : Bool) (a : A) (p : A → ℝ) (hp : ∑ b, p b = 1) :
    (∑ j : Bool → A, if j i = a then p (j (!i)) else 0) = 1 := by
  let e : A × A ≃ (Bool → A) :=
    { toFun := fun z b => if b = i then z.1 else z.2
      invFun := fun j => (j i, j (!i))
      left_inv := by intro z; cases i <;> simp
      right_inv := by intro j; funext b; cases i <;> cases b <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  cases i <;> simp [e, hp]

lemma weighted (i : Bool) (p : A → ℝ) (f : (Bool → A) → ℝ) :
    (∑ a, p a * ∑ j, if j i = a then f j else 0) = ∑ j, p (j i) * f j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

lemma entropy (p q : A → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (sp : ∑ a, p a = 1) (sq : ∑ a, q a = 1) (a : A) :
    (p a - q a)^2 / 4 ≤ (∑ b, p b * Real.log (p b)) - ∑ b, p b * Real.log (q b) := by
  have bound (b : A) : (p b - q b)^2 / 4 ≤
      p b * Real.log (p b) - p b * Real.log (q b) - (p b - q b) := by
    have pb := hp b
    have qb := hq b
    have p1 : p b ≤ 1 := sp ▸ Finset.single_le_sum (f := p) (fun c _ => (hp c).le) (Finset.mem_univ b)
    have q1 : q b ≤ 1 := sq ▸ Finset.single_le_sum (f := q) (fun c _ => (hq c).le) (Finset.mem_univ b)
    have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.2 qb) (Real.sqrt_pos.2 pb))
    rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt qb.le, Real.log_sqrt pb.le] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * p b by positivity)
    rw [mul_sub (2 * p b) (Real.sqrt (q b) / _), ← mul_div_assoc,
      show 2 * p b = 2 * Real.sqrt (p b) * Real.sqrt (p b) by
        nlinarith [Real.sq_sqrt pb.le], mul_assoc (2 * Real.sqrt (p b)) (Real.sqrt (p b)) (Real.sqrt (q b)),
      mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 pb).ne'] at h'
    have r := Real.sq_sqrt pb.le
    have s := Real.sq_sqrt qb.le
    have t : Real.sqrt (p b) + Real.sqrt (q b) ≤ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (p b) - 1), sq_nonneg (Real.sqrt (q b) - 1)]
    have z : (p b - q b)^2 ≤ 4 * (Real.sqrt (p b) - Real.sqrt (q b))^2 := by
      rw [show p b - q b = (Real.sqrt (p b) + Real.sqrt (q b)) * (Real.sqrt (p b) - Real.sqrt (q b)) by nlinarith, mul_pow]
      exact (mul_le_mul_of_nonneg_right (show (Real.sqrt (p b) + Real.sqrt (q b))^2 ≤ 4 by
        nlinarith [Real.sqrt_nonneg (p b), Real.sqrt_nonneg (q b)]) (sq_nonneg _))
    nlinarith [congrArg (fun x : ℝ => x * Real.log (p b)) r,
      congrArg (fun x : ℝ => x * Real.log (q b)) r]
  have h := Finset.single_le_sum (f := fun b => p b * Real.log (p b) -
    p b * Real.log (q b) - (p b - q b)) (fun b _ => (by positivity : 0 ≤ (p b - q b)^2 / 4).trans (bound b)) (Finset.mem_univ a)
  simp only [Finset.sum_sub_distrib, sp, sq, sub_self, sub_zero] at h
  exact (bound a).trans h

noncomputable def E (p q : A → ℝ) := ∑ a, p a * Real.log (q a)

lemma test (i : Bool) (p q : A → ℝ) (sp : ∑ a, p a = 1) (hp : ∀ a, 0 ≤ p a)
    (m v d c ε : ℝ) (f : (Bool → A) → ℝ)
    (H : ∀ a, |m * (v + d * Real.log (q a)) -
      ((∑ j, if j i = a then f j else 0) + c)| ≤ ε * m) :
    |m * (v + d * E p q) - ((∑ j, p (j i) * f j) + c)| ≤ ε * m := by
  have b := Finset.abs_sum_le_sum_abs (s := Finset.univ)
    (fun a => p a * (m * (v + d * Real.log (q a)) -
      ((∑ j, if j i = a then f j else 0) + c)))
  have z : (∑ a, |p a * (m * (v + d * Real.log (q a)) -
      ((∑ j, if j i = a then f j else 0) + c))|) ≤ ε * m := by
    calc
      _ ≤ ∑ a, p a * (ε * m) := Finset.sum_le_sum fun a _ => by
        rw [abs_mul, abs_of_nonneg (hp a)]
        exact mul_le_mul_of_nonneg_left (H a) (hp a)
      _ = _ := by rw [← Finset.sum_mul, sp, one_mul]
  apply le_trans _ (b.trans z)
  · rw [← weighted i p f]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, weighted, sp, one_mul, E, Finset.mul_sum]
    apply le_of_eq
    congr 1
    ring_nf



abbrev Hist (A : Type) := List (Bool → A)

lemma flow (i : Bool) (p : A → ℝ) (sp : ∑ a, p a = 1)
    (r : ℝ) (f : (Bool → A) → ℝ) (hf : ∀ a, (∑ j, if j i = a then f j else 0) = r) :
    (∑ j, p (j i) * f j) = r := by
  rw [← weighted]
  simp [hf, ← Finset.sum_mul, sp]

lemma reach (x : Bool → Hist A → A → ℝ) (R : Bool → Hist A → ℝ)
    (xp : ∀ i h a, 0 < x i h a) (xs : ∀ i h, ∑ a, x i h a = 1)
    (r0 : ∀ i, R i [] = 1) (rs : ∀ i h j, R i (h ++ [j]) = R i h * x i h (j i))
    (i : Bool) (h : Hist A) : 0 < R i h ∧ R i h ≤ 1 := by
  induction h using List.reverseRecOn with
  | nil => simp [r0]
  | append_singleton h j ih =>
    rw [rs]
    refine ⟨mul_pos ih.1 (xp ..), (mul_le_of_le_one_right ih.1.le ?_).trans ih.2⟩
    rw [← xs i h]
    exact Finset.single_le_sum (f := x i h) (fun a _ => (xp ..).le) (Finset.mem_univ _)

lemma lower (p : A → ℝ) (hp : ∀ a, 0 < p a) :
    -(Fintype.card A : ℝ) ≤ E p p := by
  have b (a : A) : -1 ≤ p a * Real.log (p a) := by
    have t := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp a))
    rw [Real.log_inv] at t
    have z := mul_le_mul_of_nonneg_left t (hp a).le
    rw [mul_sub, mul_inv_cancel₀ (hp a).ne'] at z
    linarith [hp a]
  simpa [E] using Finset.sum_le_sum (s := Finset.univ) (fun a _ => b a)

lemma compare (i : Bool) (x y : A → ℝ) (xp : ∀ a, 0 < x a) (yp : ∀ a, 0 < y a)
    (xs : ∑ a, x a = 1) (ys : ∑ a, y a = 1)
    (r s m v δ c ε : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (f : (Bool → A) → ℝ)
    (H : ∀ a, |m * (v + δ * Real.log (x a)) -
      ((∑ j, if j i = a then f j else 0) + c)| ≤ ε * m) :
    (∑ j, (s * y (j i) - r * x (j i)) * f j) + (s-r)*c +
      δ * s * m * (E y y - E y x) - ε * ((s+r)*m) ≤
    (s-r)*m*v + δ * m * (s * E y y - r * E x x) := by
  have b := (abs_le.mp (test i y x ys (fun a => (yp a).le) m v δ c ε f H)).1
  have d := (abs_le.mp (test i x x xs (fun a => (xp a).le) m v δ c ε f H)).2
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left b hs, mul_le_mul_of_nonneg_left d hr]

lemma prob (i : Bool) (x z : A → ℝ) (zp : ∀ a, 0 < z a)
    (m v δ l B : ℝ) (hm : 0 < m) (hv : |v| ≤ B) (hd : 0 < δ)
    (hl : 0 ≤ l) (hlm : l ≤ m)
    (f : (Bool → A) → ℝ) (hf : ∀ a, -(m*B) ≤ ∑ j, if j i = a then f j else 0)
    (H : ∀ a, |m * (v + δ * Real.log (x a)) -
      ((∑ j, if j i = a then f j else 0) + δ*l*E z z)| ≤ 1 * m)
    (a : A) (ha : 0 < x a) :
    Real.exp (-(2*B + δ * Fintype.card A + 1)/δ) ≤ x a := by
  rw [← Real.le_log_iff_exp_le ha, div_le_iff₀ hd]
  have z1 := mul_le_mul_of_nonneg_left (lower z zp) (mul_nonneg hd.le hl)
  have z2 := mul_le_mul_of_nonneg_left hlm (show 0 ≤ δ * (Fintype.card A : ℝ) by positivity)
  apply le_of_mul_le_mul_left _ hm
  linarith [hf a, (abs_le.mp (H a)).1, mul_le_mul_of_nonneg_left (abs_le.mp hv).2 hm.le]

noncomputable def mass (w : Bool → ℝ) (D R : Bool → Hist A → ℝ) (i : Bool) (h : Hist A) :=
  w i * R (!i) h + D i h

noncomputable def P (w : Bool → ℝ) (D R S V : Bool → Hist A → ℝ) (h : Hist A) :=
  ∑ i, w (!i) * (S i h - R i h) * mass w D R i h * V i h

noncomputable def M (w : Bool → ℝ) (D R S : Bool → Hist A → ℝ) (h : Hist A) :=
  ∑ i, w (!i) * (S i h + R i h) * mass w D R i h

noncomputable def K (w : Bool → ℝ) (D R S : Bool → Hist A → ℝ)
    (x y : Bool → Hist A → A → ℝ) (h : Hist A) :=
  ∑ i, w (!i) * S i h * mass w D R i h * (E (y i h) (y i h) - E (y i h) (x i h))

noncomputable def T (w : Bool → ℝ) (D R S : Bool → Hist A → ℝ)
    (x y : Bool → Hist A → A → ℝ) (h : Hist A) :=
  ∑ i, w (!i) * ((S i h - R i h) * (w i * R (!i) h) * E (x (!i) h) (x (!i) h) -
    mass w D R i h * (S i h * E (y i h) (y i h) - R i h * E (x i h) (x i h)))

noncomputable def U (w : Bool → ℝ) (D R S : Bool → Hist A → ℝ)
    (u : Bool → Hist A → (Bool → A) → ℝ) (h : Hist A) (j : Bool → A) :=
  ∑ i, w (!i) * (S i (h ++ [j]) - R i (h ++ [j])) * mass w D R i (h ++ [j]) * u i h j

lemma step (w : Bool → ℝ) (D R S V : Bool → Hist A → ℝ)
    (x y : Bool → Hist A → A → ℝ) (u : Bool → Hist A → (Bool → A) → ℝ)
    (h : Hist A) (δ ε : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ R i h) (hs : ∀ i, 0 ≤ S i h)
    (xp : ∀ i a, 0 < x i h a) (yp : ∀ i a, 0 < y i h a)
    (xs : ∀ i, ∑ a, x i h a = 1) (ys : ∀ i, ∑ a, y i h a = 1)
    (rs : ∀ i j, R i (h ++ [j]) = R i h * x i h (j i))
    (ss : ∀ i j, S i (h ++ [j]) = S i h * y i h (j i))
    (H : ∀ i a, |mass w D R i h * (V i h + δ * Real.log (x i h a)) -
      ((∑ j, if j i = a then mass w D R i (h ++ [j]) *
        (1/2 * u i h j + 1/2 * V i (h ++ [j])) else 0) +
        δ * (w i * R (!i) h) * E (x (!i) h) (x (!i) h))| ≤ ε * mass w D R i h) :
    (1/2) * (∑ j, (P w D R S V (h ++ [j]) + U w D R S u h j)) +
      δ * K w D R S x y h + δ * T w D R S x y h -
      ε * M w D R S h ≤ P w D R S V h := by
  unfold P U K T M
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have b := mul_le_mul_of_nonneg_left
    (compare i (x i h) (y i h) (xp i) (yp i) (xs i) (ys i)
      (R i h) (S i h) (mass w D R i h) (V i h) δ _ ε (hr i) (hs i) _ (H i)) (hw (!i))
  have g : (1/2 : ℝ) * (∑ j, ((w (!i) * (S i (h ++ [j]) - R i (h ++ [j])) *
      mass w D R i (h ++ [j]) * V i (h ++ [j]) + w (!i) * (S i (h ++ [j]) - R i (h ++ [j])) *
      mass w D R i (h ++ [j]) * u i h j))) =
      w (!i) * (∑ j, (S i h * y i h (j i) - R i h * x i h (j i)) *
        (mass w D R i (h ++ [j]) * (1/2 * u i h j + 1/2 * V i (h ++ [j])))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [rs, ss]
    ring
  rw [g]
  unfold mass at *
  linarith

noncomputable def J (w : Bool → ℝ) (R S : Bool → Hist A → ℝ) (h : Hist A) :=
  w false * w true * (S true h - R true h) * (R false h - S false h)

lemma cancel (w : Bool → ℝ) (D R S : Bool → Hist A → ℝ)
    (x y : Bool → Hist A → A → ℝ) (u : Bool → Hist A → (Bool → A) → ℝ)
    (h : Hist A) (hu : ∀ j, u true h j + u false h j = 1) :
    T w D R S x y h + T w D S R y x h = 0 ∧
    ∀ j, U w D R S u h j + U w D S R u h j = J w R S (h ++ [j]) := by
  constructor
  · simp only [T, Fintype.sum_bool, mass, Bool.not_true, Bool.not_false]
    ring
  · intro j
    simp only [J, U, Fintype.sum_bool, mass, Bool.not_true, Bool.not_false]
    rw [show u false h j = 1 - u true h j by linarith [hu j]]
    ring

lemma telescope (F L G : Hist A → ℝ) (N : ℕ) (B : ℝ) (hb : 0 ≤ B)
    (hl : ∀ h, 0 ≤ L h) (hg : ∀ h, 0 ≤ G h)
    (hf : ∀ h, -B * L h ≤ F h) (h0 : F [] = 0)
    (hs : ∀ h, (∑ j, L (h ++ [j])) = L h)
    (he : ∀ h, h.length < N → 1/2 * (∑ j, F (h ++ [j])) + G h -
      (1/2)^N * L h ≤ F h) (h : Hist A) (hh : h.length < N) :
    G h ≤ 2^h.length * ((B+4) * (1/2)^N * L []) := by
  let c (n : ℕ) := ((B+2)*2^n + 2) * (1/2)^N
  let Q (g : Hist A) := F g + c g.length * L g
  have stepQ (g : Hist A) (hg' : g.length < N) :
      1/2 * (∑ j, Q (g ++ [j])) + G g ≤ Q g := by
    simp only [Q, List.length_append, List.length_singleton, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hs]
    simp only [c, pow_succ]
    have z := he g hg'
    rw [mul_add]
    linarith
  have pos (g : Hist A) (hg' : g.length ≤ N) : 0 ≤ Q g := by
    induction n : N - g.length using Nat.strong_induction_on generalizing g with
    | ind n ih =>
      by_cases eq : g.length = N
      · have z : B ≤ c g.length := by
          rw [eq]
          unfold c
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := N)]
        unfold Q
        linarith [hf g, mul_le_mul_of_nonneg_right z (hl g)]
      · have z : 0 ≤ ∑ j, Q (g ++ [j]) := Finset.sum_nonneg fun j _ =>
          ih (N - (g ++ [j]).length) (by simp; omega) _ (by simp; omega) rfl
        linarith [stepQ g (by omega), hg g]
  have upper (g : Hist A) (hg' : g.length ≤ N) :
      Q g ≤ 2^g.length * ((B+4) * (1/2)^N * L []) := by
    induction g using List.reverseRecOn with
    | nil => simp [Q, c, h0]; ring_nf; exact le_rfl
    | append_singleton g j ih =>
      simp only [List.length_append, List.length_singleton] at hg' ⊢
      have z := Finset.single_le_sum (f := fun b => Q (g ++ [b]))
        (fun b _ => pos _ (by simp; omega)) (Finset.mem_univ j)
      rw [pow_succ]
      linarith [stepQ g (by omega), hg g, ih (by omega)]
  have z := Finset.sum_nonneg (s := Finset.univ) (fun j _ => pos (h ++ [j]) (by simp; omega))
  linarith [stepQ h hh, upper h hh.le]

lemma massFlow (w : Bool → ℝ) (D R : Bool → Hist A → ℝ)
    (x : Bool → Hist A → A → ℝ) (xs : ∀ i h, ∑ a, x i h a = 1)
    (rs : ∀ i h j, R i (h ++ [j]) = R i h * x i h (j i))
    (ds : ∀ i h a, (∑ j, if j i = a then D i (h ++ [j]) else 0) = D i h)
    (i : Bool) (h : Hist A) (a : A) :
    (∑ j, if j i = a then mass w D R i (h ++ [j]) else 0) = mass w D R i h := by
  unfold mass
  rw [← ds i h a]
  have z := congrArg (fun t => w i * R (!i) h * t) (marginal i a _ (xs (!i) h))
  rw [mul_one, Finset.mul_sum] at z
  rw [← z, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [rs]
  split <;> simp [mul_assoc]

lemma conserve (w : Bool → ℝ) (D R S : Bool → Hist A → ℝ)
    (x y : Bool → Hist A → A → ℝ) (xs : ∀ i h, ∑ a, x i h a = 1)
    (ys : ∀ i h, ∑ a, y i h a = 1)
    (rs : ∀ i h j, R i (h ++ [j]) = R i h * x i h (j i))
    (ss : ∀ i h j, S i (h ++ [j]) = S i h * y i h (j i))
    (mf : ∀ i h a, (∑ j, if j i = a then mass w D R i (h ++ [j]) else 0) = mass w D R i h)
    (h : Hist A) : (∑ j, M w D R S (h ++ [j])) = M w D R S h := by
  unfold M
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rs, ss, mul_add, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    flow i _ (ys i h) _ _ (mf i h), flow i _ (xs i h) _ _ (mf i h)]

lemma floorProb (w : Bool → ℝ) (D R V : Bool → Hist A → ℝ)
    (x : Bool → Hist A → A → ℝ) (u : Bool → Hist A → (Bool → A) → ℝ)
    (δ B : ℝ) (hd : 0 < δ) (hb : 0 ≤ B)
    (hw : ∀ i, 0 ≤ w i) (dn : ∀ i h, 0 ≤ D i h) (hr : ∀ i h, 0 < R i h)
    (xp : ∀ i h a, 0 < x i h a) (hv : ∀ i h, |V i h| ≤ B)
    (hu : ∀ i h j, 0 ≤ u i h j)
    (mf : ∀ i h a, (∑ j, if j i = a then mass w D R i (h ++ [j]) else 0) = mass w D R i h)
    (i : Bool) (h : Hist A) (a : A) (hm : 0 < mass w D R i h)
    (H : ∀ a, |mass w D R i h * (V i h + δ * Real.log (x i h a)) -
      ((∑ j, if j i = a then mass w D R i (h ++ [j]) *
        (1/2 * u i h j + 1/2 * V i (h ++ [j])) else 0) +
        δ * (w i * R (!i) h) * E (x (!i) h) (x (!i) h))| ≤ 1 * mass w D R i h) :
    Real.exp (-(2*B + δ * Fintype.card A + 1)/δ) ≤ x i h a := by
  apply prob i _ _ (xp (!i) h) _ _ _ _ _ hm (hv i h) hd
    (mul_nonneg (hw i) (hr _ _).le) (le_add_of_nonneg_right (dn i h)) _ _ H a (xp i h a)
  intro b
  rw [← mf i h b, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j _
  split
  · rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (add_nonneg (mul_nonneg (hw _) (hr _ _).le) (dn _ _))
    linarith [hu i h j, (abs_le.mp (hv i (h ++ [j]))).1]
  · simp

lemma boundP (w : Bool → ℝ) (D R S V : Bool → Hist A → ℝ)
    (h : Hist A) (B : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ R i h) (hs : ∀ i, 0 ≤ S i h)
    (hm : ∀ i, 0 ≤ mass w D R i h) (hv : ∀ i, |V i h| ≤ B) :
    -B * M w D R S h ≤ P w D R S V h := by
  unfold M P
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have g : |S i h - R i h| ≤ S i h + R i h := by
    rw [abs_le]
    constructor <;> linarith [hr i, hs i]
  have z := mul_le_mul g (hv i) (abs_nonneg _) (add_nonneg (hs i) (hr i))
  rw [← abs_mul] at z
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp z).1 (mul_nonneg (hw (!i)) (hm i))]

lemma productSum (p q : A → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    (∑ j : Bool → A, p (j true) * q (j false)) = 1 :=
  flow true p hp 1 (fun j => q (j false)) (fun a => marginal true a q hq)

lemma prodR (p q : A → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) (r : ℝ) :
    (∑ j : Bool → A, p (j true) * (r * q (j false))) = r := by
  simp only [mul_left_comm (p _) r, ← Finset.mul_sum, productSum p q hp hq, mul_one]

end Aux_logit_stable

open Aux_logit_stable

theorem logit_stable (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℕ, ∀ (k : ℕ) (w : Bool → ℝ) (D : Bool → List (Bool → A) → ℝ)
      (u : Bool → List (Bool → A) → (Bool → A) → ℝ),
      (∀ i, 1 / ((k : ℝ) + 1) ≤ w i) → (∀ i h, 0 ≤ D i h) → (∀ i, w i + D i [] = 1) →
      (∀ i h a, (∑ j : Bool → A, (if j i = a then D i (h ++ [j]) else 0)) = D i h) →
      (∀ i h j, 0 ≤ u i h j) → (∀ h j, u true h j + u false h j = 1) →
      ∀ (x : Bool → List (Bool → A) → A → ℝ) (R V : Bool → List (Bool → A) → ℝ),
      (∀ i h a, 0 < x i h a) → (∀ i h, (∑ a : A, x i h a) = 1) →
      (∀ i, R i [] = 1) → (∀ i h j, R i (h ++ [j]) = R i h * x i h (j i)) →
      (∀ i h, |V i h| ≤ 2 + 2 * δ * Real.log (Fintype.card A)) →
      (∀ i h a,
        (w i * R (!i) h + D i h) * (V i h + δ * Real.log (x i h a)) =
          (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
              (1 / 2 * u i h j + 1 / 2 * V i (h ++ [j])) else 0)) +
            δ * (w i * R (!i) h) * (∑ b : A, x (!i) h b * Real.log (x (!i) h b))) →
      ∀ (y : Bool → List (Bool → A) → A → ℝ) (S W : Bool → List (Bool → A) → ℝ),
      (∀ i h a, 0 < y i h a) → (∀ i h, (∑ a : A, y i h a) = 1) →
      (∀ i, S i [] = 1) → (∀ i h j, S i (h ++ [j]) = S i h * y i h (j i)) →
      (∀ i h, |W i h| ≤ 2 + 2 * δ * Real.log (Fintype.card A)) →
      (∀ i h a, h.length < C * (k + 1) →
        |(w i * S (!i) h + D i h) * (W i h + δ * Real.log (y i h a)) -
          ((∑ j : Bool → A, (if j i = a then (w i * S (!i) (h ++ [j]) + D i (h ++ [j])) *
              (1 / 2 * u i h j + 1 / 2 * W i (h ++ [j])) else 0)) +
            δ * (w i * S (!i) h) * (∑ b : A, y (!i) h b * Real.log (y (!i) h b)))|
          ≤ (1 / 2 : ℝ) ^ (C * (k + 1)) * (w i * S (!i) h + D i h)) →
      ∀ i h a, h.length ≤ k → |y i h a - x i h a| ≤ 1 / ((k : ℝ) + 1) := by
  classical
  let B := 2 + 2 * δ * Real.log (Fintype.card A)
  have hb : 0 ≤ B := by
    have hc : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
    exact add_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.log_nonneg hc))
  let p := Real.exp (-(2*B + δ * Fintype.card A + 1)/δ)
  have pp : 0 < p := Real.exp_pos _
  have pl : p ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) hδ.le)
  obtain ⟨C, hc⟩ := pow_unbounded_of_one_lt (16 * (2/p^2) * (1 + 32*(B+5)/δ)) (by norm_num : (1:ℝ) < 2)
  refine ⟨C, ?_⟩
  intro k w D u hw dn dw ds un us x R V xp xs r0 rs hv hx y S W yp ys s0 ss hwv hy
  let N := C * (k+1)
  let ε := (1/2:ℝ)^N
  have ep : 0 ≤ ε := by unfold ε; positivity
  have el : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have wp (i) : 0 < w i := lt_of_lt_of_le (by positivity) (hw i)
  have wl (i) : w i ≤ 1 := by linarith [dw i, dn i []]
  have rr := reach x R xp xs r0 rs
  have sr := reach y S yp ys s0 ss
  have mr (i h) : 0 < mass w D R i h :=
    add_pos_of_pos_of_nonneg (mul_pos (wp i) (rr ..).1) (dn ..)
  have ms (i h) : 0 < mass w D S i h :=
    add_pos_of_pos_of_nonneg (mul_pos (wp i) (sr ..).1) (dn ..)
  have mf := massFlow w D R x xs rs ds
  have mg := massFlow w D S y ys ss ds
  have ex (i h a) : |mass w D R i h * (V i h + δ * Real.log (x i h a)) -
      ((∑ j, if j i = a then mass w D R i (h ++ [j]) *
        (1/2 * u i h j + 1/2 * V i (h ++ [j])) else 0) +
        δ * (w i * R (!i) h) * E (x (!i) h) (x (!i) h))| ≤ 0 * mass w D R i h := by
    unfold E mass
    rw [hx, sub_self, abs_zero, zero_mul]
  have yr (i h a) (hh : h.length < N) : |mass w D S i h * (W i h + δ * Real.log (y i h a)) -
      ((∑ j, if j i = a then mass w D S i (h ++ [j]) *
        (1/2 * u i h j + 1/2 * W i (h ++ [j])) else 0) +
        δ * (w i * S (!i) h) * E (y (!i) h) (y (!i) h))| ≤ ε * mass w D S i h :=
    hy i h a hh
  have rx (i h) : p^h.length ≤ R i h := by
    induction h using List.reverseRecOn with
    | nil => simp [r0]
    | append_singleton h j ih =>
      rw [rs, List.length_append, List.length_singleton, pow_succ]
      exact mul_le_mul ih (floorProb w D R V x u δ B hδ hb (fun i => (wp i).le) dn
        (fun i h => (rr i h).1) xp hv un mf i h _ (mr i h)
        (fun a => (ex i h a).trans (mul_le_mul_of_nonneg_right (by norm_num) (mr i h).le)))
        pp.le (rr ..).1.le
  have sy (i h) (hh : h.length ≤ N) : p^h.length ≤ S i h := by
    induction h using List.reverseRecOn with
    | nil => simp [s0]
    | append_singleton h j ih =>
      simp only [List.length_append, List.length_singleton] at hh
      rw [ss, List.length_append, List.length_singleton, pow_succ]
      exact mul_le_mul (ih (by omega)) (floorProb w D S W y u δ B hδ hb (fun i => (wp i).le) dn
        (fun i h => (sr i h).1) yp hwv un mg i h _ (ms i h)
        (fun a => (yr i h a (by omega)).trans (mul_le_mul_of_nonneg_right el (ms i h).le)))
        pp.le (sr ..).1.le
  let F (h : Hist A) := P w D R S V h + P w D S R W h - J w R S h
  let L (h : Hist A) := M w D R S h + M w D S R h
  let G (h : Hist A) := δ * (K w D R S x y h + K w D S R y x h)
  have mn (h) : 0 ≤ M w D R S h := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (wp _).le (add_nonneg (sr ..).1.le (rr ..).1.le)) (mr ..).le
  have nn (h) : 0 ≤ M w D S R h := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (wp _).le (add_nonneg (rr ..).1.le (sr ..).1.le)) (ms ..).le
  have ln (h) : 0 ≤ L h := add_nonneg (mn h) (nn h)
  have kn (h) : 0 ≤ K w D S R y x h := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (mul_nonneg (wp _).le (rr ..).1.le) (ms ..).le)
      ((by positivity : 0 ≤ (x i h (Classical.arbitrary A) - y i h (Classical.arbitrary A))^2 / 4).trans
        (entropy _ _ (xp i h) (yp i h) (xs i h) (ys i h) _))
  have kg (i h a) : w (!i) * S i h * mass w D R i h * ((y i h a - x i h a)^2 / 4) ≤
      K w D R S x y h := by
    have z (b : Bool) := entropy _ _ (yp b h) (xp b h) (ys b h) (xs b h) a
    have pos (b : Bool) := mul_nonneg (mul_nonneg (wp (!b)).le (sr b h).1.le) (mr b h).le
    exact (mul_le_mul_of_nonneg_left (z i) (pos i)).trans
      (Finset.single_le_sum (f := fun b => w (!b) * S b h * mass w D R b h *
        (E (y b h) (y b h) - E (y b h) (x b h)))
        (fun b _ => mul_nonneg (pos b) ((by positivity : 0 ≤ (y b h a - x b h a)^2 / 4).trans (z b)))
        (Finset.mem_univ i))
  have gn (h) : 0 ≤ G h := by
    have z := kg true h (Classical.arbitrary A)
    exact mul_nonneg hδ.le (add_nonneg
      ((mul_nonneg (mul_nonneg (mul_nonneg (wp _).le (sr ..).1.le) (mr ..).le)
        (by positivity)).trans z) (kn h))
  have fb (h) : -(B+1) * L h ≤ F h := by
    have j : J w R S h ≤ L h := by
      have z := Finset.single_le_sum (f := fun i => w (!i) * (S i h + R i h) * mass w D R i h)
        (fun i _ => mul_nonneg (mul_nonneg (wp _).le (add_nonneg (sr ..).1.le (rr ..).1.le)) (mr ..).le)
        (Finset.mem_univ true)
      have t := Finset.single_le_sum (f := fun i => w (!i) * (R i h + S i h) * mass w D S i h)
        (fun i _ => mul_nonneg (mul_nonneg (wp _).le (add_nonneg (rr ..).1.le (sr ..).1.le)) (ms ..).le)
        (Finset.mem_univ true)
      have b : (S true h - R true h) * (R false h - S false h) ≤
          (S true h + R true h) * (R false h + S false h) := by
        nlinarith [mul_nonneg (sr true h).1.le (sr false h).1.le, mul_nonneg (rr true h).1.le (rr false h).1.le]
      unfold L J M
      simp only [mass, Bool.not_true] at z t ⊢
      linarith [mul_le_mul_of_nonneg_left b (mul_nonneg (wp false).le (wp true).le),
        mul_nonneg (mul_nonneg (wp false).le (add_nonneg (sr true h).1.le (rr true h).1.le)) (dn true h), mul_nonneg (mul_nonneg (wp false).le (add_nonneg (rr true h).1.le (sr true h).1.le)) (dn true h)]
    unfold F
    unfold L at *
    linarith [boundP w D R S V h B (fun i => (wp i).le) (fun i => (rr ..).1.le)
      (fun i => (sr ..).1.le) (fun i => (mr ..).le) (fun i => hv i h),
      boundP w D S R W h B (fun i => (wp i).le) (fun i => (sr ..).1.le)
      (fun i => (rr ..).1.le) (fun i => (ms ..).le) (fun i => hwv i h)]
  have fe (h) (hh : h.length < N) : 1/2 * (∑ j, F (h ++ [j])) + G h - ε * L h ≤ F h := by
    have a := step w D R S V x y u h δ 0 (fun i => (wp i).le) (fun i => (rr ..).1.le)
      (fun i => (sr ..).1.le) (fun i => xp i h) (fun i => yp i h) (fun i => xs i h)
      (fun i => ys i h) (fun i => rs i h) (fun i => ss i h) (fun i => ex i h)
    have b := step w D S R W y x u h δ ε (fun i => (wp i).le) (fun i => (sr ..).1.le)
      (fun i => (rr ..).1.le) (fun i => yp i h) (fun i => xp i h) (fun i => ys i h)
      (fun i => xs i h) (fun i => ss i h) (fun i => rs i h) (fun i a => yr i h a hh)
    have z := cancel w D R S x y u h (us h)
    have j : (∑ b, J w R S (h ++ [b])) = J w R S h := by
      unfold J
      simp only [rs, ss, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      simp only [prodR _ _ (ys true h) (xs false h) _, prodR _ _ (ys true h) (ys false h) _,
        prodR _ _ (xs true h) (xs false h) _, prodR _ _ (xs true h) (ys false h) _]
    have t := congrArg (fun f : (Bool → A) → ℝ => ∑ j, f j) (funext z.2)
    simp only [Finset.sum_add_distrib, j] at t
    unfold F G L
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, j] at a b ⊢
    linarith [congrArg (fun r => δ * r) z.1, mul_nonneg ep (mn h)]
  have l0 : L [] ≤ 8 := by
    simp only [L, M, mass, Fintype.sum_bool, r0, s0, mul_one, dw, Bool.not_true, Bool.not_false]
    linarith [wl true, wl false]
  have ls (h) : (∑ j, L (h ++ [j])) = L h := by
    unfold L
    rw [Finset.sum_add_distrib, conserve w D R S x y xs ys rs ss mf, conserve w D S R y x ys xs ss rs mg]
  intro i h a hh
  have cn : 1 ≤ C := by
    have z : 1 ≤ 2/p^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    by_contra! e
    interval_cases C
    norm_num at hc
    nlinarith [mul_nonneg (show 0 ≤ 32*(B+5)/δ by positivity) (show 0 ≤ 2/p^2 by positivity)]
  have hn : h.length < N := by unfold N; nlinarith
  have ub := telescope F L G N (B+1) (by positivity) ln gn fb
    (by simp [F, P, J, r0, s0]) ls fe h hn
  have lb := mul_le_mul_of_nonneg_left ((kg i h a).trans (le_add_of_nonneg_right (kn h))) hδ.le
  let n := (k:ℝ)+1
  have np : 0 < n := by unfold n; positivity
  have a1 : 1 ≤ 2/p^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have a2 : 1 ≤ 1 + 32*(B+5)/δ := le_add_of_nonneg_right (by positivity)
  have a3 : n ≤ 2^k := by
    unfold n
    clear * - k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [show 0 ≤ (k:ℝ) by positivity]
  have z : n^4 * (2/p^2)^k * (32*(B+5)/δ) ≤ 2^N := by
    unfold N
    rw [pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hc.le (k+1))
    rw [mul_pow, mul_pow]
    apply mul_le_mul
    · apply mul_le_mul
      · calc
          _ ≤ ((2:ℝ)^k)^4 := pow_le_pow_left₀ np.le a3 _
          _ = (16:ℝ)^k := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
          _ ≤ _ := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by norm_num)
      · rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) a1
      · positivity
      · positivity
    · exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
        (le_self_pow₀ a2 (by omega))
    · positivity
    · positivity
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at z
  have w1 : 1/n ≤ w (!i) := hw _
  have w2 : 1/n ≤ w i := hw _
  have r1 : p^k ≤ S i h := (pow_le_pow_of_le_one pp.le pl hh).trans (sy i h hn.le)
  have r2 : p^k ≤ R (!i) h := (pow_le_pow_of_le_one pp.le pl hh).trans (rx _ _)
  have m1 : 1/n * p^k ≤ mass w D R i h :=
    (mul_le_mul w2 r2 (by positivity) (wp i).le).trans (le_add_of_nonneg_right (dn ..))
  have v := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul w1 r1 (by positivity) (wp _).le) m1 (by positivity)
      (mul_nonneg (wp _).le (sr ..).1.le)) (by positivity : 0 ≤ (y i h a - x i h a)^2 / 4)) hδ.le
  have t := v.trans (lb.trans ub)
  have t' : δ * (1/n * p^k * (1/n * p^k) * ((y i h a - x i h a)^2 / 4)) ≤
      2^k * ((B+5) * (1/2)^N * 8) := by
    apply t.trans
    rw [show B + 1 + 4 = B + 5 by ring]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hh)
      (mul_le_mul_of_nonneg_left l0 (by positivity)) (mul_nonneg (by positivity) (ln [])) (by positivity)
  rw [show (1/2:ℝ)^N = (2^N)⁻¹ by rw [one_div, inv_pow]] at t'
  have zz : 2^k * ((B+5) * (2^N)⁻¹ * 8) ≤ δ * (1/n * p^k * (1/n * p^k) * ((1/n)^2 / 4)) := by
    field_simp
    rw [pow_right_comm p 2 k] at z
    linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (show 0 < δ * (1/n * p^k * (1/n * p^k)) / 4 by positivity)
  have e := t'.trans zz
  unfold n at *
  linarith

namespace Aux_logit_residual

lemma entropy {A : Type} [Fintype A] [Nonempty A] (p : A → ℝ)
    (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) :
    (∀ a, Real.log (p a) ≤ 0) ∧
    -Real.log (Fintype.card A) ≤ ∑ a, p a * Real.log (p a) ∧
    (∑ a, p a * Real.log (p a)) ≤ 0 := by
  have hl (a : A) : Real.log (p a) ≤ 0 := by
    apply Real.log_nonpos (hp a).le
    rw [← hs]
    exact Finset.single_le_sum (fun b _ => (hp b).le) (Finset.mem_univ a)
  refine ⟨hl, ?_, Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hp a).le (hl a)⟩
  let n : ℝ := Fintype.card A
  have hn : 0 < n := by unfold n; positivity
  have ht (a : A) : p a - 1 / n ≤ p a * (Real.log n + Real.log (p a)) := by
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hn (hp a)))) (hp a).le
    rw [Real.log_inv, Real.log_mul hn.ne' (hp a).ne', mul_sub, mul_one,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (hp a).ne', one_mul] at h
    rw [one_div]
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => ht a)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hs] at h
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul] at h
  change 1 - n * (1 / n) ≤ _ at h
  rw [mul_one_div_cancel hn.ne'] at h
  change -Real.log n ≤ _
  linarith

lemma marginal {A : Type} [Fintype A] [DecidableEq A] (i : Bool) (a : A) (p : A → ℝ) :
    (∑ j : Bool → A, if j i = a then p (j (!i)) else 0) = ∑ b, p b := by
  rw [← (Equiv.boolArrowEquivProd A).symm.sum_comp (fun j => if j i = a then p (j (!i)) else 0), Fintype.sum_prod_type]
  cases i <;> simp [Equiv.boolArrowEquivProd]

end Aux_logit_residual

theorem logit_residual (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (δ : ℝ) (hδ : 0 < δ)
    (w : Bool → ℝ) (D : Bool → List (Bool → A) → ℝ)
    (u : Bool → List (Bool → A) → (Bool → A) → ℝ)
    (hw : ∀ i, 0 < w i) (hD0 : ∀ i h, 0 ≤ D i h) (hD1 : ∀ i, w i + D i [] = 1)
    (hD : ∀ i h a, (∑ j : Bool → A, (if j i = a then D i (h ++ [j]) else 0)) = D i h)
    (hu0 : ∀ i h j, 0 ≤ u i h j) (hu1 : ∀ h j, u true h j + u false h j = 1)
    (x : Bool → List (Bool → A) → A → ℝ) (R V : Bool → List (Bool → A) → ℝ)
    (hx0 : ∀ i h a, 0 < x i h a) (hx1 : ∀ i h, (∑ a : A, x i h a) = 1)
    (hR0 : ∀ i, R i [] = 1) (hR : ∀ i h j, R i (h ++ [j]) = R i h * x i h (j i))
    (hV : ∀ i h, |V i h| ≤ 2 + 2 * δ * Real.log (Fintype.card A))
    (heq : ∀ i h a,
      (w i * R (!i) h + D i h) * (V i h + δ * Real.log (x i h a)) =
        (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
            (1 / 2 * u i h j + 1 / 2 * V i (h ++ [j])) else 0)) +
          δ * (w i * R (!i) h) * (∑ b : A, x (!i) h b * Real.log (x (!i) h b)))
    (U : Bool → List (Bool → A) → ℝ) (hU : ∃ C : ℝ, ∀ i h, |U i h| ≤ C)
    (hU1 : ∀ i h a,
      (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
          (1 / 2 * u i h j + 1 / 2 * U i (h ++ [j])) else 0)) ≤
        (w i * R (!i) h + D i h) * U i h)
    (hU2 : ∀ i h, ∃ a : A,
      (w i * R (!i) h + D i h) * U i h =
        (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
          (1 / 2 * u i h j + 1 / 2 * U i (h ++ [j])) else 0))) :
    ∀ i h,
      (w i * R (!i) h + D i h) * U i h -
        (∑ a : A, x i h a *
          (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
            (1 / 2 * u i h j + 1 / 2 * U i (h ++ [j])) else 0))) ≤
        4 * δ * Real.log (Fintype.card A) * (w i * R (!i) h + D i h) := by
  have hpos (i : Bool) (h : List (Bool → A)) : 0 < R i h := by
    induction h using List.reverseRecOn with
    | nil => rw [hR0]; exact one_pos
    | append_singleton h j ih => rw [hR]; exact mul_pos ih (hx0 i h (j i))
  let M (i : Bool) (h : List (Bool → A)) := w i * R (!i) h + D i h
  have hm (i : Bool) (h : List (Bool → A)) : 0 < M i h :=
    add_pos_of_pos_of_nonneg (mul_pos (hw i) (hpos _ h)) (hD0 i h)
  have hmass (i : Bool) (h : List (Bool → A)) (a : A) :
      (∑ j : Bool → A, if j i = a then M i (h ++ [j]) else 0) = M i h := by
    calc
      _ = ∑ j : Bool → A, ((if j i = a then w i * R (!i) h * x (!i) h (j (!i)) else 0) +
          (if j i = a then D i (h ++ [j]) else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [M, hR, mul_assoc]
        split <;> simp
      _ = M i h := by
        rw [Finset.sum_add_distrib, hD, Aux_logit_residual.marginal i a
          (fun b => w i * R (!i) h * x (!i) h b), ← Finset.mul_sum, hx1, mul_one]
  let B := δ * Real.log (Fintype.card A)
  have hb : 0 ≤ B := mul_nonneg hδ.le (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))
  let F (i : Bool) (h : List (Bool → A)) (a : A) :=
    ∑ j : Bool → A, if j i = a then M i (h ++ [j]) *
      (1 / 2 * u i h j + 1 / 2 * U i (h ++ [j])) else 0
  have step (t : ℝ) (ht : ∀ i h, |U i h - V i h| ≤ t) (i : Bool) (h : List (Bool → A)) :
      M i h * U i h ≤ M i h * (V i h + (B + t / 2)) ∧
      M i h * (V i h - (B + t / 2)) ≤ ∑ a, x i h a * F i h a := by
    let P := w i * R (!i) h
    let E := ∑ b, x (!i) h b * Real.log (x (!i) h b)
    have hp : 0 ≤ P := (mul_pos (hw i) (hpos _ h)).le
    have hc : - (M i h * B) ≤ δ * P * E ∧ δ * P * E ≤ 0 := by
      have he := Aux_logit_residual.entropy _ (hx0 (!i) h) (hx1 (!i) h)
      have hd := mul_nonneg hδ.le hp
      refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hd he.2.2⟩
      have hpb : P * B ≤ M i h * B :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hD0 i h)) hb
      have he' : δ * P * (-Real.log (Fintype.card A)) ≤ δ * P * E :=
        mul_le_mul_of_nonneg_left he.2.1 hd
      unfold B at hpb
      linarith
    have diff (a : A) :
        |F i h a - (M i h * (V i h + δ * Real.log (x i h a)) - δ * P * E)| ≤
          M i h * (t / 2) := by
      have eq := heq i h a
      change M i h * _ = _ + δ * P * E at eq
      rw [eq, add_sub_cancel_right]
      unfold F
      rw [← Finset.sum_sub_distrib]
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      rw [← hmass i h a, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      split
      · change |M i (h ++ [j]) * _ - M i (h ++ [j]) * _| ≤ _
        rw [← mul_sub, abs_mul, abs_of_pos (hm _ _)]
        apply mul_le_mul_of_nonneg_left _ (hm _ _).le
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp (ht i (h ++ [j]))).1, (abs_le.mp (ht i (h ++ [j]))).2]
      · simp
    have hx := Aux_logit_residual.entropy _ (hx0 i h) (hx1 i h)
    constructor
    · obtain ⟨a, ha⟩ := hU2 i h
      change M i h * U i h = F i h a at ha
      have hl := mul_nonpos_of_nonneg_of_nonpos (hm i h).le
        (mul_nonpos_of_nonneg_of_nonpos hδ.le (hx.1 a))
      linarith [(abs_le.mp (diff a)).2, hc.1]
    · have hlow (a : A) :
          M i h * (V i h - t / 2) + M i h * δ * Real.log (x i h a) ≤ F i h a := by
        linarith [(abs_le.mp (diff a)).1, hc.2]
      have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
        mul_le_mul_of_nonneg_left (hlow a) (hx0 i h a).le
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx1, one_mul] at hs
      have he := mul_le_mul_of_nonneg_left hx.2.1 (mul_nonneg (hm i h).le hδ.le)
      rw [Finset.mul_sum] at he
      simp only [mul_left_comm (x i h _) (M i h * δ)] at hs
      unfold B
      linarith
  have next (t : ℝ) (ht : ∀ i h, |U i h - V i h| ≤ t) (i : Bool) (h : List (Bool → A)) :
      |U i h - V i h| ≤ B + t / 2 := by
    have hs := step t ht i h
    have ha : (∑ a, x i h a * F i h a) ≤ M i h * U i h := by
      calc
        _ ≤ ∑ a, x i h a * (M i h * U i h) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hU1 i h a) (hx0 i h a).le
        _ = _ := by rw [← Finset.sum_mul, hx1, one_mul]
    have hl := le_of_mul_le_mul_left (hs.2.trans ha) (hm i h)
    have hr := le_of_mul_le_mul_left hs.1 (hm i h)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨C, hC⟩ := hU
  have bound (n : ℕ) (i : Bool) (h : List (Bool → A)) :
      |U i h - V i h| ≤ 2 * B + (C + 2) * (1 / 2 : ℝ) ^ n := by
    induction n generalizing i h with
    | zero =>
      have hv : |V i h| ≤ 2 + 2 * B := by unfold B; linarith [hV i h]
      rw [pow_zero]
      linarith [abs_sub (U i h) (V i h), hC i h]
    | succ n ih =>
      have hn := next _ ih i h
      rw [pow_succ]
      linarith
  have finalBound (i : Bool) (h : List (Bool → A)) : |U i h - V i h| ≤ 2 * B := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    have ht := (hp.const_mul (C + 2)).const_add (2 * B)
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n => bound n i h)
  intro i h
  have hs := step _ finalBound i h
  change M i h * U i h - (∑ a, x i h a * F i h a) ≤ _
  change _ ≤ 4 * δ * Real.log (Fintype.card A) * M i h
  unfold B at hs
  linarith [hs.1, hs.2]

namespace Aux_logit_computable

open P4.TreeReduction P4.TreeReduction.Proof
open P4.RegularizedSolutionsAreAnEffectiveZeroSet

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

theorem solve : (SolProblem P4.ExactCells.D00 eTol).Computable := by
  classical
  obtain ⟨c, f, hf, hz⟩ := RegularizedSolutionsAreAnEffectiveZeroSet.target
  have he (p : ℕ → ℕ) (hp : p ∈ ExactCells.D00) :
      ∃ (x : Profile (decodeInstance p).G)
        (W : (decodeInstance p).G.Player → (decodeInstance p).G.History → ℝ),
        Reg (decodeInstance p) x W :=
    (RegularizedSolutionExistsAndIsRobustlyOptimal.target _ hp.1.valid).1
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
      obtain ⟨ey, eV⟩ := RegularizedSolutionIsUniqueSampleFree.target _
        hp.1 hp.2 y (x p hp) V (W p hp) hy (hw p hp)
      rw [hr p hp, ey, eV])
  obtain ⟨j, _, hj⟩ := ExactCells.Proof.primitiveCode (Primrec.nat_iff.mp prim_evenQuery)
  refine ⟨.comp b j, fun p hp => ?_⟩
  obtain ⟨v, hv, hn⟩ := hb p hp
  rw [hr p hp] at hn
  refine ⟨v ∘ evenQuery, fun n => ?_, x p hp,
    (RegularizedSolutionExistsAndIsRobustlyOptimal.target _ hp.1.valid).2
      _ _ (hw p hp), profileName hn⟩
  rw [P4.OracleCodes.Proof.eval_comp, hj, Part.bind_some]
  exact hv _

end Aux_logit_computable

theorem logit_computable
    (hex : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (δ : ℝ), 0 < δ →
      ∀ (w : Bool → ℝ) (D : Bool → List (Bool → A) → ℝ)
      (u : Bool → List (Bool → A) → (Bool → A) → ℝ),
      (∀ i, 0 < w i) → (∀ i h, 0 ≤ D i h) → (∀ i, w i + D i [] = 1) →
      (∀ i h a, (∑ j : Bool → A, (if j i = a then D i (h ++ [j]) else 0)) = D i h) →
      (∀ i h j, 0 ≤ u i h j) → (∀ h j, u true h j + u false h j = 1) →
      ∃ (x : Bool → List (Bool → A) → A → ℝ) (R V : Bool → List (Bool → A) → ℝ),
        (∀ i h a, 0 < x i h a) ∧ (∀ i h, (∑ a : A, x i h a) = 1) ∧
        (∀ i, R i [] = 1) ∧ (∀ i h j, R i (h ++ [j]) = R i h * x i h (j i)) ∧
        (∀ i h, |V i h| ≤ 2 + 2 * δ * Real.log (Fintype.card A)) ∧
        (∀ i h a,
          (w i * R (!i) h + D i h) * (V i h + δ * Real.log (x i h a)) =
            (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
                (1 / 2 * u i h j + 1 / 2 * V i (h ++ [j])) else 0)) +
              δ * (w i * R (!i) h) * (∑ b : A, x (!i) h b * Real.log (x (!i) h b))))
    (hstable : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (δ : ℝ), 0 < δ →
      ∃ C : ℕ, ∀ (k : ℕ) (w : Bool → ℝ) (D : Bool → List (Bool → A) → ℝ)
      (u : Bool → List (Bool → A) → (Bool → A) → ℝ),
      (∀ i, 1 / ((k : ℝ) + 1) ≤ w i) → (∀ i h, 0 ≤ D i h) → (∀ i, w i + D i [] = 1) →
      (∀ i h a, (∑ j : Bool → A, (if j i = a then D i (h ++ [j]) else 0)) = D i h) →
      (∀ i h j, 0 ≤ u i h j) → (∀ h j, u true h j + u false h j = 1) →
      ∀ (x : Bool → List (Bool → A) → A → ℝ) (R V : Bool → List (Bool → A) → ℝ),
      (∀ i h a, 0 < x i h a) → (∀ i h, (∑ a : A, x i h a) = 1) →
      (∀ i, R i [] = 1) → (∀ i h j, R i (h ++ [j]) = R i h * x i h (j i)) →
      (∀ i h, |V i h| ≤ 2 + 2 * δ * Real.log (Fintype.card A)) →
      (∀ i h a,
        (w i * R (!i) h + D i h) * (V i h + δ * Real.log (x i h a)) =
          (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
              (1 / 2 * u i h j + 1 / 2 * V i (h ++ [j])) else 0)) +
            δ * (w i * R (!i) h) * (∑ b : A, x (!i) h b * Real.log (x (!i) h b))) →
      ∀ (y : Bool → List (Bool → A) → A → ℝ) (S W : Bool → List (Bool → A) → ℝ),
      (∀ i h a, 0 < y i h a) → (∀ i h, (∑ a : A, y i h a) = 1) →
      (∀ i, S i [] = 1) → (∀ i h j, S i (h ++ [j]) = S i h * y i h (j i)) →
      (∀ i h, |W i h| ≤ 2 + 2 * δ * Real.log (Fintype.card A)) →
      (∀ i h a, h.length < C * (k + 1) →
        |(w i * S (!i) h + D i h) * (W i h + δ * Real.log (y i h a)) -
          ((∑ j : Bool → A, (if j i = a then (w i * S (!i) (h ++ [j]) + D i (h ++ [j])) *
              (1 / 2 * u i h j + 1 / 2 * W i (h ++ [j])) else 0)) +
            δ * (w i * S (!i) h) * (∑ b : A, y (!i) h b * Real.log (y (!i) h b)))|
          ≤ (1 / 2 : ℝ) ^ (C * (k + 1)) * (w i * S (!i) h + D i h)) →
      ∀ i h a, h.length ≤ k → |y i h a - x i h a| ≤ 1 / ((k : ℝ) + 1))
    (hres : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (δ : ℝ), 0 < δ →
      ∀ (w : Bool → ℝ) (D : Bool → List (Bool → A) → ℝ)
      (u : Bool → List (Bool → A) → (Bool → A) → ℝ),
      (∀ i, 0 < w i) → (∀ i h, 0 ≤ D i h) → (∀ i, w i + D i [] = 1) →
      (∀ i h a, (∑ j : Bool → A, (if j i = a then D i (h ++ [j]) else 0)) = D i h) →
      (∀ i h j, 0 ≤ u i h j) → (∀ h j, u true h j + u false h j = 1) →
      ∀ (x : Bool → List (Bool → A) → A → ℝ) (R V : Bool → List (Bool → A) → ℝ),
      (∀ i h a, 0 < x i h a) → (∀ i h, (∑ a : A, x i h a) = 1) →
      (∀ i, R i [] = 1) → (∀ i h j, R i (h ++ [j]) = R i h * x i h (j i)) →
      (∀ i h, |V i h| ≤ 2 + 2 * δ * Real.log (Fintype.card A)) →
      (∀ i h a,
        (w i * R (!i) h + D i h) * (V i h + δ * Real.log (x i h a)) =
          (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
              (1 / 2 * u i h j + 1 / 2 * V i (h ++ [j])) else 0)) +
            δ * (w i * R (!i) h) * (∑ b : A, x (!i) h b * Real.log (x (!i) h b))) →
      ∀ (U : Bool → List (Bool → A) → ℝ), (∃ C : ℝ, ∀ i h, |U i h| ≤ C) →
      (∀ i h a,
        (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
            (1 / 2 * u i h j + 1 / 2 * U i (h ++ [j])) else 0)) ≤
          (w i * R (!i) h + D i h) * U i h) →
      (∀ i h, ∃ a : A,
        (w i * R (!i) h + D i h) * U i h =
          (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
            (1 / 2 * u i h j + 1 / 2 * U i (h ++ [j])) else 0))) →
      ∀ i h,
        (w i * R (!i) h + D i h) * U i h -
          (∑ a : A, x i h a *
            (∑ j : Bool → A, (if j i = a then (w i * R (!i) (h ++ [j]) + D i (h ++ [j])) *
              (1 / 2 * u i h j + 1 / 2 * U i (h ++ [j])) else 0))) ≤
          4 * δ * Real.log (Fintype.card A) * (w i * R (!i) h + D i h)) :
    (SolProblem P4.ExactCells.D00 eTol).Computable := by
  exact Aux_logit_computable.solve

/-- B (computability). One oracle code computes, from every name in the sample-free slice
`P4.ExactCells.D00`, a name of one complete profile that is `1/128`-optimal at all histories. -/
theorem target : (SolProblem P4.ExactCells.D00 eTol).Computable :=
  by
  refine logit_computable ?_ @logit_stable @logit_residual
  intro A _ _ _ δ hδ w D u hw hD0 hD1 hD hu0 hu1
  exact logit_limit A δ hδ w D u hw hD0 hD1 hD hu0 hu1
    (fun N => logit_approx A δ hδ w D u hw hD0 hD1 hD hu0 hu1 N)
