import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value
import Library.P4.Model.OracleCodes
import Library.P4.Model.WeihrauchPreorder
import Library.P4.Model.Representations
import Library.P4.Model.Bellman
import Library.P4.Upper.Existence
import Library.P4.Constructive.Registration


namespace P4.PositiveSide

/-!
# PositiveSide — the constructive side of gate C on the registered family

The generator language `L` and the constructive parameter `θ = (0, 1, 2)` are the registered
objects of row C.24.  They are **imported** from `Library/P4/Constructive/Registration.lean`, where their full
names are `P4.Registration.Spec.GenLangC.L` and `P4.Registration.Spec.GenLangC.θ`; nothing of the
registration is restated or changed here.

`CPositiveStatement L θ c` is the frozen target of `Library/P4/Targets.lean`, unchanged:
`CCorrectnessStatement (L.Fam θ) c ∧ CNoFiniteStateStatement (L.Fam θ) c ∧
CStageIndependentFailsStatement (L.Fam θ)`.  Two sharper statements, which the paper proof gives,
are added:

* `CExactStatement c` (ST.6): on every member of the family the code `c` outputs one and the same
  name whatever is written in the tolerance slot; that name answers every query with the exact
  coordinate of one profile, and that profile is an exact (`ε = 0`) solution.
* `CStageFailsNonemptyStatement` (objection on C.25): the member on which every stage-wise Nash
  profile fails has discount `1/2` and does have a `1/128`-solution, so it is not an empty
  instance.
-/

open P4 P4.Registration.Spec.GenLangC

/-- ST.6, exact and tolerance-independent constructive side.  For every name `p` of the registered
family there are a profile `x` and a stream `q` such that

* `x` is an exact solution: `d_i(x, h) ≤ 0` for every player and every history;
* `q` names `x` in the query representation, and in fact every answer of `q` **is** the queried
  coordinate (so the coordinates are rational and the answer does not depend on the precision);
* `c` maps `(e, p)` to `q` for **every** head entry `e` (every tolerance code, admissible or not):
  the output does not depend on the tolerance. -/
def CExactStatement (c : OCode) : Prop :=
  ∀ p ∈ L.Fam θ, ∃ (x : Profile (decodeInstance p).G) (q : ℕ → ℕ),
    x ∈ (decodeInstance p).Sol 0 ∧
    NamesProfile (decodeInstance p).G q x ∧
    (∀ (i : (decodeInstance p).G.Player) (h : (decodeInstance p).G.History)
        (a : (decodeInstance p).G.Act i) (n : ℕ),
      ((ratOfNat (q (queryCode i h a n)) : ℚ) : ℝ) = (x i).prob h a) ∧
    ∀ e : ℕ, Realizes c (consStream e p) q

/-- C.25 with the nonemptiness clause the frozen statement lacks: a member of the registered
family with discount `1/2` that **has** a `1/128`-solution and on which no profile playing a stage
Nash equilibrium at every history is a `1/128`-solution. -/
def CStageFailsNonemptyStatement : Prop :=
  ∃ p ∈ L.Fam θ, (decodeInstance p).G.δ = 1 / 2 ∧
    ((decodeInstance p).Sol eTol).Nonempty ∧
    ∀ x : Profile (decodeInstance p).G, x.IsStagewiseNash → x ∉ (decodeInstance p).Sol eTol

/-- The constructive side of gate C: one oracle code `c` with the frozen `CPositiveStatement L θ c`
(C.3 with C.4, C.5, C.11, C.12; C.14; C.25) and the exact form ST.6; and the non-empty form of
C.25. -/
def CPosStatement : Prop :=
  (∃ c : OCode, CPositiveStatement L θ c ∧ CExactStatement c) ∧ CStageFailsNonemptyStatement

namespace AlgorithmProof

open scoped BigOperators

/-! ## §1  Signed rationals as triples of naturals -/

/-- `(a, b, d)` stands for `(a - b) / (d + 1)`. -/
abbrev R := ℕ × ℕ × ℕ

def val (x : R) : ℚ := ((x.1 : ℚ) - (x.2.1 : ℚ)) / ((x.2.2 : ℚ) + 1)

def rz : R := (0, 0, 0)
def ro : R := (1, 0, 0)
def rnat (n : ℕ) : R := (n, 0, 0)
def rhalfNeg : R := (0, 1, 1)

def radd (x y : R) : R :=
  (x.1 * (y.2.2 + 1) + y.1 * (x.2.2 + 1), x.2.1 * (y.2.2 + 1) + y.2.1 * (x.2.2 + 1),
    (x.2.2 + 1) * (y.2.2 + 1) - 1)

def rneg (x : R) : R := (x.2.1, x.1, x.2.2)

def rsub (x y : R) : R := radd x (rneg y)

def rmul (x y : R) : R :=
  (x.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.1 + x.2.1 * y.1, (x.2.2 + 1) * (y.2.2 + 1) - 1)

def rinv (x : R) : R :=
  if x.2.1 < x.1 then (x.2.2 + 1, 0, x.1 - x.2.1 - 1)
  else if x.1 < x.2.1 then (0, x.2.2 + 1, x.2.1 - x.1 - 1) else rz

def rdiv (x y : R) : R := rmul x (rinv y)

/-- The rational `ratOfNat c`. -/
def rdec (c : ℕ) : R :=
  if c.unpair.1 % 2 = 0 then (c.unpair.1 / 2, 0, c.unpair.2)
  else (0, (c.unpair.1 + 1) / 2, c.unpair.2)

def rclamp (x : R) : R :=
  if x.1 ≤ x.2.1 then rz else if x.2.1 + x.2.2 + 1 ≤ x.1 then ro else x

/-- A code `c` with `ratOfNat c = val x`. -/
def renc (x : R) : ℕ :=
  if x.2.1 ≤ x.1 then Nat.pair (2 * (x.1 - x.2.1)) x.2.2
  else Nat.pair (2 * (x.2.1 - x.1) - 1) x.2.2

theorem den_pos (x : R) : (0 : ℚ) < (x.2.2 : ℚ) + 1 := by positivity

theorem cast_den (a b : ℕ) :
    ((((a + 1) * (b + 1) - 1 : ℕ) : ℚ) + 1) = ((a : ℚ) + 1) * ((b : ℚ) + 1) := by
  have h : 1 ≤ (a + 1) * (b + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.cast_sub h]
  push_cast
  ring

@[simp] theorem val_rz : val rz = 0 := by simp [val, rz]
@[simp] theorem val_ro : val ro = 1 := by simp [val, ro]
@[simp] theorem val_rnat (n : ℕ) : val (rnat n) = n := by simp [val, rnat]
@[simp] theorem val_rhalfNeg : val rhalfNeg = -1 / 2 := by norm_num [val, rhalfNeg]

@[simp] theorem val_radd (x y : R) : val (radd x y) = val x + val y := by
  have hx := den_pos x
  have hy := den_pos y
  simp only [val, radd]
  rw [cast_den]
  push_cast
  field_simp
  ring

@[simp] theorem val_rneg (x : R) : val (rneg x) = - val x := by
  simp only [val, rneg]
  ring

@[simp] theorem val_rsub (x y : R) : val (rsub x y) = val x - val y := by
  simp [rsub, sub_eq_add_neg]

@[simp] theorem val_rmul (x y : R) : val (rmul x y) = val x * val y := by
  have hx := den_pos x
  have hy := den_pos y
  simp only [val, rmul]
  rw [cast_den]
  push_cast
  field_simp
  ring

@[simp] theorem val_rinv (x : R) : val (rinv x) = (val x)⁻¹ := by
  have hx := den_pos x
  unfold rinv
  split_ifs with h1 h2
  · simp only [val]
    have : ((x.1 - x.2.1 - 1 : ℕ) : ℚ) + 1 = (x.1 : ℚ) - x.2.1 := by
      have : x.2.1 + 1 ≤ x.1 := h1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      ring
    rw [this]
    have hne : (x.1 : ℚ) - x.2.1 ≠ 0 := by
      have : (x.2.1 : ℚ) < x.1 := by exact_mod_cast h1
      linarith
    push_cast
    field_simp
    all_goals simp
  · simp only [val]
    have : ((x.2.1 - x.1 - 1 : ℕ) : ℚ) + 1 = (x.2.1 : ℚ) - x.1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      ring
    rw [this]
    have hne : (x.2.1 : ℚ) - x.1 ≠ 0 := by
      have : (x.1 : ℚ) < x.2.1 := by exact_mod_cast h2
      linarith
    have hne' : (x.1 : ℚ) - x.2.1 ≠ 0 := by
      intro h; apply hne; linarith
    push_cast
    field_simp
    ring
  · have : x.1 = x.2.1 := by omega
    simp [val, this, rz]

@[simp] theorem val_rdiv (x y : R) : val (rdiv x y) = val x / val y := by
  simp [rdiv, div_eq_mul_inv]

@[simp] theorem val_rdec (c : ℕ) : val (rdec c) = ratOfNat c := by
  unfold rdec ratOfNat
  split_ifs with h
  · simp [val]
  · simp [val]
    all_goals ring

theorem val_rclamp (x : R) : val (rclamp x) = clamp01 (val x) := by
  have hx := den_pos x
  unfold rclamp clamp01
  split_ifs with h1 h2
  · have : val x ≤ 0 := by
      unfold val
      apply div_nonpos_of_nonpos_of_nonneg _ hx.le
      have : (x.1 : ℚ) ≤ x.2.1 := by exact_mod_cast h1
      linarith
    simp only [val_rz]
    rw [min_eq_right (this.trans zero_le_one), max_eq_left this]
  · have : 1 ≤ val x := by
      unfold val
      rw [le_div_iff₀ hx]
      have : ((x.2.1 + x.2.2 + 1 : ℕ) : ℚ) ≤ x.1 := by exact_mod_cast h2
      push_cast at this
      linarith
    simp only [val_ro]
    rw [min_eq_left this, max_eq_right zero_le_one]
  · have h0 : 0 ≤ val x := by
      unfold val
      apply div_nonneg _ hx.le
      have : (x.2.1 : ℚ) ≤ x.1 := by exact_mod_cast (le_of_lt (not_le.mp h1))
      linarith
    have h1' : val x ≤ 1 := by
      unfold val
      rw [div_le_iff₀ hx]
      have : (x.1 : ℚ) < ((x.2.1 + x.2.2 + 1 : ℕ) : ℚ) := by exact_mod_cast (not_le.mp h2)
      push_cast at this
      linarith
    rw [min_eq_right h1', max_eq_right h0]

theorem val_rclamp_mem (x : R) : 0 ≤ val (rclamp x) ∧ val (rclamp x) ≤ 1 := by
  rw [val_rclamp]
  exact clamp01_mem _

theorem clamp01_of_mem {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : clamp01 r = r := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

theorem ratOfNat_renc (x : R) : ratOfNat (renc x) = val x := by
  unfold renc
  by_cases h : x.2.1 ≤ x.1
  · rw [if_pos h]
    unfold ratOfNat val
    simp only [Nat.unpair_pair]
    rw [if_pos (by omega), Nat.mul_div_cancel_left _ (by norm_num), Nat.cast_sub h]
  · rw [if_neg h]
    have hlt : x.1 < x.2.1 := not_le.mp h
    unfold ratOfNat val
    simp only [Nat.unpair_pair]
    rw [if_neg (by omega)]
    have : (2 * (x.2.1 - x.1) - 1 + 1) / 2 = x.2.1 - x.1 := by omega
    rw [this, Nat.cast_sub hlt.le]
    ring

theorem val_eq_zero_iff (x : R) : val x = 0 ↔ x.1 = x.2.1 := by
  have hx := den_pos x
  unfold val
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact_mod_cast sub_eq_zero.mp h
    · linarith
  · intro h
    left
    rw [h, sub_self]

/-! ### Primitive recursiveness of the arithmetic -/

theorem pr3 {α : Type} [Primcodable α] {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec (fun a => ((f a, g a, h a) : R)) :=
  Primrec.pair hf (Primrec.pair hg hh)

theorem pa {α : Type} [Primcodable α] {f : α → R} (hf : Primrec f) : Primrec (fun a => (f a).1) :=
  Primrec.fst.comp hf
theorem pb {α : Type} [Primcodable α] {f : α → R} (hf : Primrec f) :
    Primrec (fun a => (f a).2.1) :=
  Primrec.fst.comp (Primrec.snd.comp hf)
theorem pd {α : Type} [Primcodable α] {f : α → R} (hf : Primrec f) :
    Primrec (fun a => (f a).2.2) :=
  Primrec.snd.comp (Primrec.snd.comp hf)

theorem padd {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a + g a) := Primrec.nat_add.comp hf hg
theorem pmul {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a * g a) := Primrec.nat_mul.comp hf hg
theorem psub {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a - g a) := Primrec.nat_sub.comp hf hg
theorem psucc {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun a => f a + 1) := padd hf (Primrec.const 1)

theorem pr_radd : Primrec₂ radd := by
  have hx : Primrec (fun q : R × R => q.1) := Primrec.fst
  have hy : Primrec (fun q : R × R => q.2) := Primrec.snd
  exact pr3 (padd (pmul (pa hx) (psucc (pd hy))) (pmul (pa hy) (psucc (pd hx))))
    (padd (pmul (pb hx) (psucc (pd hy))) (pmul (pb hy) (psucc (pd hx))))
    (psub (pmul (psucc (pd hx)) (psucc (pd hy))) (Primrec.const 1))

theorem pr_rmul : Primrec₂ rmul := by
  have hx : Primrec (fun q : R × R => q.1) := Primrec.fst
  have hy : Primrec (fun q : R × R => q.2) := Primrec.snd
  exact pr3 (padd (pmul (pa hx) (pa hy)) (pmul (pb hx) (pb hy)))
    (padd (pmul (pa hx) (pb hy)) (pmul (pb hx) (pa hy)))
    (psub (pmul (psucc (pd hx)) (psucc (pd hy))) (Primrec.const 1))

theorem pr_rneg : Primrec rneg := pr3 (pb Primrec.id) (pa Primrec.id) (pd Primrec.id)

theorem pr_rsub : Primrec₂ rsub := pr_radd.comp Primrec.fst (pr_rneg.comp Primrec.snd)

theorem pr_rinv : Primrec rinv := by
  have h1 : PrimrecPred (fun x : R => x.2.1 < x.1) :=
    Primrec.nat_lt.comp (pb Primrec.id) (pa Primrec.id)
  have h2 : PrimrecPred (fun x : R => x.1 < x.2.1) :=
    Primrec.nat_lt.comp (pa Primrec.id) (pb Primrec.id)
  exact Primrec.ite h1
    (pr3 (psucc (pd Primrec.id)) (Primrec.const 0)
      (psub (psub (pa Primrec.id) (pb Primrec.id)) (Primrec.const 1)))
    (Primrec.ite h2
      (pr3 (Primrec.const 0) (psucc (pd Primrec.id))
        (psub (psub (pb Primrec.id) (pa Primrec.id)) (Primrec.const 1)))
      (Primrec.const rz))

theorem pr_rdiv : Primrec₂ rdiv := pr_rmul.comp Primrec.fst (pr_rinv.comp Primrec.snd)

theorem pr_rdec : Primrec rdec := by
  have hu : Primrec (fun c : ℕ => c.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hv : Primrec (fun c : ℕ => c.unpair.2) := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hu (Primrec.const 2)) (Primrec.const 0))
    (pr3 (Primrec.nat_div.comp hu (Primrec.const 2)) (Primrec.const 0) hv)
    (pr3 (Primrec.const 0) (Primrec.nat_div.comp (psucc hu) (Primrec.const 2)) hv)

theorem pr_rclamp : Primrec rclamp := by
  exact Primrec.ite (Primrec.nat_le.comp (pa Primrec.id) (pb Primrec.id)) (Primrec.const rz)
    (Primrec.ite (Primrec.nat_le.comp (psucc (padd (pb Primrec.id) (pd Primrec.id)))
      (pa Primrec.id)) (Primrec.const ro) Primrec.id)

theorem pr_renc : Primrec renc := by
  exact Primrec.ite (Primrec.nat_le.comp (pb Primrec.id) (pa Primrec.id))
    (Primrec₂.natPair.comp (pmul (Primrec.const 2) (psub (pa Primrec.id) (pb Primrec.id)))
      (pd Primrec.id))
    (Primrec₂.natPair.comp
      (psub (pmul (Primrec.const 2) (psub (pb Primrec.id) (pa Primrec.id))) (Primrec.const 1))
      (pd Primrec.id))

theorem pr_isZero : PrimrecPred (fun x : R => x.1 = x.2.1) :=
  Primrec.eq.comp (pa Primrec.id) (pb Primrec.id)

/-! ## §2  The algorithm on codes -/

/-- Coordinate `j` (mod 2) of a pair. -/
def comp (j : ℕ) (v : R × R) : R := if j % 2 = 0 then v.1 else v.2

/-- `x(b)` for a core-supported distribution with `x(0) = v`. -/
def coreR (v : R) (b : ℕ) : R := if b = 0 then v else if b = 1 then rsub ro v else rz

/-- Leaf value: `t = (o, nO, b)`. -/
def leafV (t : ℕ × ℕ × ℕ) (m : ℕ) : R := if nth m t.1 % t.2.1 = t.2.2 then ro else rz

/-- Value of the policy coordinate queried by a sample node. -/
def lookV (Λ : List (R × R)) (j gc : ℕ) : R := comp j (Λ.getD (listOf gc).length (rz, rz))

/-- One fuel level of the tree evaluator; `T = ((o, nO, b), Λ)`. -/
def stepT (T : (ℕ × ℕ × ℕ) × List (R × R)) (Lv : List R) (c : ℕ) : R :=
  if c % 3 = 0 then leafV T.1 (c / 3)
  else if c % 3 = 1 then
    radd (rmul (rsub ro (rclamp (rdec (nth (c / 3) 0)))) (Lv.getD (nth (c / 3) 1) rz))
      (rmul (rclamp (rdec (nth (c / 3) 0))) (Lv.getD (nth (c / 3) 2) rz))
  else
    radd (rmul (lookV T.2 (nth (c / 3) 0) (nth (c / 3) 1)) (Lv.getD (nth (nth (c / 3) 2) 0) rz))
      (rmul (rsub ro (lookV T.2 (nth (c / 3) 0) (nth (c / 3) 1)))
        (Lv.getD (nth (nth (c / 3) 2) 1) rz))

def level0 (T : (ℕ × ℕ × ℕ) × List (R × R)) (C : ℕ) : List R :=
  (List.range (C + 1)).map (leafV T.1)

def levelStep (T : (ℕ × ℕ × ℕ) × List (R × R)) (C : ℕ) (Lv : List R) : List R :=
  (List.range (C + 1)).map (stepT T Lv)

/-- The output probability of opponent action `b` of the tree coded by `C` (fuel `C`). -/
def treeVal (T : (ℕ × ℕ × ℕ) × List (R × R)) (C : ℕ) : R :=
  ((levelStep T C)^[C] (level0 T C)).getD C rz

/-- Kernel of type `t` at prefix length `s`: `K = ((o, nO), Λ)`, `a = (tc, s, t, b)`. -/
def kerR (K : (ℕ × ℕ) × List (R × R)) (a : ℕ × ℕ × ℕ × ℕ) : R :=
  if a.2.2.1 = 0 then coreR (comp K.1.1 (K.2.getD a.2.1 (rz, rz))) a.2.2.2
  else if a.2.2.1 = 1 then rinv (rnat K.1.2)
  else treeVal ((K.1.1, K.1.2, a.2.2.2), K.2) a.1

def itm (its : List (ℕ × ℕ × ℕ)) (s : ℕ) : ℕ × ℕ × ℕ := its.getD s (0, 0, 0)

def tcode (its : List (ℕ × ℕ × ℕ)) (i s : ℕ) : ℕ :=
  if i = 0 then (itm its s).2.1 else (itm its s).2.2

def obs (its : List (ℕ × ℕ × ℕ)) (o nO s : ℕ) : ℕ := nth (itm its (s + 1)).1 o % nO

/-- Likelihood of type `t` for player `i` (opponent `o`, `nO` actions). -/
def likR (K : (ℕ × ℕ) × List (R × R)) (its : List (ℕ × ℕ × ℕ)) (i t : ℕ) : R :=
  (List.range (its.length - 1)).foldl
    (fun acc s => rmul acc (kerR K (tcode its i s, s, t, obs its K.1.1 K.1.2 s))) ro

def ctxK (scal : List ℕ) (Λ : List (R × R)) (i : ℕ) : (ℕ × ℕ) × List (R × R) :=
  (((i + 1) % 2, scal.getD ((i + 1) % 2) 0), Λ)

def termE (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) (Λ : List (R × R)) (i t : ℕ) : R :=
  rmul (rmul (rdec (scal.getD (2 + 3 * i + t) 0)) (likR (ctxK scal Λ i) its i t))
    (rsub (kerR (ctxK scal Λ i) (tcode its i (its.length - 1), its.length - 1, t, 0))
      (kerR (ctxK scal Λ i) (tcode its i (its.length - 1), its.length - 1, t, 1)))

/-- `∑_{t<3} w_t L_t (K_t(0) - K_t(1))` for player `i`. -/
def Ecode (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) (Λ : List (R × R)) (i : ℕ) : R :=
  radd (radd (termE scal its Λ i 0) (termE scal its Λ i 1)) (termE scal its Λ i 2)

/-- Row `(e, a₀, a₁)` of the linear system from the corner values `e = E(0,0)`, `f = E(1,0)`,
`g = E(0,1)`; a zero row is replaced by `z_o = 1/2`. -/
def rowFix (i : ℕ) (e f g : R) : R × R × R :=
  if e.1 = e.2.1 ∧ (rsub f e).1 = (rsub f e).2.1 ∧ (rsub g e).1 = (rsub g e).2.1 then
    (if i = 0 then (rhalfNeg, rz, ro) else (rhalfNeg, ro, rz))
  else (e, rsub f e, rsub g e)

def detR (r0 r1 : R × R × R) : R := rsub (rmul r0.2.1 r1.2.2) (rmul r0.2.2 r1.2.1)

def cramer (r0 r1 : R × R × R) : R × R :=
  (rdiv (rsub (rmul r0.2.2 r1.1) (rmul r1.2.2 r0.1)) (detR r0 r1),
   rdiv (rsub (rmul r1.2.1 r0.1) (rmul r0.2.1 r1.1)) (detR r0 r1))

def rowAt (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) (tbl : List (R × R)) (i : ℕ) : R × R × R :=
  rowFix i (Ecode scal its (tbl ++ [(rz, rz)]) i) (Ecode scal its (tbl ++ [(ro, rz)]) i)
    (Ecode scal its (tbl ++ [(rz, ro)]) i)

def solveRaw (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) (tbl : List (R × R)) : R × R :=
  cramer (rowAt scal its tbl 0) (rowAt scal its tbl 1)

def solveAt (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) (tbl : List (R × R)) : R × R :=
  (rclamp (solveRaw scal its tbl).1, rclamp (solveRaw scal its tbl).2)

def tableN (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) (N : ℕ) : List (R × R) :=
  (List.range N).foldl (fun tbl s => tbl ++ [solveAt scal (its.take (s + 1)) tbl]) []

/-- Stream index of the tree code of player `i`, type `2`, at the history coded by `l`. -/
def tci (i : ℕ) (l : List ℕ) : ℕ := Nat.pair 6 (Nat.pair i (Nat.pair 0 (Encodable.encode l)))

def scalOf (p : ℕ → ℕ) : List ℕ :=
  [p (Nat.pair 1 0) + 2, p (Nat.pair 1 1) + 2,
    p (Nat.pair 4 (Nat.pair 0 0)), p (Nat.pair 4 (Nat.pair 0 1)), p (Nat.pair 4 (Nat.pair 0 2)),
    p (Nat.pair 4 (Nat.pair 1 0)), p (Nat.pair 4 (Nat.pair 1 1)), p (Nat.pair 4 (Nat.pair 1 2))]

def itsOf (p : ℕ → ℕ) (cur : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (cur.length + 1)).map
    (fun s => (if s = 0 then 0 else cur.getD (s - 1) 0, p (tci 0 (cur.take s)),
      p (tci 1 (cur.take s))))

def solOf (p : ℕ → ℕ) (cur : List ℕ) : R × R :=
  (tableN (scalOf p) (itsOf p cur) (cur.length + 1)).getD cur.length (rz, rz)

/-- The answer to query `n = ⟨i, ⟨code h, ⟨a, m⟩⟩⟩` on the instance name `p`. -/
def answer (p : ℕ → ℕ) (n : ℕ) : ℕ :=
  renc (coreR (comp n.unpair.1 (solOf p (listOf n.unpair.2.unpair.1))) n.unpair.2.unpair.2.unpair.1)

/-! ### Primitive recursiveness -/

theorem pr_nth : Primrec₂ nth :=
  (Primrec.list_getD 0).comp ((Primrec.ofNat (List ℕ)).comp Primrec.fst) Primrec.snd

theorem pr_listOf : Primrec listOf := Primrec.ofNat (List ℕ)

theorem pr_comp : Primrec₂ comp :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
    (Primrec.const 0)) (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

theorem pr_coreR : Primrec₂ coreR :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1))
      (pr_rsub.comp (Primrec.const ro) Primrec.fst) (Primrec.const rz))

theorem pr_leafV : Primrec₂ leafV :=
  Primrec.ite (Primrec.eq.comp
      (Primrec.nat_mod.comp (pr_nth.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.const ro) (Primrec.const rz)

theorem pr_lookV : Primrec (fun a : List (R × R) × ℕ × ℕ => lookV a.1 a.2.1 a.2.2) :=
  pr_comp.comp (Primrec.fst.comp Primrec.snd)
    ((Primrec.list_getD (rz, rz)).comp Primrec.fst
      (Primrec.list_length.comp (pr_listOf.comp (Primrec.snd.comp Primrec.snd))))

theorem pr_stepT : Primrec
    (fun a : ((ℕ × ℕ × ℕ) × List (R × R)) × List R × ℕ => stepT a.1 a.2.1 a.2.2) := by
  have hT : Primrec (fun a : ((ℕ × ℕ × ℕ) × List (R × R)) × List R × ℕ => a.1) := Primrec.fst
  have hL : Primrec (fun a : ((ℕ × ℕ × ℕ) × List (R × R)) × List R × ℕ => a.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun a : ((ℕ × ℕ × ℕ) × List (R × R)) × List R × ℕ => a.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hc3 := Primrec.nat_div.comp hc (Primrec.const 3)
  have hn (k : ℕ) := pr_nth.comp hc3 (Primrec.const k)
  have hq := pr_rclamp.comp (pr_rdec.comp (hn 0))
  have hget {f : ((ℕ × ℕ × ℕ) × List (R × R)) × List R × ℕ → ℕ} (hf : Primrec f) :=
    (Primrec.list_getD rz).comp hL hf
  have hv := pr_lookV.comp (Primrec.pair (Primrec.snd.comp hT) (Primrec.pair (hn 0) (hn 1)))
  refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 3))
    (Primrec.const 0)) (pr_leafV.comp (Primrec.fst.comp hT) hc3)
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 3))
      (Primrec.const 1))
      (pr_radd.comp (pr_rmul.comp (pr_rsub.comp (Primrec.const ro) hq) (hget (hn 1)))
        (pr_rmul.comp hq (hget (hn 2))))
      (pr_radd.comp (pr_rmul.comp hv (hget (pr_nth.comp (hn 2) (Primrec.const 0))))
        (pr_rmul.comp (pr_rsub.comp (Primrec.const ro) hv)
          (hget (pr_nth.comp (hn 2) (Primrec.const 1))))))

abbrev TCtx := (ℕ × ℕ × ℕ) × List (R × R)

theorem pr_treeVal : Primrec (fun a : TCtx × ℕ => treeVal a.1 a.2) := by
  have hT : Primrec (fun a : TCtx × ℕ => a.1) := Primrec.fst
  have hC : Primrec (fun a : TCtx × ℕ => a.2) := Primrec.snd
  have hrange : Primrec (fun a : TCtx × ℕ => List.range (a.2 + 1)) :=
    Primrec.list_range.comp (psucc hC)
  have hleaf : Primrec (fun (a : (TCtx × ℕ) × ℕ) => leafV a.1.1.1 a.2) :=
    pr_leafV.comp (Primrec.fst.comp (hT.comp Primrec.fst)) Primrec.snd
  have h0' : Primrec (fun a : TCtx × ℕ => (List.range (a.2 + 1)).map (fun c => leafV a.1.1 c)) :=
    Primrec.list_map hrange hleaf
  have h0 : Primrec (fun a : TCtx × ℕ => level0 a.1 a.2) := h0'.of_eq (fun a => rfl)
  have hg : Primrec (fun (b : ((TCtx × ℕ) × List R) × ℕ) => (b.1.1.1, b.1.2, b.2)) :=
    Primrec.pair (hT.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hst : Primrec (fun (b : ((TCtx × ℕ) × List R) × ℕ) => stepT b.1.1.1 b.1.2 b.2) :=
    (pr_stepT.comp hg).of_eq (fun _ => rfl)
  have hs' : Primrec (fun b : (TCtx × ℕ) × List R =>
      (List.range (b.1.2 + 1)).map (fun c => stepT b.1.1 b.2 c)) :=
    Primrec.list_map (hrange.comp Primrec.fst) hst
  have hs : Primrec₂ (fun (a : TCtx × ℕ) (Lv : List R) => levelStep a.1 a.2 Lv) :=
    hs'.of_eq (fun b => rfl)
  have hit : Primrec (fun a : TCtx × ℕ =>
      (fun Lv => levelStep a.1 a.2 Lv)^[a.2] (level0 a.1 a.2)) :=
    Primrec.nat_iterate hC h0 hs
  have hfin : Primrec (fun a : TCtx × ℕ =>
      ((fun Lv => levelStep a.1 a.2 Lv)^[a.2] (level0 a.1 a.2)).getD a.2 rz) :=
    (Primrec.list_getD rz).comp hit hC
  exact hfin.of_eq (fun a => rfl)

abbrev KArg := ((ℕ × ℕ) × List (R × R)) × ℕ × ℕ × ℕ × ℕ

theorem pr_kerR : Primrec (fun a : KArg => kerR a.1 a.2) := by
  have ho : Primrec (fun a : KArg => a.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hnO : Primrec (fun a : KArg => a.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hΛ : Primrec (fun a : KArg => a.1.2) := Primrec.snd.comp Primrec.fst
  have htc : Primrec (fun a : KArg => a.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun a : KArg => a.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun a : KArg => a.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec (fun a : KArg => a.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hget : Primrec (fun a : KArg => a.1.2.getD a.2.2.1 (rz, rz)) :=
    (Primrec.list_getD (rz, rz)).comp hΛ hs
  have h1 : Primrec (fun a : KArg => coreR (comp a.1.1.1 (a.1.2.getD a.2.2.1 (rz, rz))) a.2.2.2.2) :=
    pr_coreR.comp (pr_comp.comp ho hget) hb
  have hn3 : Primrec (fun a : KArg => ((a.1.1.2, 0, 0) : R)) :=
    pr3 hnO (Primrec.const 0) (Primrec.const 0)
  have h2 : Primrec (fun a : KArg => rinv (rnat a.1.1.2)) := (pr_rinv.comp hn3).of_eq (fun _ => rfl)
  have hpair : Primrec (fun a : KArg => (((a.1.1.1, a.1.1.2, a.2.2.2.2), a.1.2), a.2.1)) :=
    Primrec.pair (Primrec.pair (Primrec.pair ho (Primrec.pair hnO hb)) hΛ) htc
  have h3 : Primrec (fun a : KArg => treeVal ((a.1.1.1, a.1.1.2, a.2.2.2.2), a.1.2) a.2.1) :=
    (pr_treeVal.comp hpair).of_eq (fun _ => rfl)
  have hfin : Primrec (fun a : KArg => if a.2.2.2.1 = 0 then
      coreR (comp a.1.1.1 (a.1.2.getD a.2.2.1 (rz, rz))) a.2.2.2.2
      else if a.2.2.2.1 = 1 then rinv (rnat a.1.1.2)
      else treeVal ((a.1.1.1, a.1.1.2, a.2.2.2.2), a.1.2) a.2.1) :=
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h1
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h2 h3)
  exact hfin.of_eq (fun a => rfl)

theorem pr_itm : Primrec₂ itm := (Primrec.list_getD (0, 0, 0)).comp Primrec.fst Primrec.snd

theorem pr_tcode : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ => tcode a.1 a.2.1 a.2.2) := by
  have hm : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ => itm a.1 a.2.2) :=
    pr_itm.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hi : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ => a.2.1) := Primrec.fst.comp Primrec.snd
  have hm1 : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ => (itm a.1 a.2.2).2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hm)
  have hm2 : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ => (itm a.1 a.2.2).2.2) :=
    Primrec.snd.comp (Primrec.snd.comp hm)
  have hfin : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ =>
      if a.2.1 = 0 then (itm a.1 a.2.2).2.1 else (itm a.1 a.2.2).2.2) :=
    Primrec.ite (Primrec.eq.comp hi (Primrec.const 0)) hm1 hm2
  exact hfin.of_eq (fun a => rfl)

theorem pr_obs : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => obs a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hits : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => a.1) := Primrec.fst
  have ho : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => a.2.1) := Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hm : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => itm a.1 (a.2.2.2 + 1)) :=
    pr_itm.comp hits (psucc hs)
  have hm1 : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => (itm a.1 (a.2.2.2 + 1)).1) :=
    Primrec.fst.comp hm
  have hnth : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => nth (itm a.1 (a.2.2.2 + 1)).1 a.2.1) :=
    pr_nth.comp hm1 ho
  have hfin : Primrec (fun a : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ =>
      nth (itm a.1 (a.2.2.2 + 1)).1 a.2.1 % a.2.2.1) :=
    Primrec.nat_mod.comp hnth hn
  exact hfin.of_eq (fun a => rfl)

abbrev LArg := ((ℕ × ℕ) × List (R × R)) × List (ℕ × ℕ × ℕ) × ℕ × ℕ

theorem pr_likR : Primrec (fun a : LArg => likR a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hK : Primrec (fun a : LArg => a.1) := Primrec.fst
  have hits : Primrec (fun a : LArg => a.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun a : LArg => a.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun a : LArg => a.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hlist : Primrec (fun a : LArg => List.range (a.2.1.length - 1)) :=
    Primrec.list_range.comp (psub (Primrec.list_length.comp hits) (Primrec.const 1))
  have hA : Primrec (fun b : LArg × R × ℕ => b.1) := Primrec.fst
  have hq1 : Primrec (fun b : LArg × R × ℕ => b.2.1) := Primrec.fst.comp Primrec.snd
  have hq2 : Primrec (fun b : LArg × R × ℕ => b.2.2) := Primrec.snd.comp Primrec.snd
  have hitsA : Primrec (fun b : LArg × R × ℕ => b.1.2.1) := hits.comp hA
  have hiA : Primrec (fun b : LArg × R × ℕ => b.1.2.2.1) := hi.comp hA
  have htA : Primrec (fun b : LArg × R × ℕ => b.1.2.2.2) := ht.comp hA
  have hoA : Primrec (fun b : LArg × R × ℕ => b.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (hK.comp hA))
  have hnA : Primrec (fun b : LArg × R × ℕ => b.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (hK.comp hA))
  have hKA : Primrec (fun b : LArg × R × ℕ => b.1.1) := hK.comp hA
  have htc0 : Primrec (fun b : LArg × R × ℕ => (b.1.2.1, b.1.2.2.1, b.2.2)) :=
    Primrec.pair hitsA (Primrec.pair hiA hq2)
  have htc : Primrec (fun b : LArg × R × ℕ => tcode b.1.2.1 b.1.2.2.1 b.2.2) :=
    (pr_tcode.comp htc0).of_eq (fun _ => rfl)
  have hob0 : Primrec (fun b : LArg × R × ℕ => (b.1.2.1, b.1.1.1.1, b.1.1.1.2, b.2.2)) :=
    Primrec.pair hitsA (Primrec.pair hoA (Primrec.pair hnA hq2))
  have hob : Primrec (fun b : LArg × R × ℕ => obs b.1.2.1 b.1.1.1.1 b.1.1.1.2 b.2.2) :=
    (pr_obs.comp hob0).of_eq (fun _ => rfl)
  have hk0 : Primrec (fun b : LArg × R × ℕ =>
      (b.1.1, tcode b.1.2.1 b.1.2.2.1 b.2.2, b.2.2, b.1.2.2.2,
        obs b.1.2.1 b.1.1.1.1 b.1.1.1.2 b.2.2)) :=
    Primrec.pair hKA (Primrec.pair htc (Primrec.pair hq2 (Primrec.pair htA hob)))
  have hker : Primrec (fun b : LArg × R × ℕ =>
      kerR b.1.1 (tcode b.1.2.1 b.1.2.2.1 b.2.2, b.2.2, b.1.2.2.2,
        obs b.1.2.1 b.1.1.1.1 b.1.1.1.2 b.2.2)) :=
    (pr_kerR.comp hk0).of_eq (fun _ => rfl)
  have hstep : Primrec₂ (fun (a : LArg) (q : R × ℕ) => rmul q.1 (kerR a.1
      (tcode a.2.1 a.2.2.1 q.2, q.2, a.2.2.2, obs a.2.1 a.1.1.1 a.1.1.2 q.2))) :=
    pr_rmul.comp hq1 hker
  have hfin := Primrec.list_foldl hlist (Primrec.const ro) hstep
  exact hfin.of_eq (fun a => rfl)

theorem pr_ctxK : Primrec (fun a : List ℕ × List (R × R) × ℕ => ctxK a.1 a.2.1 a.2.2) := by
  have ho : Primrec (fun a : List ℕ × List (R × R) × ℕ => (a.2.2 + 1) % 2) :=
    Primrec.nat_mod.comp (psucc (Primrec.snd.comp Primrec.snd)) (Primrec.const 2)
  have hn : Primrec (fun a : List ℕ × List (R × R) × ℕ => a.1.getD ((a.2.2 + 1) % 2) 0) :=
    (Primrec.list_getD 0).comp Primrec.fst ho
  have hfin : Primrec (fun a : List ℕ × List (R × R) × ℕ =>
      (((a.2.2 + 1) % 2, a.1.getD ((a.2.2 + 1) % 2) 0), a.2.1)) :=
    Primrec.pair (Primrec.pair ho hn) (Primrec.fst.comp Primrec.snd)
  exact hfin.of_eq (fun a => rfl)

abbrev EArg := (List ℕ × List (ℕ × ℕ × ℕ)) × List (R × R) × ℕ × ℕ

theorem pr_termE : Primrec (fun a : EArg => termE a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2) := by
  have hscal : Primrec (fun a : EArg => a.1.1) := Primrec.fst.comp Primrec.fst
  have hits : Primrec (fun a : EArg => a.1.2) := Primrec.snd.comp Primrec.fst
  have hΛ : Primrec (fun a : EArg => a.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun a : EArg => a.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun a : EArg => a.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hK0 : Primrec (fun a : EArg => (a.1.1, a.2.1, a.2.2.1)) :=
    Primrec.pair hscal (Primrec.pair hΛ hi)
  have hK : Primrec (fun a : EArg => ctxK a.1.1 a.2.1 a.2.2.1) :=
    (pr_ctxK.comp hK0).of_eq (fun _ => rfl)
  have hs : Primrec (fun a : EArg => a.1.2.length - 1) :=
    psub (Primrec.list_length.comp hits) (Primrec.const 1)
  have htc0 : Primrec (fun a : EArg => (a.1.2, a.2.2.1, a.1.2.length - 1)) :=
    Primrec.pair hits (Primrec.pair hi hs)
  have htc : Primrec (fun a : EArg => tcode a.1.2 a.2.2.1 (a.1.2.length - 1)) :=
    (pr_tcode.comp htc0).of_eq (fun _ => rfl)
  have hidx : Primrec (fun a : EArg => 2 + 3 * a.2.2.1 + a.2.2.2) :=
    padd (padd (Primrec.const 2) (pmul (Primrec.const 3) hi)) ht
  have hw : Primrec (fun a : EArg => rdec (a.1.1.getD (2 + 3 * a.2.2.1 + a.2.2.2) 0)) :=
    pr_rdec.comp ((Primrec.list_getD 0).comp hscal hidx)
  have hl0 : Primrec (fun a : EArg => (ctxK a.1.1 a.2.1 a.2.2.1, a.1.2, a.2.2.1, a.2.2.2)) :=
    Primrec.pair hK (Primrec.pair hits (Primrec.pair hi ht))
  have hl : Primrec (fun a : EArg => likR (ctxK a.1.1 a.2.1 a.2.2.1) a.1.2 a.2.2.1 a.2.2.2) :=
    (pr_likR.comp hl0).of_eq (fun _ => rfl)
  have hk (b : ℕ) : Primrec (fun a : EArg => kerR (ctxK a.1.1 a.2.1 a.2.2.1)
      (tcode a.1.2 a.2.2.1 (a.1.2.length - 1), a.1.2.length - 1, a.2.2.2, b)) := by
    have h0 : Primrec (fun a : EArg => (ctxK a.1.1 a.2.1 a.2.2.1,
        tcode a.1.2 a.2.2.1 (a.1.2.length - 1), a.1.2.length - 1, a.2.2.2, b)) :=
      Primrec.pair hK (Primrec.pair htc (Primrec.pair hs (Primrec.pair ht (Primrec.const b))))
    exact (pr_kerR.comp h0).of_eq (fun _ => rfl)
  have hfin := pr_rmul.comp (pr_rmul.comp hw hl) (pr_rsub.comp (hk 0) (hk 1))
  exact hfin.of_eq (fun a => rfl)

abbrev EArg' := (List ℕ × List (ℕ × ℕ × ℕ)) × List (R × R) × ℕ

theorem pr_Ecode : Primrec (fun a : EArg' => Ecode a.1.1 a.1.2 a.2.1 a.2.2) := by
  have hT (t : ℕ) : Primrec (fun a : EArg' => termE a.1.1 a.1.2 a.2.1 a.2.2 t) := by
    have h0 : Primrec (fun a : EArg' => (a.1, a.2.1, a.2.2, t)) :=
      Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.const t)))
    exact (pr_termE.comp h0).of_eq (fun _ => rfl)
  have hfin := pr_radd.comp (pr_radd.comp (hT 0) (hT 1)) (hT 2)
  exact hfin.of_eq (fun a => rfl)

theorem pr_rowFix : Primrec (fun a : ℕ × R × R × R => rowFix a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hi : Primrec (fun a : ℕ × R × R × R => a.1) := Primrec.fst
  have he : Primrec (fun a : ℕ × R × R × R => a.2.1) := Primrec.fst.comp Primrec.snd
  have hf : Primrec (fun a : ℕ × R × R × R => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hg : Primrec (fun a : ℕ × R × R × R => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hfe : Primrec (fun a : ℕ × R × R × R => rsub a.2.2.1 a.2.1) := pr_rsub.comp hf he
  have hge : Primrec (fun a : ℕ × R × R × R => rsub a.2.2.2 a.2.1) := pr_rsub.comp hg he
  have hz1 : PrimrecPred (fun a : ℕ × R × R × R => a.2.1.1 = a.2.1.2.1) := pr_isZero.comp he
  have hz2 : PrimrecPred (fun a : ℕ × R × R × R =>
      (rsub a.2.2.1 a.2.1).1 = (rsub a.2.2.1 a.2.1).2.1) := pr_isZero.comp hfe
  have hz3 : PrimrecPred (fun a : ℕ × R × R × R =>
      (rsub a.2.2.2 a.2.1).1 = (rsub a.2.2.2 a.2.1).2.1) := pr_isZero.comp hge
  have hfin : Primrec (fun a : ℕ × R × R × R =>
      if a.2.1.1 = a.2.1.2.1 ∧ (rsub a.2.2.1 a.2.1).1 = (rsub a.2.2.1 a.2.1).2.1 ∧
        (rsub a.2.2.2 a.2.1).1 = (rsub a.2.2.2 a.2.1).2.1 then
        (if a.1 = 0 then (rhalfNeg, rz, ro) else (rhalfNeg, ro, rz))
      else (a.2.1, rsub a.2.2.1 a.2.1, rsub a.2.2.2 a.2.1)) :=
    Primrec.ite (hz1.and (hz2.and hz3))
      (Primrec.ite (Primrec.eq.comp hi (Primrec.const 0)) (Primrec.const (rhalfNeg, rz, ro))
        (Primrec.const (rhalfNeg, ro, rz)))
      (Primrec.pair he (Primrec.pair hfe hge))
  exact hfin.of_eq (fun a => rfl)

theorem pr_cramer : Primrec (fun a : (R × R × R) × (R × R × R) => cramer a.1 a.2) := by
  have e0 : Primrec (fun a : (R × R × R) × (R × R × R) => a.1.1) := Primrec.fst.comp Primrec.fst
  have a00 : Primrec (fun a : (R × R × R) × (R × R × R) => a.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have a01 : Primrec (fun a : (R × R × R) × (R × R × R) => a.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have e1 : Primrec (fun a : (R × R × R) × (R × R × R) => a.2.1) := Primrec.fst.comp Primrec.snd
  have a10 : Primrec (fun a : (R × R × R) × (R × R × R) => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have a11 : Primrec (fun a : (R × R × R) × (R × R × R) => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hdet : Primrec (fun a : (R × R × R) × (R × R × R) => detR a.1 a.2) :=
    (pr_rsub.comp (pr_rmul.comp a00 a11) (pr_rmul.comp a01 a10)).of_eq (fun a => rfl)
  have hfin : Primrec (fun a : (R × R × R) × (R × R × R) =>
      (rdiv (rsub (rmul a.1.2.2 a.2.1) (rmul a.2.2.2 a.1.1)) (detR a.1 a.2),
       rdiv (rsub (rmul a.2.2.1 a.1.1) (rmul a.1.2.1 a.2.1)) (detR a.1 a.2))) :=
    Primrec.pair (pr_rdiv.comp (pr_rsub.comp (pr_rmul.comp a01 e1) (pr_rmul.comp a11 e0)) hdet)
      (pr_rdiv.comp (pr_rsub.comp (pr_rmul.comp a10 e0) (pr_rmul.comp a00 e1)) hdet)
  exact hfin.of_eq (fun a => rfl)

abbrev SArg := (List ℕ × List (ℕ × ℕ × ℕ)) × List (R × R)

theorem pr_solveAt : Primrec (fun a : SArg => solveAt a.1.1 a.1.2 a.2) := by
  have hE (z : R × R) (i : ℕ) : Primrec (fun a : SArg => Ecode a.1.1 a.1.2 (a.2 ++ [z]) i) := by
    have h0 : Primrec (fun a : SArg => (a.1, a.2 ++ [z], i)) :=
      Primrec.pair Primrec.fst (Primrec.pair
        (Primrec.list_append.comp Primrec.snd (Primrec.const [z])) (Primrec.const i))
    exact (pr_Ecode.comp h0).of_eq (fun _ => rfl)
  have hrow (i : ℕ) : Primrec (fun a : SArg => rowAt a.1.1 a.1.2 a.2 i) := by
    have h0 : Primrec (fun a : SArg => (i, Ecode a.1.1 a.1.2 (a.2 ++ [(rz, rz)]) i,
        Ecode a.1.1 a.1.2 (a.2 ++ [(ro, rz)]) i, Ecode a.1.1 a.1.2 (a.2 ++ [(rz, ro)]) i)) :=
      Primrec.pair (Primrec.const i)
        (Primrec.pair (hE (rz, rz) i) (Primrec.pair (hE (ro, rz) i) (hE (rz, ro) i)))
    exact (pr_rowFix.comp h0).of_eq (fun _ => rfl)
  have hraw0 : Primrec (fun a : SArg => (rowAt a.1.1 a.1.2 a.2 0, rowAt a.1.1 a.1.2 a.2 1)) :=
    Primrec.pair (hrow 0) (hrow 1)
  have hraw : Primrec (fun a : SArg => solveRaw a.1.1 a.1.2 a.2) :=
    (pr_cramer.comp hraw0).of_eq (fun a => rfl)
  have hfin : Primrec (fun a : SArg => (rclamp (solveRaw a.1.1 a.1.2 a.2).1,
      rclamp (solveRaw a.1.1 a.1.2 a.2).2)) :=
    Primrec.pair (pr_rclamp.comp (Primrec.fst.comp hraw)) (pr_rclamp.comp (Primrec.snd.comp hraw))
  exact hfin.of_eq (fun a => rfl)

abbrev TArg := (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ

theorem pr_tableN : Primrec (fun a : TArg => tableN a.1.1 a.1.2 a.2) := by
  have hq1 : Primrec (fun b : TArg × List (R × R) × ℕ => b.2.1) := Primrec.fst.comp Primrec.snd
  have hq2 : Primrec (fun b : TArg × List (R × R) × ℕ => b.2.2) := Primrec.snd.comp Primrec.snd
  have hscal : Primrec (fun b : TArg × List (R × R) × ℕ => b.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hits : Primrec (fun b : TArg × List (R × R) × ℕ => b.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htk : Primrec (fun b : TArg × List (R × R) × ℕ => b.1.1.2.take (b.2.2 + 1)) :=
    Primrec.list_take.comp (psucc hq2) hits
  have h0 : Primrec (fun b : TArg × List (R × R) × ℕ =>
      ((b.1.1.1, b.1.1.2.take (b.2.2 + 1)), b.2.1)) :=
    Primrec.pair (Primrec.pair hscal htk) hq1
  have hsol : Primrec (fun b : TArg × List (R × R) × ℕ =>
      solveAt b.1.1.1 (b.1.1.2.take (b.2.2 + 1)) b.2.1) :=
    (pr_solveAt.comp h0).of_eq (fun _ => rfl)
  have hstep : Primrec₂ (fun (a : TArg) (q : List (R × R) × ℕ) =>
      q.1 ++ [solveAt a.1.1 (a.1.2.take (q.2 + 1)) q.1]) :=
    Primrec.list_append.comp hq1 (Primrec.list_cons.comp hsol (Primrec.const []))
  have hfin := Primrec.list_foldl (Primrec.list_range.comp
    (Primrec.snd : Primrec (fun a : TArg => a.2))) (Primrec.const []) hstep
  exact hfin.of_eq (fun a => rfl)

theorem pr_tci : Primrec₂ tci :=
  Primrec₂.natPair.comp (Primrec.const 6) (Primrec₂.natPair.comp Primrec.fst
    (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.encode.comp Primrec.snd)))

/-- The instance name read from a list (shifted by one: the head is the tolerance). -/
def rd (l : List ℕ) (k : ℕ) : ℕ := l.getD (k + 1) 0

theorem pr_rd : Primrec₂ rd := (Primrec.list_getD 0).comp Primrec.fst (psucc Primrec.snd)

theorem pr_scalOf : Primrec (fun l : List ℕ => scalOf (rd l)) := by
  have hr (k : ℕ) : Primrec (fun l : List ℕ => rd l k) := pr_rd.comp Primrec.id (Primrec.const k)
  have hc {f : List ℕ → ℕ} {t : List ℕ → List ℕ} (hf : Primrec f) (ht : Primrec t) :
      Primrec (fun l => f l :: t l) := Primrec.list_cons.comp hf ht
  have hfin := hc (padd (hr (Nat.pair 1 0)) (Primrec.const 2)) (hc (padd (hr (Nat.pair 1 1)) (Primrec.const 2))
    (hc (hr (Nat.pair 4 (Nat.pair 0 0))) (hc (hr (Nat.pair 4 (Nat.pair 0 1)))
    (hc (hr (Nat.pair 4 (Nat.pair 0 2))) (hc (hr (Nat.pair 4 (Nat.pair 1 0)))
    (hc (hr (Nat.pair 4 (Nat.pair 1 1))) (hc (hr (Nat.pair 4 (Nat.pair 1 2)))
      (Primrec.const []))))))))
  exact hfin.of_eq (fun l => rfl)

theorem pr_itsOf : Primrec (fun a : List ℕ × List ℕ => itsOf (rd a.1) a.2) := by
  have hcur : Primrec (fun a : List ℕ × List ℕ => a.2) := Primrec.snd
  have hs : Primrec (fun b : (List ℕ × List ℕ) × ℕ => b.2) := Primrec.snd
  have hc : Primrec (fun b : (List ℕ × List ℕ) × ℕ => b.1.2) := Primrec.snd.comp Primrec.fst
  have hl : Primrec (fun b : (List ℕ × List ℕ) × ℕ => b.1.1) := Primrec.fst.comp Primrec.fst
  have htk : Primrec (fun b : (List ℕ × List ℕ) × ℕ => b.1.2.take b.2) :=
    Primrec.list_take.comp hs hc
  have hg : Primrec₂ (fun (a : List ℕ × List ℕ) (s : ℕ) =>
      ((if s = 0 then 0 else a.2.getD (s - 1) 0, rd a.1 (tci 0 (a.2.take s)),
        rd a.1 (tci 1 (a.2.take s))) : ℕ × ℕ × ℕ)) :=
    Primrec.pair (Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) (Primrec.const 0)
        ((Primrec.list_getD 0).comp hc (psub hs (Primrec.const 1))))
      (Primrec.pair (pr_rd.comp hl (pr_tci.comp (Primrec.const 0) htk))
        (pr_rd.comp hl (pr_tci.comp (Primrec.const 1) htk)))
  have hfin := Primrec.list_map (Primrec.list_range.comp
    (psucc (Primrec.list_length.comp hcur))) hg
  exact hfin.of_eq (fun a => rfl)

theorem pr_answer : Primrec (fun a : List ℕ × ℕ => answer (rd a.1) a.2) := by
  have hn : Primrec (fun a : List ℕ × ℕ => a.2) := Primrec.snd
  have hu1 : Primrec (fun a : List ℕ × ℕ => a.2.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp hn)
  have hu2 : Primrec (fun a : List ℕ × ℕ => a.2.unpair.2) := Primrec.snd.comp (Primrec.unpair.comp hn)
  have hhc : Primrec (fun a : List ℕ × ℕ => a.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hu2)
  have hrest : Primrec (fun a : List ℕ × ℕ => a.2.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hu2)
  have ha : Primrec (fun a : List ℕ × ℕ => a.2.unpair.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hrest)
  have hcur : Primrec (fun a : List ℕ × ℕ => listOf a.2.unpair.2.unpair.1) := pr_listOf.comp hhc
  have hscal : Primrec (fun a : List ℕ × ℕ => scalOf (rd a.1)) := pr_scalOf.comp Primrec.fst
  have hits0 : Primrec (fun a : List ℕ × ℕ => (a.1, listOf a.2.unpair.2.unpair.1)) :=
    Primrec.pair Primrec.fst hcur
  have hits : Primrec (fun a : List ℕ × ℕ => itsOf (rd a.1) (listOf a.2.unpair.2.unpair.1)) :=
    (pr_itsOf.comp hits0).of_eq (fun _ => rfl)
  have htab0 : Primrec (fun a : List ℕ × ℕ => ((scalOf (rd a.1),
      itsOf (rd a.1) (listOf a.2.unpair.2.unpair.1)),
      (listOf a.2.unpair.2.unpair.1).length + 1)) :=
    Primrec.pair (Primrec.pair hscal hits) (psucc (Primrec.list_length.comp hcur))
  have htab : Primrec (fun a : List ℕ × ℕ => tableN (scalOf (rd a.1))
      (itsOf (rd a.1) (listOf a.2.unpair.2.unpair.1))
      ((listOf a.2.unpair.2.unpair.1).length + 1)) :=
    (pr_tableN.comp htab0).of_eq (fun _ => rfl)
  have hsol : Primrec (fun a : List ℕ × ℕ => solOf (rd a.1) (listOf a.2.unpair.2.unpair.1)) :=
    ((Primrec.list_getD (rz, rz)).comp htab (Primrec.list_length.comp hcur)).of_eq (fun a => rfl)
  have hfin := pr_renc.comp (pr_coreR.comp (pr_comp.comp hu1 hsol) ha)
  exact hfin.of_eq (fun a => rfl)

/-! ## §3  The oracle code -/

open P4.OracleCodes (prefixOf)

theorem realizes_of_bound' {f : (ℕ → ℕ) → ℕ → ℕ} {bound : ℕ → ℕ}
    (hf : Primrec (fun a : List ℕ × ℕ => f (fun i => a.1.getD i 0) a.2)) (hb : Primrec bound)
    (agree : ∀ {g g' n}, (∀ j < bound n, g j = g' j) → f g n = f g' n) :
    ∃ c : OCode, ∀ g, Realizes c g (f g) := by
  let φ (l : List ℕ) (n : ℕ) : Option ℕ :=
    if bound n ≤ l.length then some (f (fun i => l.getD i 0) n) else none
  have hφ : Computable₂ φ :=
    (Primrec.ite (Primrec.nat_le.comp (hb.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)) (Primrec.option_some.comp hf)
      (Primrec.const none)).to₂.to_comp
  have adequate (g : ℕ → ℕ) (n m : ℕ) (hm : bound n ≤ m) :
      φ (prefixOf g m) n = some (f g n) := by
    have hagree : ∀ j < bound n, (prefixOf g m).getD j 0 = g j := by
      intro j hj
      have hjm : j < m := hj.trans_le hm
      have hjl : j < (prefixOf g m).length := by simpa [prefixOf] using hjm
      rw [List.getD_eq_getElem _ _ hjl]
      simp [prefixOf]
    have heq := agree hagree
    simp only [φ, show (prefixOf g m).length = m by simp [prefixOf], hm, ite_eq_left, heq]
  have value (g : ℕ → ℕ) (n m v : ℕ) (h : φ (prefixOf g m) n = some v) : v = f g n := by
    by_cases hm : bound n ≤ m
    · exact (Option.some.inj ((adequate g n m hm).symm.trans h)).symm
    · simp [φ, prefixOf, hm] at h
  obtain ⟨c, hc⟩ := P4.OracleCodes.main_result.2.2 φ hφ
  refine ⟨c, fun g n => (hc g n (fun m m' v v' h h' => ?_) (f g n)).mpr ?_⟩
  · exact (value g n m v h).trans (value g n m' v' h').symm
  · exact ⟨bound n, adequate g n _ le_rfl⟩

theorem pair_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  have h1 : Nat.pair a b ≤ Nat.pair a' b := by
    rcases ha.lt_or_eq with h | h
    · exact (Nat.pair_lt_pair_left b h).le
    · rw [h]
  have h2 : Nat.pair a' b ≤ Nat.pair a' b' := by
    rcases hb.lt_or_eq with h | h
    · exact (Nat.pair_lt_pair_right a' h).le
    · rw [h]
  exact h1.trans h2

theorem encode_take_le (l : List ℕ) (s : ℕ) : Encodable.encode (l.take s) ≤ Encodable.encode l := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    cases s with
    | zero => simp
    | succ s =>
      simp only [List.take_succ_cons]
      change Nat.succ (Nat.pair a (Encodable.encode (l.take s))) ≤
        Nat.succ (Nat.pair a (Encodable.encode l))
      exact Nat.succ_le_succ (pair_mono le_rfl (ih s))

def bound (n : ℕ) : ℕ :=
  Nat.pair 6 (Nat.pair 1 (Nat.pair 0 n)) + Nat.pair 4 (Nat.pair 1 2) + Nat.pair 1 1 + 2

theorem pr_bound : Primrec bound := by
  have h1 : Primrec (fun n : ℕ => Nat.pair 6 (Nat.pair 1 (Nat.pair 0 n))) :=
    Primrec₂.natPair.comp (Primrec.const 6) (Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id))
  exact (padd (padd (padd h1 (Primrec.const _)) (Primrec.const _)) (Primrec.const 2)).of_eq
    (fun n => rfl)

theorem answer_agree {g g' : ℕ → ℕ} {n : ℕ} (h : ∀ j < bound n, g j = g' j) :
    answer (tailStream g) n = answer (tailStream g') n := by
  have hw : ∀ i t, i ≤ 1 → t ≤ 2 →
      tailStream g (Nat.pair 4 (Nat.pair i t)) = tailStream g' (Nat.pair 4 (Nat.pair i t)) := by
    intro i t hi ht
    apply h
    have := pair_mono (le_refl 4) (pair_mono hi ht)
    unfold bound
    omega
  have hn : ∀ j, j ≤ 1 →
      tailStream g (Nat.pair 1 j) = tailStream g' (Nat.pair 1 j) := by
    intro j hj
    apply h
    have := pair_mono (le_refl 1) hj
    unfold bound
    omega
  have hscal : scalOf (tailStream g) = scalOf (tailStream g') := by
    simp only [scalOf, hn 0 (by norm_num), hn 1 le_rfl, hw 0 0 (by norm_num) (by norm_num),
      hw 0 1 (by norm_num) (by norm_num), hw 0 2 (by norm_num) le_rfl,
      hw 1 0 le_rfl (by norm_num), hw 1 1 le_rfl (by norm_num), hw 1 2 le_rfl le_rfl]
  have hits : itsOf (tailStream g) (listOf n.unpair.2.unpair.1) =
      itsOf (tailStream g') (listOf n.unpair.2.unpair.1) := by
    unfold itsOf
    apply List.map_congr_left
    intro s _
    have hc : Encodable.encode (listOf n.unpair.2.unpair.1) ≤ n := by
      rw [show Encodable.encode (listOf n.unpair.2.unpair.1) = n.unpair.2.unpair.1 from
        Denumerable.encode_ofNat _]
      exact (Nat.unpair_left_le _).trans (Nat.unpair_right_le _)
    have ht : ∀ i, i ≤ 1 → tailStream g (tci i ((listOf n.unpair.2.unpair.1).take s)) =
        tailStream g' (tci i ((listOf n.unpair.2.unpair.1).take s)) := by
      intro i hi
      apply h
      have := pair_mono (le_refl 6) (pair_mono hi (pair_mono (le_refl 0)
        ((encode_take_le (listOf n.unpair.2.unpair.1) s).trans hc)))
      unfold tci bound
      omega
    rw [ht 0 (by norm_num), ht 1 le_rfl]
  simp only [answer, solOf, hscal, hits]

theorem exists_code : ∃ c : OCode, ∀ r, Realizes c r (fun n => answer (tailStream r) n) :=
  realizes_of_bound' (f := fun r n => answer (tailStream r) n) (bound := fun n => bound n + 1)
    (pr_answer.of_eq (fun a => rfl)) (padd pr_bound (Primrec.const 1))
    (fun {g g' n} h => answer_agree (fun j hj => h j (by omega)))

/-! ## §4  Rational semantics of trees under core-supported tables -/

/-- Core-supported distribution with mass `v` on action `0` and `1 - v` on action `1`. -/
def coreQ (v : ℚ) {n : ℕ} (a : Fin n) : ℚ := if a.val = 0 then v else if a.val = 1 then 1 - v else 0

theorem sum_coreQ {n : ℕ} (hn : 2 ≤ n) (v : ℚ) (F : Fin n → ℚ) :
    ∑ a, coreQ v a * F a = v * F ⟨0, by omega⟩ + (1 - v) * F ⟨1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [coreQ]

theorem sum_coreQ_real {n : ℕ} (hn : 2 ≤ n) (v : ℚ) (F : Fin n → ℝ) :
    ∑ a, ((coreQ v a : ℚ) : ℝ) * F a = (v : ℝ) * F ⟨0, by omega⟩ + (1 - (v : ℝ)) * F ⟨1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [coreQ]

theorem coreQ_nonneg {v : ℚ} (h0 : 0 ≤ v) (h1 : v ≤ 1) {n : ℕ} (a : Fin n) : 0 ≤ coreQ v a := by
  unfold coreQ
  split_ifs <;> linarith

variable {G : Game}

def evalQ {i : G.Player} (lk : G.Player → G.History → ℚ) : DTree G i → G.OppAction i → ℚ
  | .leaf b', b => if b = b' then 1 else 0
  | .coin q _ lo hi, b => (1 - q) * evalQ lk lo b + q * evalQ lk hi b
  | .sample j g kids, b => ∑ a, coreQ (lk j g) a * evalQ lk (kids a) b

/-- The profile of a table of rational values (clamped into `[0,1]`). -/
def profOf (lk : G.Player → G.History → ℚ) : Profile G := fun j =>
  { prob := fun h a => ((coreQ (clamp01 (lk j h)) a : ℚ) : ℝ)
    nonneg := fun h a => by
      have := clamp01_mem (lk j h)
      exact_mod_cast coreQ_nonneg this.1 this.2 a
    sum_one := fun h => by
      have := sum_coreQ_real (G.two_le_nA j) (clamp01 (lk j h)) (fun _ => 1)
      simp only [mul_one] at this
      rw [this]
      ring }

theorem eval_profOf {i : G.Player} (lk : G.Player → G.History → ℚ) :
    ∀ (t : DTree G i) (b : G.OppAction i),
      t.eval (profOf lk) b = ((evalQ (fun j g => clamp01 (lk j g)) t b : ℚ) : ℝ)
  | .leaf b', b => by
    simp only [DTree.eval, evalQ]
    split_ifs <;> simp
  | .coin q _ lo hi, b => by
    simp only [DTree.eval, evalQ, eval_profOf lk lo b, eval_profOf lk hi b]
    push_cast
    ring
  | .sample j g kids, b => by
    simp only [DTree.eval, evalQ, eval_profOf lk (kids _) b]
    push_cast
    rfl

theorem evalQ_congr {i : G.Player} {lk lk' : G.Player → G.History → ℚ} {h : G.History}
    (hlk : ∀ j g, g <+: h → lk j g = lk' j g) :
    ∀ (t : DTree G i), t.Local 0 h → ∀ b, evalQ lk t b = evalQ lk' t b
  | .leaf _, _, b => rfl
  | .coin q _ lo hi, ⟨h1, h2⟩, b => by
    simp only [evalQ, evalQ_congr hlk lo h1 b, evalQ_congr hlk hi h2 b]
  | .sample j g kids, ⟨hg, hk⟩, b => by
    have hpre : g <+: h := by
      rcases hg with hg | ⟨hg1, hg2⟩
      · exact hg
      · have := hg1.eq_of_length (by have := hg1.length_le; omega)
        rw [this]
    simp only [evalQ, hlk j g hpre, evalQ_congr hlk (kids _) (hk _) b]

/-- Replace the table at the history `h` by `u`. -/
def lkz (lk : G.Player → G.History → ℚ) (h : G.History) (u : G.Player → ℚ) :
    G.Player → G.History → ℚ :=
  fun j g => if g = h then u j else lk j g

theorem evalQ_const {i : G.Player} (lk : G.Player → G.History → ℚ) (h : G.History) :
    ∀ (t : DTree G i), curDepth h t = 0 → ∀ b u u',
      evalQ (lkz lk h u) t b = evalQ (lkz lk h u') t b
  | .leaf _, _, b, u, u' => rfl
  | .coin q _ lo hi, hc, b, u, u' => by
    simp only [curDepth, Nat.max_eq_zero_iff] at hc
    simp only [evalQ, evalQ_const lk h lo hc.1 b u u', evalQ_const lk h hi hc.2 b u u']
  | .sample j g kids, hc, b, u, u' => by
    simp only [curDepth] at hc
    have hg : g ≠ h := by
      intro e
      simp [e] at hc
    have hk : ∀ a, curDepth h (kids a) = 0 := by
      intro a
      have := Finset.le_sup (f := fun a => curDepth h (kids a)) (Finset.mem_univ a)
      simp only [hg, if_false, zero_add] at hc
      omega
    simp only [evalQ, lkz, hg, if_false, evalQ_const lk h (kids _) (hk _) b u u']

theorem evalQ_affine {i : G.Player} (lk : G.Player → G.History → ℚ) (h : G.History) :
    ∀ (t : DTree G i), curDepth h t ≤ 1 → ∀ b, ∃ (A : ℚ) (B : G.Player → ℚ),
      ∀ u, evalQ (lkz lk h u) t b = A + ∑ j, B j * u j
  | .leaf b', _, b => ⟨evalQ (lkz lk h 0) (.leaf b') b, 0, fun u => by simp [evalQ]⟩
  | .coin q _ lo hi, hc, b => by
    simp only [curDepth, max_le_iff] at hc
    obtain ⟨A1, B1, h1⟩ := evalQ_affine lk h lo hc.1 b
    obtain ⟨A2, B2, h2⟩ := evalQ_affine lk h hi hc.2 b
    refine ⟨(1 - q) * A1 + q * A2, fun j => (1 - q) * B1 j + q * B2 j, fun u => ?_⟩
    simp only [evalQ, h1, h2, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  | .sample j g kids, hc, b => by
    simp only [curDepth] at hc
    by_cases hg : g = h
    · subst hg
      simp only [if_true] at hc
      have hk : ∀ a, curDepth g (kids a) = 0 := by
        intro a
        have := Finset.le_sup (f := fun a => curDepth g (kids a)) (Finset.mem_univ a)
        omega
      let c0 := evalQ (lkz lk g 0) (kids ⟨0, by have := G.two_le_nA j; omega⟩) b
      let c1 := evalQ (lkz lk g 0) (kids ⟨1, by have := G.two_le_nA j; omega⟩) b
      refine ⟨c1, fun j' => if j' = j then c0 - c1 else 0, fun u => ?_⟩
      simp only [evalQ]
      rw [sum_coreQ (G.two_le_nA j)]
      rw [evalQ_const lk g _ (hk _) b u 0, evalQ_const lk g _ (hk _) b u 0]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, lkz]
      simp only [c0, c1]
      ring
    · simp only [hg, if_false, zero_add] at hc
      have hk : ∀ a, curDepth h (kids a) ≤ 1 := fun a =>
        (Finset.le_sup (f := fun a => curDepth h (kids a)) (Finset.mem_univ a)).trans hc
      choose A B hAB using fun a => evalQ_affine lk h (kids a) (hk a) b
      refine ⟨∑ a, coreQ (lk j g) a * A a, fun j' => ∑ a, coreQ (lk j g) a * B a j', fun u => ?_⟩
      simp only [evalQ, lkz, hg, if_false, hAB, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm (f := fun x y => coreQ (lk j g) x * (B x y * u y))]
      simp only [mul_assoc]

theorem evalQ_bounds {i : G.Player} (lk : G.Player → G.History → ℚ)
    (hlk : ∀ j g, 0 ≤ lk j g ∧ lk j g ≤ 1) :
    ∀ (t : DTree G i) (b b' : G.OppAction i),
      0 ≤ evalQ lk t b ∧ (b ≠ b' → evalQ lk t b + evalQ lk t b' ≤ 1)
  | .leaf b'', b, b' => by
    simp only [evalQ]
    refine ⟨by split_ifs <;> norm_num, fun hne => ?_⟩
    split_ifs with h1 h2 <;> try norm_num
    exact absurd (h1.trans h2.symm) hne
  | .coin q hq lo hi, b, b' => by
    obtain ⟨l0, l1⟩ := evalQ_bounds lk hlk lo b b'
    obtain ⟨h0, h1⟩ := evalQ_bounds lk hlk hi b b'
    have l0' := (evalQ_bounds lk hlk lo b' b).1
    have h0' := (evalQ_bounds lk hlk hi b' b).1
    simp only [evalQ]
    refine ⟨by nlinarith [hq.1, hq.2], fun hne => ?_⟩
    have := l1 hne
    have := h1 hne
    nlinarith [hq.1, hq.2]
  | .sample j g kids, b, b' => by
    have hn := G.two_le_nA j
    simp only [evalQ, sum_coreQ hn]
    obtain ⟨v0, v1⟩ := hlk j g
    have k0 := evalQ_bounds lk hlk (kids ⟨0, by omega⟩) b b'
    have k1 := evalQ_bounds lk hlk (kids ⟨1, by omega⟩) b b'
    have k0' := (evalQ_bounds lk hlk (kids ⟨0, by omega⟩) b' b).1
    have k1' := (evalQ_bounds lk hlk (kids ⟨1, by omega⟩) b' b).1
    refine ⟨by nlinarith [k0.1, k1.1], fun hne => ?_⟩
    have := k0.2 hne
    have := k1.2 hne
    nlinarith

/-! ## §5  The 2×2 solve step over `ℚ` -/

def rowQ (i : ℕ) (e f g : ℚ) : ℚ × ℚ × ℚ :=
  if e = 0 ∧ f - e = 0 ∧ g - e = 0 then (if i = 0 then (-1 / 2, 0, 1) else (-1 / 2, 1, 0))
  else (e, f - e, g - e)

def cramerQ (r0 r1 : ℚ × ℚ × ℚ) : ℚ × ℚ :=
  ((r0.2.2 * r1.1 - r1.2.2 * r0.1) / (r0.2.1 * r1.2.2 - r0.2.2 * r1.2.1),
   (r1.2.1 * r0.1 - r0.2.1 * r1.1) / (r0.2.1 * r1.2.2 - r0.2.2 * r1.2.1))

structure RowData (P Q A Bs Bo : ℚ) : Prop where
  P_nonneg : 0 ≤ P
  Q_nonneg : 0 ≤ Q
  Q_le : 3 * Q ≤ P
  Bs_le : |Bs| ≤ 2
  Bo_le : |Bo| ≤ 2
  mid_le : |A + Bs / 2 + Bo / 2| ≤ 1

/-- The generic row in own coordinates `(s, o)`. -/
def genRow (e fs fo : ℚ) : ℚ × ℚ × ℚ :=
  if e = 0 ∧ fs - e = 0 ∧ fo - e = 0 then (-1 / 2, 0, 1) else (e, fs - e, fo - e)

theorem abs_delta_le {A Bs Bo s o : ℚ} (hBs : |Bs| ≤ 2) (hBo : |Bo| ≤ 2)
    (hmid : |A + Bs / 2 + Bo / 2| ≤ 1) :
    |A + Bs * s + Bo * o| ≤ 1 + 2 * |s - 1 / 2| + 2 * |o - 1 / 2| := by
  have e : A + Bs * s + Bo * o = (A + Bs / 2 + Bo / 2) + Bs * (s - 1 / 2) + Bo * (o - 1 / 2) := by
    ring
  rw [e]
  have t1 := abs_add_le (A + Bs / 2 + Bo / 2 + Bs * (s - 1 / 2)) (Bo * (o - 1 / 2))
  have t2 := abs_add_le (A + Bs / 2 + Bo / 2) (Bs * (s - 1 / 2))
  rw [abs_mul] at t1 t2
  have := mul_le_mul_of_nonneg_right hBs (abs_nonneg (s - 1 / 2))
  have := mul_le_mul_of_nonneg_right hBo (abs_nonneg (o - 1 / 2))
  linarith

theorem genRow_spec {F : ℚ → ℚ → ℚ} {P Q A Bs Bo : ℚ} (hd : RowData P Q A Bs Bo)
    (hF : ∀ s o, F s o = P * (2 * o - 1) + Q * (A + Bs * s + Bo * o)) :
    |(genRow (F 0 0) (F 1 0) (F 0 1)).2.1| < (genRow (F 0 0) (F 1 0) (F 0 1)).2.2 ∧
      ∀ s o, (genRow (F 0 0) (F 1 0) (F 0 1)).1 + (genRow (F 0 0) (F 1 0) (F 0 1)).2.1 * s +
        (genRow (F 0 0) (F 1 0) (F 0 1)).2.2 * o = 0 →
      F s o = 0 ∧ 2 * |o - 1 / 2| ≤ (1 + 2 * |s - 1 / 2| + 2 * |o - 1 / 2|) / 3 := by
  have hP := hd.P_nonneg
  have hQ := hd.Q_nonneg
  have hQP := hd.Q_le
  have hBs := hd.Bs_le
  have hBo := hd.Bo_le
  have hmid := hd.mid_le
  have he : F 0 0 = -P + Q * A := by rw [hF]; ring
  have hfs : F 1 0 - F 0 0 = Q * Bs := by rw [hF, hF]; ring
  have hfo : F 0 1 - F 0 0 = 2 * P + Q * Bo := by rw [hF, hF]; ring
  rcases hP.lt_or_eq with hPpos | hP0
  · have hBo' : -2 ≤ Bo := (abs_le.mp hBo).1
    have hQBo : -(2 * Q) ≤ Q * Bo := by nlinarith
    have hpos : 0 < F 0 1 - F 0 0 := by rw [hfo]; linarith
    have hr : genRow (F 0 0) (F 1 0) (F 0 1) = (F 0 0, F 1 0 - F 0 0, F 0 1 - F 0 0) := by
      unfold genRow
      rw [if_neg (fun h => hpos.ne' h.2.2)]
    rw [hr]
    refine ⟨?_, fun s o hso => ?_⟩
    · simp only
      rw [hfs, hfo, abs_mul, abs_of_nonneg hQ]
      have : Q * |Bs| ≤ Q * 2 := mul_le_mul_of_nonneg_left hBs hQ
      linarith
    · simp only at hso
      have hFso : F s o = 0 := by
        rw [hF]
        linear_combination hso - he - s * hfs - o * hfo
      refine ⟨hFso, ?_⟩
      rw [hF] at hFso
      have hΔ := abs_delta_le (s := s) (o := o) hBs hBo hmid
      have hPo : P * |2 * o - 1| = Q * |A + Bs * s + Bo * o| := by
        have h' : P * (2 * o - 1) = -(Q * (A + Bs * s + Bo * o)) := by linarith
        have := congrArg abs h'
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hPpos, abs_of_nonneg hQ] at this
        exact this
      have h2o : |2 * o - 1| = 2 * |o - 1 / 2| := by
        rw [show 2 * o - 1 = 2 * (o - 1 / 2) by ring, abs_mul]
        norm_num
      have hQΔ : Q * |A + Bs * s + Bo * o| ≤ Q * (1 + 2 * |s - 1 / 2| + 2 * |o - 1 / 2|) :=
        mul_le_mul_of_nonneg_left hΔ hQ
      have hX : 0 ≤ 1 + 2 * |s - 1 / 2| + 2 * |o - 1 / 2| := by positivity
      have hQX : Q * (1 + 2 * |s - 1 / 2| + 2 * |o - 1 / 2|) ≤
          P / 3 * (1 + 2 * |s - 1 / 2| + 2 * |o - 1 / 2|) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
      have hfin : P * |2 * o - 1| ≤ P * ((1 + 2 * |s - 1 / 2| + 2 * |o - 1 / 2|) / 3) := by
        rw [hPo]
        have : P / 3 * (1 + 2 * |s - 1 / 2| + 2 * |o - 1 / 2|) =
            P * ((1 + 2 * |s - 1 / 2| + 2 * |o - 1 / 2|) / 3) := by ring
        linarith
      have := le_of_mul_le_mul_left hfin hPpos
      rw [h2o] at this
      exact this
  · have hQ0 : Q = 0 := by linarith
    have hF0 : ∀ s o, F s o = 0 := fun s o => by rw [hF, ← hP0, hQ0]; ring
    have hr : genRow (F 0 0) (F 1 0) (F 0 1) = (-1 / 2, 0, 1) := by
      unfold genRow
      rw [if_pos (by simp [hF0])]
    rw [hr]
    refine ⟨by norm_num, fun s o hso => ⟨hF0 s o, ?_⟩⟩
    have ho : o = 1 / 2 := by simp only at hso; linarith
    rw [ho, sub_self, abs_zero]
    have := abs_nonneg (s - 1 / 2)
    linarith

theorem cramer_sol (c0 s0 o0 c1 s1 o1 : ℚ) (hne : s0 * s1 - o0 * o1 ≠ 0) :
    c0 + s0 * ((o0 * c1 - s1 * c0) / (s0 * s1 - o0 * o1)) +
      o0 * ((o1 * c0 - s0 * c1) / (s0 * s1 - o0 * o1)) = 0 ∧
    c1 + s1 * ((o1 * c0 - s0 * c1) / (s0 * s1 - o0 * o1)) +
      o1 * ((o0 * c1 - s1 * c0) / (s0 * s1 - o0 * o1)) = 0 := by
  have hne' : s1 * s0 - o1 * o0 ≠ 0 := by rwa [mul_comm s1, mul_comm o1]
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem solve_spec {E0 E1 : ℚ → ℚ → ℚ} {P0 Q0 A0 B00 B01 P1 Q1 A1 B10 B11 : ℚ}
    (h0 : RowData P0 Q0 A0 B00 B01) (h1 : RowData P1 Q1 A1 B11 B10)
    (hE0 : ∀ u0 u1, E0 u0 u1 = P0 * (2 * u1 - 1) + Q0 * (A0 + B00 * u0 + B01 * u1))
    (hE1 : ∀ u0 u1, E1 u0 u1 = P1 * (2 * u0 - 1) + Q1 * (A1 + B10 * u0 + B11 * u1)) :
    let z := cramerQ (rowQ 0 (E0 0 0) (E0 1 0) (E0 0 1)) (rowQ 1 (E1 0 0) (E1 1 0) (E1 0 1))
    (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1) ∧ E0 z.1 z.2 = 0 ∧ E1 z.1 z.2 = 0 := by
  intro z
  -- row 0 in own coordinates (s, o) = (u0, u1)
  have g0 := genRow_spec (F := E0) h0 hE0
  -- row 1 in own coordinates (s, o) = (u1, u0)
  have g1 := genRow_spec (F := fun s o => E1 o s) h1 (fun s o => by rw [hE1]; ring)
  have hr0 : rowQ 0 (E0 0 0) (E0 1 0) (E0 0 1) = genRow (E0 0 0) (E0 1 0) (E0 0 1) := by
    simp only [rowQ, genRow, if_true]
  have hr1 : rowQ 1 (E1 0 0) (E1 1 0) (E1 0 1) =
      ((genRow (E1 0 0) (E1 0 1) (E1 1 0)).1, (genRow (E1 0 0) (E1 0 1) (E1 1 0)).2.2,
        (genRow (E1 0 0) (E1 0 1) (E1 1 0)).2.1) := by
    simp only [rowQ, genRow, one_ne_zero, if_false]
    by_cases hc : E1 0 0 = 0 ∧ E1 1 0 - E1 0 0 = 0 ∧ E1 0 1 - E1 0 0 = 0
    · rw [if_pos hc, if_pos ⟨hc.1, hc.2.2, hc.2.1⟩]
    · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.2, h.2.1⟩)]
  set r0 := genRow (E0 0 0) (E0 1 0) (E0 0 1) with hr0def
  set r1 := genRow (E1 0 0) (E1 0 1) (E1 1 0) with hr1def
  obtain ⟨a0lt, k0⟩ := g0
  obtain ⟨a1lt, k1⟩ := g1
  have hdet : r0.2.1 * r1.2.1 - r0.2.2 * r1.2.2 < 0 := by
    have hm : |r0.2.1| * |r1.2.1| < r0.2.2 * r1.2.2 :=
      mul_lt_mul'' a0lt a1lt (abs_nonneg _) (abs_nonneg _)
    have : r0.2.1 * r1.2.1 ≤ |r0.2.1| * |r1.2.1| := by
      rw [← abs_mul]; exact le_abs_self _
    linarith
  have hz : z = ((r0.2.2 * r1.1 - r1.2.1 * r0.1) / (r0.2.1 * r1.2.1 - r0.2.2 * r1.2.2),
      (r1.2.2 * r0.1 - r0.2.1 * r1.1) / (r0.2.1 * r1.2.1 - r0.2.2 * r1.2.2)) := by
    simp only [z, hr0, hr1, cramerQ]
  have hne : r0.2.1 * r1.2.1 - r0.2.2 * r1.2.2 ≠ 0 := hdet.ne
  have hcs := cramer_sol r0.1 r0.2.1 r0.2.2 r1.1 r1.2.1 r1.2.2 hne
  have eq0 : r0.1 + r0.2.1 * z.1 + r0.2.2 * z.2 = 0 := by rw [hz]; exact hcs.1
  have eq1 : r1.1 + r1.2.1 * z.2 + r1.2.2 * z.1 = 0 := by rw [hz]; exact hcs.2
  obtain ⟨f0, b0⟩ := k0 z.1 z.2 eq0
  obtain ⟨f1, b1⟩ := k1 z.2 z.1 eq1
  have hsum : |z.1 - 1 / 2| + |z.2 - 1 / 2| ≤ 1 := by linarith
  have hd1 : |z.1 - 1 / 2| ≤ 1 / 2 := by
    have := abs_nonneg (z.2 - 1 / 2)
    linarith
  have hd2 : |z.2 - 1 / 2| ≤ 1 / 2 := by
    have := abs_nonneg (z.1 - 1 / 2)
    linarith
  obtain ⟨l1, u1⟩ := abs_le.mp hd1
  obtain ⟨l2, u2⟩ := abs_le.mp hd2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, f0, f1⟩

/-! ## §6  Two-player bookkeeping -/

theorem other_ne (G : Game) (i : G.Player) : other G i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  have hk := G.two_le_k
  have hi := i.isLt
  change (i.val + 1) % G.k = i.val at h'
  by_cases hlt : i.val + 1 < G.k
  · rw [Nat.mod_eq_of_lt hlt] at h'
    omega
  · have : i.val + 1 = G.k := by omega
    rw [this, Nat.mod_self] at h'
    omega

theorem other_val {G : Game} (hk : G.k = 2) (i : G.Player) : (other G i).val = (i.val + 1) % 2 := by
  change (i.val + 1) % G.k = _
  exact congrArg ((i.val + 1) % ·) hk

theorem eq_other {G : Game} (hk : G.k = 2) {i j : G.Player} (h : j ≠ i) : j = other G i := by
  apply Fin.ext
  rw [other_val hk]
  have hi := i.isLt
  have hj := j.isLt
  have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
  omega

def oppO (G : Game) (i : G.Player) : G.Opp i := ⟨other G i, other_ne G i⟩

@[reducible] def oppUnique {G : Game} (hk : G.k = 2) (i : G.Player) : Unique (G.Opp i) where
  default := oppO G i
  uniq := fun j => Subtype.ext (eq_other hk j.2)

theorem opp_eq_iff {G : Game} (hk : G.k = 2) {i : G.Player} (b b' : G.OppAction i) :
    b = b' ↔ (b (oppO G i)).val = (b' (oppO G i)).val := by
  constructor
  · intro h; rw [h]
  · intro h
    funext j
    have hj : j = oppO G i := Subtype.ext (eq_other hk j.2)
    subst hj
    exact Fin.ext h

theorem copyOut_val (G : Game) (i : G.Player) (a : ℕ) :
    (copyOut G i a (oppO G i)).val = a % G.nA (other G i) := by
  simp only [copyOut, Game.decodeOpp, Game.decodeAct, oppO, nth, listOf, Denumerable.ofNat_encode]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem copyOut0 (G : Game) (i : G.Player) : (copyOut G i 0 (oppO G i)).val = 0 := by
  rw [copyOut_val, Nat.zero_mod]

theorem copyOut1 (G : Game) (i : G.Player) : (copyOut G i 1 (oppO G i)).val = 1 := by
  rw [copyOut_val, Nat.mod_eq_of_lt]
  have := G.two_le_nA (other G i)
  omega

theorem copyOut01_ne (G : Game) (i : G.Player) : copyOut G i 0 ≠ copyOut G i 1 := by
  intro h
  have := congrArg (fun b => (b (oppO G i)).val) h
  simp only [copyOut0, copyOut1] at this
  exact absurd this (by norm_num)

def P0 (G : Game) : G.Player := ⟨0, by have := G.two_le_k; omega⟩
def P1 (G : Game) : G.Player := ⟨1, by have := G.two_le_k; omega⟩

theorem player_cases {G : Game} (hk : G.k = 2) (j : G.Player) : j = P0 G ∨ j = P1 G := by
  have := j.isLt
  rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h
  · left; exact Fin.ext h
  · right; exact Fin.ext h

theorem sum_players {G : Game} (hk : G.k = 2) (f : G.Player → ℚ) :
    ∑ j, f j = f (P0 G) + f (P1 G) := by
  have hne : P0 G ≠ P1 G := fun h => by
    have := congrArg Fin.val h
    simp [P0, P1] at this
  have huniv : (Finset.univ : Finset G.Player) = {P0 G, P1 G} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact player_cases hk j
  rw [huniv, Finset.sum_pair hne]

theorem other_P0 {G : Game} (hk : G.k = 2) : other G (P0 G) = P1 G :=
  Fin.ext (by rw [other_val hk]; simp [P0, P1])

theorem other_P1 {G : Game} (hk : G.k = 2) : other G (P1 G) = P0 G :=
  Fin.ext (by rw [other_val hk]; simp [P0, P1])

/-! ## §7  Facts about the members of the registered family -/

section Family

variable {p : ℕ → ℕ}

theorem fam_unfold (hp : p ∈ L.Fam θ) :
    (decodeInstance p).Valid ∧ gameOK (decodeInstance p).G ∧
    weightOK (decodeInstance p).G (decodeInstance p).w ∧
    ∀ (i : (decodeInstance p).G.Player) (n : ℕ), (decodeInstance p).w i (n + 2) ≠ 0 →
      ∀ h, treeOK θ (decodeInstance p).G i n h ((decodeInstance p).tree i n h) := hp

theorem fam_k (hp : p ∈ L.Fam θ) : (decodeInstance p).G.k = 2 := (fam_unfold hp).2.1.1

theorem fam_valid (hp : p ∈ L.Fam θ) : (decodeInstance p).Valid := (fam_unfold hp).1

theorem fam_w3 (hp : p ∈ L.Fam θ) (i : (decodeInstance p).G.Player) (t : ℕ) (ht : 3 ≤ t) :
    (decodeInstance p).w i t = 0 := (fam_unfold hp).2.2.1 i t ht

theorem fam_w2 (hp : p ∈ L.Fam θ) (i : (decodeInstance p).G.Player) :
    (1 : ℚ) / 16 ≤ (decodeInstance p).w i 2 := by
  have h := (fam_valid hp).floor_rest i
  rw [tsum_eq_single 0] at h
  · have h' : (1 : ℝ) / 16 ≤ ((decodeInstance p).w i 2 : ℝ) := by simpa using h
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact h'
  · intro t ht
    rw [fam_w3 hp i (t + 2) (by omega), Rat.cast_zero]

theorem fam_near (hp : p ∈ L.Fam θ) (i : (decodeInstance p).G.Player)
    (h : (decodeInstance p).G.History) :
    ∃ (β : ℚ) (hβ : 0 ≤ β ∧ β ≤ 1) (S : DTree (decodeInstance p).G i),
      (decodeInstance p).tree i 0 h = DTree.coin β hβ (copyTree (decodeInstance p).G i h) S ∧
      8 * β ≤ 2 ∧ S.Local 0 h ∧ curDepth h S ≤ 1 := by
  have hw : (decodeInstance p).w i (0 + 2) ≠ 0 := by
    have := fam_w2 hp i
    intro e
    rw [show (0 + 2 : ℕ) = 2 from rfl] at e
    rw [e] at this
    norm_num at this
  rcases (fam_unfold hp).2.2.2 i 0 hw h with hn | ⟨q, hq, t', F, _, _, hq0, hq64⟩
  · obtain ⟨β, hβ, S, heq, h8, hloc, hcur⟩ := hn
    exact ⟨β, hβ, S, heq, by exact_mod_cast h8, hloc, hcur⟩
  · exfalso
    simp [θ] at hq64
    linarith

theorem fam_local (hp : p ∈ L.Fam θ) (i : (decodeInstance p).G.Player)
    (h : (decodeInstance p).G.History) : ((decodeInstance p).tree i 0 h).Local 0 h := by
  obtain ⟨β, hβ, S, heq, _, hloc, _⟩ := fam_near hp i h
  rw [heq]
  exact ⟨⟨Or.inl (List.prefix_refl h), fun _ => trivial⟩, hloc⟩

end Family

/-! ## §8  The code evaluates the semantics -/

open P4.Representations.Proof (nth_div_lt nth_lt_of_pos list_decode)

theorem nth_le_self (m a : ℕ) : nth m a ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have hz : listOf 0 = [] := list_decode []
    simp [nth, hz]
  · exact (nth_lt_of_pos h a).le

theorem getD_map_range {α : Type} (F : ℕ → α) {C c : ℕ} (hc : c ≤ C) (d : α) :
    ((List.range (C + 1)).map F).getD c d = F c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

@[simp] theorem val_coreR (v : R) (b : ℕ) {n : ℕ} (a : Fin n) (hb : a.val = b) :
    val (coreR v b) = coreQ (val v) a := by
  subst hb
  unfold coreR coreQ
  split_ifs <;> simp

theorem comp_mod (j : ℕ) (v : R × R) : comp (j % 2) v = comp j v := by
  simp [comp]

theorem decodeOpp_oppO (G : Game) (i : G.Player) (m : ℕ) :
    (G.decodeOpp i m (oppO G i)).val = nth m (other G i).val % G.nA (other G i) := rfl

theorem level_val {G : Game} (hk : G.k = 2) (i : G.Player) (Λ : List (R × R))
    (b : G.OppAction i) (C : ℕ) :
    ∀ f c, c ≤ C →
      val (((levelStep (((other G i).val, G.nA (other G i), (b (oppO G i)).val), Λ) C)^[f]
        (level0 (((other G i).val, G.nA (other G i), (b (oppO G i)).val), Λ) C)).getD c rz) =
      evalQ (fun j g => val (comp j.val (Λ.getD g.length (rz, rz)))) (G.decodeTreeFuel i f c) b := by
  set T : TCtx := (((other G i).val, G.nA (other G i), (b (oppO G i)).val), Λ) with hT
  have hleaf : ∀ m, val (leafV T.1 m) =
      evalQ (fun j g => val (comp j.val (Λ.getD g.length (rz, rz))))
        (DTree.leaf (G.decodeOpp i m) : DTree G i) b := by
    intro m
    simp only [leafV, evalQ, hT]
    by_cases h : b = G.decodeOpp i m
    · rw [if_pos h]
      have h' := (opp_eq_iff hk _ _).mp h
      rw [decodeOpp_oppO] at h'
      rw [if_pos h'.symm, val_ro]
    · rw [if_neg h]
      have h' : ¬ (nth m (other G i).val % G.nA (other G i) = (b (oppO G i)).val) := fun e =>
        h ((opp_eq_iff hk _ _).mpr (by rw [decodeOpp_oppO]; exact e.symm))
      rw [if_neg h', val_rz]
  intro f
  induction f with
  | zero =>
    intro c hc
    simp only [Function.iterate_zero, id, level0]
    rw [getD_map_range _ hc]
    exact hleaf c
  | succ f ih =>
    intro c hc
    rw [Function.iterate_succ_apply']
    simp only [levelStep]
    rw [getD_map_range _ hc]
    unfold stepT
    simp only [Game.decodeTreeFuel]
    by_cases h0 : c % 3 = 0
    · rw [if_pos h0, if_pos h0]
      exact hleaf (c / 3)
    · have hcpos : 0 < c := by omega
      rw [if_neg h0, if_neg h0]
      by_cases h1 : c % 3 = 1
      · rw [if_pos h1, if_pos h1]
        have hlo : nth (c / 3) 1 ≤ C := (nth_div_lt hcpos 1).le.trans hc
        have hhi : nth (c / 3) 2 ≤ C := (nth_div_lt hcpos 2).le.trans hc
        simp only [evalQ, val_radd, val_rmul, val_rsub, val_ro, val_rclamp, val_rdec,
          ih _ hlo, ih _ hhi]
      · rw [if_neg h1, if_neg h1]
        have hks : nth (c / 3) 2 < c := nth_div_lt hcpos 2
        have hk0 : nth (nth (c / 3) 2) 0 ≤ C := (nth_le_self _ _).trans (hks.le.trans hc)
        have hk1 : nth (nth (c / 3) 2) 1 ≤ C := (nth_le_self _ _).trans (hks.le.trans hc)
        simp only [evalQ]
        rw [sum_coreQ (G.two_le_nA _)]
        simp only [val_radd, val_rmul, val_rsub, val_ro, ih _ hk0, ih _ hk1, lookV]
        have hj : ((G.decodePlayer (nth (c / 3) 0)).val) = nth (c / 3) 0 % 2 := by
          change nth (c / 3) 0 % G.k = _
          exact congrArg (nth (c / 3) 0 % ·) hk
        have hlen : (G.decodeHist (nth (c / 3) 1)).length = (listOf (nth (c / 3) 1)).length := by
          simp [Game.decodeHist]
        rw [hj, hlen, comp_mod]

theorem treeVal_val {G : Game} (hk : G.k = 2) (i : G.Player) (Λ : List (R × R))
    (b : G.OppAction i) (C : ℕ) :
    val (treeVal (((other G i).val, G.nA (other G i), (b (oppO G i)).val), Λ) C) =
      evalQ (fun j g => val (comp j.val (Λ.getD g.length (rz, rz)))) (G.decodeTree i C) b :=
  level_val hk i Λ b C C C le_rfl

/-! ### The prefix table -/

theorem tableN_succ (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) (N : ℕ) :
    tableN scal its (N + 1) =
      tableN scal its N ++ [solveAt scal (its.take (N + 1)) (tableN scal its N)] := by
  simp only [tableN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem tableN_length (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) (N : ℕ) :
    (tableN scal its N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [tableN_succ, List.length_append, ih, List.length_singleton]

theorem tableN_take (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) {N M : ℕ} (h : N ≤ M) :
    tableN scal (its.take M) N = tableN scal its N := by
  induction N with
  | zero => simp only [tableN, List.range_zero, List.foldl_nil]
  | succ N ih =>
    rw [tableN_succ, tableN_succ, ih (by omega), List.take_take, Nat.min_eq_left h]

theorem tableN_getD (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) {s N : ℕ} (hs : s < N)
    (d : R × R) :
    (tableN scal its N).getD s d = solveAt scal (its.take (s + 1)) (tableN scal its s) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [tableN_succ]
    rcases (show s < N ∨ s = N by omega) with h | h
    · rw [List.getD_append _ _ _ _ (by rw [tableN_length]; exact h), ih h]
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [tableN_length]), tableN_length, Nat.sub_self]
      rfl

theorem solveAt_mem (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) (tbl : List (R × R)) :
    (0 ≤ val (solveAt scal its tbl).1 ∧ val (solveAt scal its tbl).1 ≤ 1) ∧
    (0 ≤ val (solveAt scal its tbl).2 ∧ val (solveAt scal its tbl).2 ≤ 1) := by
  have e : solveAt scal its tbl =
      (rclamp (solveRaw scal its tbl).1, rclamp (solveRaw scal its tbl).2) := rfl
  simp only [e]
  exact ⟨val_rclamp_mem (solveRaw scal its tbl).1, val_rclamp_mem (solveRaw scal its tbl).2⟩

theorem tableN_getD_mem (scal : List ℕ) (its : List (ℕ × ℕ × ℕ)) (N s : ℕ) :
    (0 ≤ val ((tableN scal its N).getD s (rz, rz)).1 ∧
      val ((tableN scal its N).getD s (rz, rz)).1 ≤ 1) ∧
    (0 ≤ val ((tableN scal its N).getD s (rz, rz)).2 ∧
      val ((tableN scal its N).getD s (rz, rz)).2 ≤ 1) := by
  by_cases hs : s < N
  · rw [tableN_getD _ _ hs]
    exact solveAt_mem _ _ _
  · rw [List.getD_eq_default _ _ (by rw [tableN_length]; omega)]
    simp

theorem itsOf_length (p : ℕ → ℕ) (cur : List ℕ) : (itsOf p cur).length = cur.length + 1 := by
  simp [itsOf]

theorem itsOf_take (p : ℕ → ℕ) (cur : List ℕ) {s : ℕ} (hs : s ≤ cur.length) :
    itsOf p (cur.take s) = (itsOf p cur).take (s + 1) := by
  unfold itsOf
  rw [← List.map_take, List.take_range, List.length_take, Nat.min_eq_left hs,
    Nat.min_eq_left (by omega)]
  apply List.map_congr_left
  intro s' hs'
  rw [List.mem_range] at hs'
  have h1 : (cur.take s).take s' = cur.take s' := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : s' ≠ 0 → (cur.take s).getD (s' - 1) 0 = cur.getD (s' - 1) 0 := by
    intro hne
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  by_cases h0 : s' = 0
  · simp [h0]
  · rw [h1, h2 h0]

theorem solOf_eq (p : ℕ → ℕ) (cur : List ℕ) :
    solOf p cur = solveAt (scalOf p) (itsOf p cur) (tableN (scalOf p) (itsOf p cur) cur.length) := by
  unfold solOf
  rw [tableN_getD _ _ (Nat.lt_succ_self _), List.take_of_length_le (by rw [itsOf_length])]

theorem table_consistent (p : ℕ → ℕ) (cur : List ℕ) {s : ℕ} (hs : s < cur.length) (d : R × R) :
    (tableN (scalOf p) (itsOf p cur) cur.length).getD s d = solOf p (cur.take s) := by
  rw [tableN_getD _ _ hs, solOf_eq, itsOf_take p cur hs.le, List.length_take,
    Nat.min_eq_left hs.le, tableN_take _ _ (Nat.le_succ s)]

theorem solOf_mem (p : ℕ → ℕ) (cur : List ℕ) :
    (0 ≤ val (solOf p cur).1 ∧ val (solOf p cur).1 ≤ 1) ∧
    (0 ≤ val (solOf p cur).2 ∧ val (solOf p cur).2 ≤ 1) := by
  rw [solOf_eq]; exact solveAt_mem _ _ _

/-! ### Semantic objects of an instance name -/

section Bridge

variable (p : ℕ → ℕ)

/-- The algorithm's table: probability of action `0` of player `j` at `g`. -/
def lkG : (decodeInstance p).G.Player → (decodeInstance p).G.History → ℚ :=
  fun j g => val (comp j.val (solOf p (g.map codeJoint)))

theorem lkG_mem (j : (decodeInstance p).G.Player) (g : (decodeInstance p).G.History) :
    0 ≤ lkG p j g ∧ lkG p j g ≤ 1 := by
  unfold lkG comp
  have := solOf_mem p (g.map codeJoint)
  split_ifs
  · exact this.1
  · exact this.2

/-- The profile computed by the algorithm. -/
def xP : Profile (decodeInstance p).G := profOf (lkG p)

theorem clamp_lkG : (fun j g => clamp01 (lkG p j g)) = lkG p := by
  funext j g
  exact clamp01_of_mem (lkG_mem p j g).1 (lkG_mem p j g).2

/-- Rational kernels of the types `0, 1, 2` under a table. -/
def kerQ (lk : (decodeInstance p).G.Player → (decodeInstance p).G.History → ℚ)
    (i : (decodeInstance p).G.Player) (t : ℕ) (h' : (decodeInstance p).G.History)
    (b : (decodeInstance p).G.OppAction i) : ℚ :=
  if t = 0 then coreQ (lk (other _ i) h') (b (oppO _ i))
  else if t = 1 then (((decodeInstance p).G.nA (other _ i) : ℚ))⁻¹
  else evalQ lk ((decodeInstance p).tree i 0 h') b

def likQ (lk : (decodeInstance p).G.Player → (decodeInstance p).G.History → ℚ)
    (i : (decodeInstance p).G.Player) (t : ℕ) (h : (decodeInstance p).G.History) : ℚ :=
  ∏ s ∈ Finset.range h.length, kerQ p lk i t (h.take s)
    ((decodeInstance p).G.opp i (h.getD s ((decodeInstance p).G.decodeJoint 0)))

/-- `∑_{t<3} w_t L_t (K_t(0) - K_t(1))` for player `i` at `h`, with values `u` at `h`. -/
def Esem (i : (decodeInstance p).G.Player) (h : (decodeInstance p).G.History)
    (u : (decodeInstance p).G.Player → ℚ) : ℚ :=
  ∑ t ∈ Finset.range 3, (decodeInstance p).w i t * likQ p (lkG p) i t h *
    (kerQ p (lkz (lkG p) h u) i t h (copyOut _ i 0) - kerQ p (lkz (lkG p) h u) i t h (copyOut _ i 1))

theorem scal_nA (j : ℕ) (hj : j < 2) : (scalOf p).getD j 0 = p (Nat.pair 1 j) + 2 := by
  interval_cases j <;> rfl

theorem scal_w (i t : ℕ) (hi : i < 2) (ht : t < 3) :
    (scalOf p).getD (2 + 3 * i + t) 0 = p (Nat.pair 4 (Nat.pair i t)) := by
  interval_cases i <;> interval_cases t <;> rfl

theorem itm_itsOf (cur : List ℕ) {s : ℕ} (hs : s ≤ cur.length) :
    itm (itsOf p cur) s = (if s = 0 then 0 else cur.getD (s - 1) 0, p (tci 0 (cur.take s)),
      p (tci 1 (cur.take s))) := by
  unfold itm itsOf
  rw [getD_map_range _ hs]

theorem nth_codeJoint {G : Game} (a : G.JointAction) (j : G.Player) :
    nth (codeJoint a) j.val = (a j).val := by
  unfold codeJoint
  rw [← P4.Representations.Proof.listCode, P4.Representations.Proof.nth_encode,
    List.getD_eq_getElem _ _ (by simp)]
  simp

theorem prod_opp {G : Game} (hk : G.k = 2) (i : G.Player) {M : Type} [CommMonoid M]
    (f : G.Opp i → M) : ∏ j, f j = f (oppO G i) :=
  Fintype.prod_eq_single (oppO G i) (fun j hj => absurd (Subtype.ext (eq_other hk j.2)) hj)

theorem kernel_xP (hk : (decodeInstance p).G.k = 2) (i : (decodeInstance p).G.Player) (t : ℕ)
    (ht : t ≤ 2) (h' : (decodeInstance p).G.History) (b : (decodeInstance p).G.OppAction i) :
    (decodeInstance p).kernel (xP p) i t h' b = ((kerQ p (lkG p) i t h' b : ℚ) : ℝ) := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · have e : (decodeInstance p).kernel (xP p) i 0 h' b =
        ∏ j : (decodeInstance p).G.Opp i, ((xP p) j.1).prob h' (b j) := rfl
    have e2 : kerQ p (lkG p) i 0 h' b = coreQ (lkG p (other _ i) h') (b (oppO _ i)) := by
      simp [kerQ]
    rw [e, prod_opp hk, e2]
    show ((coreQ (clamp01 (lkG p (other _ i) h')) (b (oppO _ i)) : ℚ) : ℝ) = _
    rw [clamp01_of_mem (lkG_mem p _ _).1 (lkG_mem p _ _).2]
  · have e : (decodeInstance p).kernel (xP p) i 1 h' b =
        (Fintype.card ((decodeInstance p).G.OppAction i) : ℝ)⁻¹ := rfl
    have e2 : kerQ p (lkG p) i 1 h' b = (((decodeInstance p).G.nA (other _ i) : ℚ))⁻¹ := by
      simp [kerQ]
    rw [e, e2, Fintype.card_pi, prod_opp hk, Fintype.card_fin]
    push_cast
    rfl
  · have e : (decodeInstance p).kernel (xP p) i 2 h' b =
        ((decodeInstance p).tree i 0 h').eval (profOf (lkG p)) b := rfl
    have e2 : kerQ p (lkG p) i 2 h' b = evalQ (lkG p) ((decodeInstance p).tree i 0 h') b := by
      simp [kerQ]
    rw [e, e2, eval_profOf, clamp_lkG]

theorem lik_xP (hk : (decodeInstance p).G.k = 2) (i : (decodeInstance p).G.Player) (t : ℕ)
    (ht : t ≤ 2) (h : (decodeInstance p).G.History) :
    (decodeInstance p).lik (xP p) i t h = ((likQ p (lkG p) i t h : ℚ) : ℝ) := by
  unfold Instance.lik likQ
  rw [Rat.cast_prod]
  rw [← Fin.prod_univ_eq_prod_range (fun s => ((kerQ p (lkG p) i t (h.take s)
    ((decodeInstance p).G.opp i (h.getD s ((decodeInstance p).G.decodeJoint 0))) : ℚ) : ℝ))]
  apply Finset.prod_congr rfl
  intro s _
  rw [kernel_xP p hk i t ht]
  congr 3
  rw [List.getD_eq_getElem _ _ s.isLt]
  rfl

end Bridge

/-! ### The code computes the semantic objects on the family -/

section CodeBridge

variable {p : ℕ → ℕ}

/-- The values `u` encoded by a pair of triples. -/
def uz {G : Game} (z : R × R) : G.Player → ℚ := fun j => val (comp j.val z)

theorem look_agree (h : (decodeInstance p).G.History) (z : R × R)
    (j : (decodeInstance p).G.Player) (g : (decodeInstance p).G.History) (hg : g <+: h) :
    val (comp j.val ((tableN (scalOf p) (itsOf p (h.map codeJoint)) h.length ++ [z]).getD
      g.length (rz, rz))) = lkz (lkG p) h (uz z) j g := by
  have hlen : (tableN (scalOf p) (itsOf p (h.map codeJoint)) h.length).length = h.length :=
    tableN_length _ _ _
  by_cases hgl : g.length < h.length
  · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hgl)]
    have hcl : (h.map codeJoint).length = h.length := List.length_map _
    have := table_consistent p (h.map codeJoint) (s := g.length) (by rw [hcl]; exact hgl) (rz, rz)
    rw [hcl] at this
    rw [this]
    have hg' : g = h.take g.length := List.prefix_iff_eq_take.mp hg
    have hne : g ≠ h := fun e => by rw [e] at hgl; exact lt_irrefl _ hgl
    simp only [lkz, hne, if_false, lkG]
    rw [← List.map_take, ← hg']
  · have heq : g = h := hg.eq_of_length (by have := hg.length_le; omega)
    rw [heq, List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]
    simp [lkz, uz]

theorem tcode_its (hk : (decodeInstance p).G.k = 2) (h : (decodeInstance p).G.History)
    (i : (decodeInstance p).G.Player) {s : ℕ} (hs : s ≤ h.length) :
    tcode (itsOf p (h.map codeJoint)) i.val s = p (tci i.val ((h.map codeJoint).take s)) := by
  unfold tcode
  rw [itm_itsOf p _ (by simp; omega)]
  have hi := i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with e | e <;> simp [e]

theorem tree_tcode (hk : (decodeInstance p).G.k = 2) (h : (decodeInstance p).G.History)
    (i : (decodeInstance p).G.Player) {s : ℕ} (hs : s ≤ h.length) :
    (decodeInstance p).G.decodeTree i (tcode (itsOf p (h.map codeJoint)) i.val s) =
      (decodeInstance p).tree i 0 (h.take s) := by
  rw [tcode_its hk h i hs]
  change _ = (gameOf p).decodeTree i (p (Nat.pair 6 (Nat.pair i (Nat.pair 0
    (Encodable.encode ((h.take s).map codeJoint))))))
  rw [List.map_take]
  rfl

theorem ctxK_eq (hk : (decodeInstance p).G.k = 2) (i : (decodeInstance p).G.Player)
    (Λ : List (R × R)) :
    ctxK (scalOf p) Λ i.val =
      (((other _ i).val, (decodeInstance p).G.nA (other _ i)), Λ) := by
  unfold ctxK
  rw [← other_val hk, scal_nA p _ (by have := (other _ i).isLt; omega)]
  rfl

theorem ker_code (hp : p ∈ L.Fam θ) (h : (decodeInstance p).G.History) (z : R × R)
    (i : (decodeInstance p).G.Player) (t : ℕ) (ht : t ≤ 2) {s : ℕ} (hs : s ≤ h.length)
    (b : (decodeInstance p).G.OppAction i) :
    val (kerR (ctxK (scalOf p) (tableN (scalOf p) (itsOf p (h.map codeJoint)) h.length ++ [z])
      i.val) (tcode (itsOf p (h.map codeJoint)) i.val s, s, t, (b (oppO _ i)).val)) =
      kerQ p (lkz (lkG p) h (uz z)) i t (h.take s) b := by
  have hk := fam_k hp
  rw [ctxK_eq hk]
  have hslen : (h.take s).length = s := by simp; omega
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · simp only [kerR, if_true, kerQ]
    rw [val_coreR _ _ (b (oppO _ i)) rfl]
    congr 1
    have := look_agree h z (other _ i) (h.take s) (List.take_prefix s h)
    rw [hslen] at this
    exact this
  · simp only [kerR, one_ne_zero, if_false, if_true, kerQ, val_rinv, val_rnat]
  · simp only [kerR, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, kerQ]
    rw [treeVal_val hk, tree_tcode hk h i hs]
    apply evalQ_congr _ _ (fam_local hp i (h.take s))
    intro j g hg
    exact look_agree h z j g (hg.trans (List.take_prefix s h))

theorem kerQ_prefix (hp : p ∈ L.Fam θ) (h : (decodeInstance p).G.History)
    (u : (decodeInstance p).G.Player → ℚ) (i : (decodeInstance p).G.Player) (t : ℕ)
    {s : ℕ} (hs : s < h.length) (b : (decodeInstance p).G.OppAction i) :
    kerQ p (lkz (lkG p) h u) i t (h.take s) b = kerQ p (lkG p) i t (h.take s) b := by
  have hne : ∀ g : (decodeInstance p).G.History, g <+: h.take s → g ≠ h := by
    intro g hg e
    have := hg.length_le
    rw [e, List.length_take] at this
    omega
  unfold kerQ
  split_ifs
  · simp [lkz, hne _ (List.prefix_refl _)]
  · rfl
  · apply evalQ_congr _ _ (fam_local hp i (h.take s))
    intro j g hg
    simp [lkz, hne g hg]

theorem val_foldl_rmul (F : ℕ → R) (n : ℕ) :
    val ((List.range n).foldl (fun acc s => rmul acc (F s)) ro) = ∏ s ∈ Finset.range n, val (F s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, val_rmul, ih,
      Finset.prod_range_succ]

theorem obs_its (hk : (decodeInstance p).G.k = 2) (h : (decodeInstance p).G.History)
    (i : (decodeInstance p).G.Player) {s : ℕ} (hs : s < h.length) :
    obs (itsOf p (h.map codeJoint)) (other _ i).val ((decodeInstance p).G.nA (other _ i)) s =
      (((decodeInstance p).G.opp i (h.getD s ((decodeInstance p).G.decodeJoint 0)))
        (oppO _ i)).val := by
  unfold obs
  rw [itm_itsOf p _ (by simp; omega)]
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  have hc : (h.map codeJoint).getD s 0 = codeJoint (h.getD s ((decodeInstance p).G.decodeJoint 0)) := by
    rw [List.getD_eq_getElem _ _ (by simp; exact hs), List.getD_eq_getElem _ _ hs]
    simp
  rw [hc, nth_codeJoint, Nat.mod_eq_of_lt (Fin.isLt _)]
  rfl

theorem likR_code (hp : p ∈ L.Fam θ) (h : (decodeInstance p).G.History) (z : R × R)
    (i : (decodeInstance p).G.Player) (t : ℕ) (ht : t ≤ 2) :
    val (likR (ctxK (scalOf p) (tableN (scalOf p) (itsOf p (h.map codeJoint)) h.length ++ [z])
      i.val) (itsOf p (h.map codeJoint)) i.val t) = likQ p (lkG p) i t h := by
  have hk := fam_k hp
  have hlen : (itsOf p (h.map codeJoint)).length - 1 = h.length := by
    rw [itsOf_length]; simp
  unfold likR
  rw [hlen, val_foldl_rmul]
  unfold likQ
  apply Finset.prod_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  rw [ctxK_eq hk]
  simp only
  rw [obs_its hk h i hs, ← ctxK_eq hk, ker_code hp h z i t ht hs.le, kerQ_prefix hp h _ i t hs]

theorem Ecode_code (hp : p ∈ L.Fam θ) (h : (decodeInstance p).G.History) (z : R × R)
    (i : (decodeInstance p).G.Player) :
    val (Ecode (scalOf p) (itsOf p (h.map codeJoint))
      (tableN (scalOf p) (itsOf p (h.map codeJoint)) h.length ++ [z]) i.val) =
      Esem p i h (uz z) := by
  have hk := fam_k hp
  have hlen : (itsOf p (h.map codeJoint)).length - 1 = h.length := by
    rw [itsOf_length]; simp
  have hterm : ∀ t, t ≤ 2 → val (termE (scalOf p) (itsOf p (h.map codeJoint))
      (tableN (scalOf p) (itsOf p (h.map codeJoint)) h.length ++ [z]) i.val t) =
      (decodeInstance p).w i t * likQ p (lkG p) i t h *
        (kerQ p (lkz (lkG p) h (uz z)) i t h (copyOut _ i 0) -
          kerQ p (lkz (lkG p) h (uz z)) i t h (copyOut _ i 1)) := by
    intro t ht
    unfold termE
    rw [hlen, val_rmul, val_rmul, val_rsub, val_rdec,
      scal_w p _ _ (by have := i.isLt; omega) (by omega), likR_code hp h z i t ht]
    have h0 := ker_code hp h z i t ht (le_refl h.length) (copyOut _ i 0)
    have h1 := ker_code hp h z i t ht (le_refl h.length) (copyOut _ i 1)
    rw [copyOut0, List.take_length] at h0
    rw [copyOut1, List.take_length] at h1
    rw [h0, h1]
    rfl
  unfold Ecode Esem
  rw [val_radd, val_radd, hterm 0 (by norm_num), hterm 1 (by norm_num), hterm 2 le_rfl]
  simp [Finset.sum_range_succ]

end CodeBridge

section Balance

variable {p : ℕ → ℕ}

theorem sum_fin_test {n : ℕ} {K : Type*} [Semiring K] (a : Fin n) (F : Fin n → K) :
    (∑ x, F x * (if a.val = x.val then 1 else 0)) = F a := by
  simp only [Fin.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem eval_copy {G : Game} (hk : G.k = 2) (lk : G.Player → G.History → ℚ)
    (i : G.Player) (h : G.History) (b : G.OppAction i) :
    evalQ lk (copyTree G i h) b = coreQ (lk (other G i) h) (b (oppO G i)) := by
  simp only [copyTree, evalQ, opp_eq_iff hk, copyOut_val, Nat.mod_eq_of_lt (Fin.isLt _)]
  exact sum_fin_test (b (oppO G i)) _

theorem likQ_nonneg (hp : p ∈ L.Fam θ) (i : (decodeInstance p).G.Player)
    (t : ℕ) (ht : t ≤ 2) (h : (decodeInstance p).G.History) :
    0 ≤ likQ p (lkG p) i t h := by
  have hk := P4.BayesSpine.main_result.2.2.1
  have hn : 0 ≤ (decodeInstance p).lik (xP p) i t h := by
    unfold Instance.lik
    exact Finset.prod_nonneg (fun _ _ => (hk _ _ _ _ _).1 _)
  rw [lik_xP p (fam_k hp) i t ht] at hn
  exact_mod_cast hn

def twoVals (G : Game) (s o : ℚ) : G.Player → ℚ :=
  fun j => if j.val = 0 then s else o

theorem row_data (hp : p ∈ L.Fam θ) (h : (decodeInstance p).G.History)
    (i : (decodeInstance p).G.Player) :
    ∃ P Q A B C : ℚ, RowData P Q A B C ∧
      ∀ s o : ℚ, Esem p i h (fun j => if j = i then s else o) =
        P * (2 * o - 1) + Q * (A + B * s + C * o) := by
  let G := (decodeInstance p).G
  let I := decodeInstance p
  let b0 := copyOut G i 0
  let b1 := copyOut G i 1
  obtain ⟨β, hβ, S, htree, hβ4, _, hdepth⟩ := fam_near hp i h
  let d (s o : ℚ) :=
    evalQ (lkz (lkG p) h (fun j => if j = i then s else o)) S b0 -
    evalQ (lkz (lkG p) h (fun j => if j = i then s else o)) S b1
  obtain ⟨A0, F0, hf0⟩ := evalQ_affine (lkG p) h S hdepth b0
  obtain ⟨A1, F1, hf1⟩ := evalQ_affine (lkG p) h S hdepth b1
  let A := A0 - A1
  let B := F0 i - F1 i
  let C := F0 (other G i) - F1 (other G i)
  have hd : ∀ s o, d s o = A + B * s + C * o := by
    intro s o
    dsimp only [d, A, B, C]
    rw [hf0, hf1]
    have hs (F : G.Player → ℚ) :
        (∑ j, F j * (if j = i then s else o)) = F i * s + F (other G i) * o := by
      have hu : (Finset.univ : Finset G.Player) = {i, other G i} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases hj : j = i
        · exact Or.inl hj
        · exact Or.inr (eq_other (fam_k hp) hj)
      rw [hu, Finset.sum_pair (Ne.symm (other_ne G i))]
      simp [other_ne]
    rw [hs, hs]
    ring
  have habs : ∀ s o, 0 ≤ s → s ≤ 1 → 0 ≤ o → o ≤ 1 → |d s o| ≤ 1 := by
    intro s o hs hs' ho ho'
    let l := lkz (lkG p) h (fun j => if j = i then s else o)
    have hl : ∀ j g, 0 ≤ l j g ∧ l j g ≤ 1 := by
      intro j g
      dsimp only [l, lkz]
      split_ifs
      · exact ⟨hs, hs'⟩
      · exact ⟨ho, ho'⟩
      · exact lkG_mem _ _ _
    have hb0 := evalQ_bounds l hl S b0 b1
    have hb1 := (evalQ_bounds l hl S b1 b0).1
    have hsum := hb0.2 (copyOut01_ne G i)
    change |evalQ l S b0 - evalQ l S b1| ≤ 1
    exact abs_le.mpr ⟨by linarith [hb0.1], by linarith [hb0.1]⟩
  let U := I.w i 0 * likQ p (lkG p) i 0 h
  let W := I.w i 2 * likQ p (lkG p) i 2 h
  have hU : 0 ≤ U := mul_nonneg ((fam_valid hp).w_nonneg i 0) (likQ_nonneg hp i 0 (by decide) h)
  have hW : 0 ≤ W := mul_nonneg ((fam_valid hp).w_nonneg i 2) (likQ_nonneg hp i 2 le_rfl h)
  refine ⟨U + W * (1 - β), W * β, A, B, C, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact add_nonneg hU (mul_nonneg hW (sub_nonneg.mpr hβ.2))
  · exact mul_nonneg hW hβ.1
  · have := mul_nonneg hW (show 0 ≤ 1 - 4 * β by linarith)
    linarith
  · have e := habs 0 0 (by decide) (by decide) (by decide) (by decide)
    have f := habs 1 0 (by decide) (by decide) (by decide) (by decide)
    rw [hd] at e f
    obtain ⟨e, e'⟩ := abs_le.mp e
    obtain ⟨f, f'⟩ := abs_le.mp f
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have e := habs 0 0 (by decide) (by decide) (by decide) (by decide)
    have f := habs 0 1 (by decide) (by decide) (by decide) (by decide)
    rw [hd] at e f
    obtain ⟨e, e'⟩ := abs_le.mp e
    obtain ⟨f, f'⟩ := abs_le.mp f
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have e := habs (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hd] at e
    convert e using 2 <;> ring
  · intro s o
    unfold Esem
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [kerQ, htree, evalQ, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, if_true, if_false, sub_self, mul_zero, add_zero]
    rw [eval_copy (fam_k hp), eval_copy (fam_k hp)]
    simp only [b0, b1, coreQ, copyOut0, copyOut1, if_true, one_ne_zero, if_false,
      lkz, other_ne, U, W]
    rw [← hd]
    dsimp only [d, b0, b1]
    ring

def mapPair (z : R × R) : ℚ × ℚ := (val z.1, val z.2)
def mapRow (z : R × R × R) : ℚ × ℚ × ℚ := (val z.1, val z.2.1, val z.2.2)

theorem val_rowFix (i : ℕ) (e f g : R) :
    mapRow (rowFix i e f g) = rowQ i (val e) (val f) (val g) := by
  unfold rowFix rowQ
  simp only [← val_rsub, val_eq_zero_iff]
  split_ifs <;> norm_num [mapRow, rhalfNeg, rz, ro, val_rsub, val]

theorem val_cramer (r s : R × R × R) :
    mapPair (cramer r s) = cramerQ (mapRow r) (mapRow s) := by
  simp [mapPair, cramer, detR, cramerQ, mapRow, val_rdiv, val_rsub, val_rmul]

theorem comp_two {j : ℕ} (hj : j < 2) (z : R × R) :
    val (comp j z) = if j = 0 then val z.1 else val z.2 := by
  interval_cases j <;> simp [comp]

theorem uz_eq {G : Game} (hk : G.k = 2) (z : R × R) :
    uz (G := G) z = twoVals G (val z.1) (val z.2) := by
  funext j
  exact comp_two (hk ▸ j.isLt) z

theorem map_solveAt (sc : List ℕ) (its : List (ℕ × ℕ × ℕ)) (tbl : List (R × R))
    (h : let z := mapPair (solveRaw sc its tbl); (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1)) :
    mapPair (solveAt sc its tbl) = mapPair (solveRaw sc its tbl) := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  simp only [mapPair, solveAt, val_rclamp]
  exact Prod.ext (clamp01_of_mem h0 h1) (clamp01_of_mem h2 h3)

theorem balance_sem (hp : p ∈ L.Fam θ) (h : (decodeInstance p).G.History)
    (i : (decodeInstance p).G.Player) : Esem p i h (fun j => lkG p j h) = 0 := by
  let G := (decodeInstance p).G
  let E (i : G.Player) (s o : ℚ) := Esem p i h (twoVals G s o)
  let sc := scalOf p
  let its := itsOf p (h.map codeJoint)
  let tbl := tableN sc its h.length
  have hk := fam_k hp
  have he (z : R × R) (j : G.Player) :
      val (Ecode sc its (tbl ++ [z]) j.val) = E j (val z.1) (val z.2) :=
    (Ecode_code hp h z j).trans (congrArg (Esem p j h) (uz_eq hk z))
  obtain ⟨P, Q, A, B, C, hd, hf⟩ := row_data hp h (P0 G)
  obtain ⟨P', Q', A', B', C', hd', hf'⟩ := row_data hp h (P1 G)
  have e0 s o : E (P0 G) s o = P * (2 * o - 1) + Q * (A + B * s + C * o) := by
    have hfun : twoVals G s o = fun j => if j = P0 G then s else o := by
      funext j
      rcases player_cases hk j with rfl | rfl <;> simp [twoVals, P0, P1, Fin.ext_iff]
    change Esem p (P0 G) h (twoVals G s o) = _
    rw [hfun, hf]
  have e1 s o : E (P1 G) s o = P' * (2 * s - 1) + Q' * (A' + C' * s + B' * o) := by
    have hfun : twoVals G s o = fun j => if j = P1 G then o else s := by
      funext j
      rcases player_cases hk j with rfl | rfl <;> simp [twoVals, P0, P1, Fin.ext_iff]
    change Esem p (P1 G) h (twoVals G s o) = _
    rw [hfun, hf']
    ring
  have spec := solve_spec hd hd' e0 e1
  have raw : mapPair (solveRaw sc its tbl) =
      cramerQ (rowQ 0 (E (P0 G) 0 0) (E (P0 G) 1 0) (E (P0 G) 0 1))
        (rowQ 1 (E (P1 G) 0 0) (E (P1 G) 1 0) (E (P1 G) 0 1)) := by
    unfold solveRaw rowAt
    rw [val_cramer, val_rowFix, val_rowFix]
    rw [← show (P0 G).val = 0 from rfl, ← show (P1 G).val = 1 from rfl]
    simp only [he, val_rz, val_ro]
  rw [← raw] at spec
  have hsol : mapPair (solOf p (h.map codeJoint)) = mapPair (solveRaw sc its tbl) :=
    (congrArg mapPair (solOf_eq p (h.map codeJoint))).trans (by
      simp only [List.length_map]
      exact map_solveAt sc its tbl ⟨spec.1, spec.2.1⟩)
  have hfun : (fun j => lkG p j h) = twoVals G (mapPair (solOf p (h.map codeJoint))).1
      (mapPair (solOf p (h.map codeJoint))).2 :=
    uz_eq hk _
  rw [hfun]
  change E i (mapPair (solOf p (h.map codeJoint))).1 (mapPair (solOf p (h.map codeJoint))).2 = 0
  rw [hsol]
  rcases player_cases hk i with rfl | rfl
  · exact spec.2.2.1
  · exact spec.2.2.2

theorem answer_exact (p : ℕ → ℕ) (i : (decodeInstance p).G.Player)
    (h : (decodeInstance p).G.History) (a : (decodeInstance p).G.Act i) (n : ℕ) :
    ((ratOfNat (answer p (queryCode i h a n)) : ℚ) : ℝ) = (xP p i).prob h a := by
  unfold answer queryCode
  simp only [Nat.unpair_pair, listOf, codeHist, Denumerable.ofNat_encode]
  rw [ratOfNat_renc, val_coreR _ _ a rfl]
  change ((coreQ (lkG p i h) a : ℚ) : ℝ) = (coreQ (clamp01 (lkG p i h)) a : ℝ)
  rw [clamp01_of_mem (lkG_mem _ _ _).1 (lkG_mem _ _ _).2]

end Balance

section Optimality

variable {p : ℕ → ℕ}

def BalancedNumerator (I : Instance) (x : Profile I.G) : Prop :=
  ∀ i h, ∑ t ∈ Finset.range 3, (I.w i t : ℝ) * I.lik x i t h *
    (I.kernel x i t h (copyOut I.G i 0) - I.kernel x i t h (copyOut I.G i 1)) = 0

theorem balanced_numerator (hp : p ∈ L.Fam θ) : BalancedNumerator (decodeInstance p) (xP p) := by
  intro i h
  let I := decodeInstance p
  let b0 := copyOut I.G i 0
  let b1 := copyOut I.G i 1
  have he := balance_sem hp h i
  have hl : lkz (lkG p) h (fun j => lkG p j h) = lkG p := by
    funext j g
    by_cases hg : g = h <;> simp [lkz, hg]
  rw [Esem, hl] at he
  have hc := congrArg (fun r : ℚ => (r : ℝ)) he
  change _ = _ at hc
  push_cast at hc
  show ∑ t ∈ Finset.range 3, (I.w i t : ℝ) * I.lik (xP p) i t h *
      (I.kernel (xP p) i t h b0 - I.kernel (xP p) i t h b1) = 0
  convert hc using 1
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ≤ 2 := by rw [Finset.mem_range] at ht; omega
  rw [lik_xP p (fam_k hp) i t ht', kernel_xP p (fam_k hp) i t ht',
    kernel_xP p (fam_k hp) i t ht']

theorem predictive_balanced (hp : p ∈ L.Fam θ) (i : (decodeInstance p).G.Player)
    (h : (decodeInstance p).G.History) :
    (decodeInstance p).pred (xP p) i h (copyOut _ i 0) =
      (decodeInstance p).pred (xP p) i h (copyOut _ i 1) := by
  let I := decodeInstance p
  let b0 := copyOut I.G i 0
  let b1 := copyOut I.G i 1
  have hs (b : I.G.OppAction i) : I.pred (xP p) i h b =
      ∑ t ∈ Finset.range 3, I.posterior (xP p) i h t * I.kernel (xP p) i t h b := by
    unfold Instance.pred
    exact (hasSum_sum_of_ne_finset_zero (s := Finset.range 3) (fun t ht => by
      unfold Instance.posterior
      rw [fam_w3 hp i t (by simpa using ht)]
      simp)).tsum_eq
  have hz : I.Z (xP p) i h ≠ 0 := by
    have H := P4.BayesSpine.main_result.1 I (fam_valid hp) (xP p) i h
    letI : Nonempty (I.G.OppAction i) := ⟨b0⟩
    have hc : 0 < (Fintype.card (I.G.OppAction i) : ℝ) := by exact_mod_cast Fintype.card_pos
    exact ne_of_gt (lt_of_lt_of_le (by positivity) H)
  have hsum := balanced_numerator hp i h
  change I.pred _ i h b0 = I.pred _ i h b1
  rw [hs, hs, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc
    _ = (∑ t ∈ Finset.range 3, (I.w i t : ℝ) * I.lik (xP p) i t h *
      (I.kernel (xP p) i t h b0 - I.kernel (xP p) i t h b1)) / I.Z (xP p) i h := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro t ht
        unfold Instance.posterior
        ring
    _ = 0 := by rw [hsum, zero_div]

def oppEquiv {G : Game} (hk : G.k = 2) (i : G.Player) : G.OppAction i ≃ G.Act (other G i) where
  toFun b := b (oppO G i)
  invFun a := copyOut G i a.val
  left_inv b := (opp_eq_iff hk _ _).mpr <| by
    exact (copyOut_val G i _).trans (Nat.mod_eq_of_lt (b (oppO G i)).isLt)
  right_inv a := Fin.ext (by rw [copyOut_val, Nat.mod_eq_of_lt a.isLt])

theorem sum_opp_core {G : Game} (hg : gameOK G) (i : G.Player)
    (f : G.OppAction i → ℝ) :
    (∑ b, f b) = f (copyOut G i 0) + f (copyOut G i 1) +
      (if 2 < G.nA (other G i) then f (copyOut G i 2) else 0) := by
  rw [← (oppEquiv hg.1 i).symm.sum_comp f]
  let F (a : ℕ) := f (copyOut G i a)
  change (∑ a : Fin (G.nA (other G i)), F a.val) = F 0 + F 1 +
    (if 2 < G.nA (other G i) then F 2 else 0)
  have hl := G.two_le_nA (other G i)
  have hu := hg.2.1 (other G i)
  generalize G.nA (other G i) = m at hl hu ⊢
  interval_cases m <;> norm_num [Fin.sum_univ_succ, add_assoc]

def aZero (G : Game) (i : G.Player) : G.Act i := ⟨0, by have := G.two_le_nA i; omega⟩

theorem join_own {G : Game} (i : G.Player) (a : G.Act i) (b : G.OppAction i) :
    (G.join i a b i).val = a.val := by simp [Game.join]

theorem join_other {G : Game} (i : G.Player) (a : G.Act i) (m : ℕ)
    (hm : m < G.nA (other G i)) :
    (G.join i a (copyOut G i m) (other G i)).val = m := by
  simp only [Game.join, other_ne, dif_neg]
  exact (copyOut_val G i m).trans (Nat.mod_eq_of_lt hm)

noncomputable def payoffBase (G : Game) (i : G.Player) : ℝ :=
  ((G.u i (G.join i (aZero G i) (copyOut G i 0)) : ℝ) +
    (G.u i (G.join i (aZero G i) (copyOut G i 1)) : ℝ)) / 2

theorem stage_bounds {G : Game} (hg : gameOK G) (i : G.Player)
    (μ : G.OppAction i → ℝ) (hm : ∀ b, 0 ≤ μ b) (hs : ∑ b, μ b = 1)
    (hb : μ (copyOut G i 0) = μ (copyOut G i 1)) (a : G.Act i) :
    let r := ∑ b, μ b * (G.u i (G.join i a b) : ℝ)
    r ≤ payoffBase G i ∧ (a.val ≤ 1 → r = payoffBase G i) := by
  intro r
  let b (m : ℕ) := copyOut G i m
  let w (a : G.Act i) (m : ℕ) : ℝ := G.u i (G.join i a (b m))
  let c := payoffBase G i
  have h0 : 0 < G.nA (other G i) := by have := G.two_le_nA (other G i); omega
  have h1 : 1 < G.nA (other G i) := by have := G.two_le_nA (other G i); omega
  have ha0 : (aZero G i).val = 0 := rfl
  have hj (a : G.Act i) (m : ℕ) (hm : m < G.nA (other G i)) :=
    join_other i a m hm
  obtain ⟨hind, hneutral, hout, hout2⟩ := hg.2.2 i
  have hcore (ha : a.val ≤ 1) : w a 0 + w a 1 = 2 * c := by
    rcases (show a.val = 0 ∨ a.val = 1 by omega) with hz | ho
    · have he : a = aZero G i := Fin.ext hz
      subst a
      change w (aZero G i) 0 + w (aZero G i) 1 =
        2 * ((w (aZero G i) 0 + w (aZero G i) 1) / 2)
      ring
    · have hr := hind (G.join i (aZero G i) (b 0)) (G.join i (aZero G i) (b 1))
          (G.join i a (b 0)) (G.join i a (b 1))
          ((join_own _ _ _).trans ha0) (hj _ 0 h0) ((join_own _ _ _).trans ha0) (hj _ 1 h1)
          ((join_own _ _ _).trans ho) (hj _ 0 h0) ((join_own _ _ _).trans ho) (hj _ 1 h1)
      have hr' : w (aZero G i) 0 + w (aZero G i) 1 = w a 0 + w a 1 := by dsimp only [w]; exact_mod_cast hr
      change w a 0 + w a 1 = 2 * ((w (aZero G i) 0 + w (aZero G i) 1) / 2)
      linarith
  have hneutral' (ha : a.val ≤ 1) (h2 : 2 < G.nA (other G i)) : w a 2 = c := by
    have hr := hneutral (G.join i a (b 2)) (G.join i a (b 0)) (G.join i a (b 1))
      (hj _ 2 h2) (hj _ 0 h0) (hj _ 1 h1) (by rwa [join_own]) (by simp [join_own]) (by simp [join_own])
    have hr' : 2 * w a 2 = w a 0 + w a 1 := by dsimp only [w]; exact_mod_cast hr
    linarith [hcore ha]
  have hout' (ha : a.val = 2) : w a 0 + w a 1 ≤ 2 * c := by
    have hr := hout (G.join i a (b 0)) (G.join i a (b 1))
      (G.join i (aZero G i) (b 0)) (G.join i (aZero G i) (b 1))
      ((join_own _ _ _).trans ha) (hj _ 0 h0) ((join_own _ _ _).trans ha) (hj _ 1 h1)
      ((join_own _ _ _).trans ha0) (hj _ 0 h0) ((join_own _ _ _).trans ha0) (hj _ 1 h1)
    have hr' : w a 0 + w a 1 ≤ w (aZero G i) 0 + w (aZero G i) 1 := by dsimp only [w]; exact_mod_cast hr
    change w a 0 + w a 1 ≤ 2 * ((w (aZero G i) 0 + w (aZero G i) 1) / 2)
    linarith
  have hout2' (ha : a.val = 2) (h2 : 2 < G.nA (other G i)) : w a 2 ≤ c := by
    have hr := hout2 (G.join i a (b 2)) (G.join i (aZero G i) (b 0)) (G.join i (aZero G i) (b 1))
      ((join_own _ _ _).trans ha) (hj _ 2 h2)
      ((join_own _ _ _).trans ha0) (hj _ 0 h0) ((join_own _ _ _).trans ha0) (hj _ 1 h1)
    have hr' : 2 * w a 2 ≤ w (aZero G i) 0 + w (aZero G i) 1 := by dsimp only [w]; exact_mod_cast hr
    change w a 2 ≤ (w (aZero G i) 0 + w (aZero G i) 1) / 2
    linarith
  change r ≤ c ∧ (a.val ≤ 1 → r = c)
  have hr : r = μ (b 0) * (w a 0 + w a 1) +
      (if 2 < G.nA (other G i) then μ (b 2) * w a 2 else 0) := by
    dsimp only [r]
    rw [sum_opp_core hg i, ← hb]
    ring
  rw [sum_opp_core hg i, ← hb] at hs
  have ha := a.isLt
  have hu := hg.2.1 i
  by_cases h : a.val ≤ 1
  · have eq : r = c := by
      rw [hr, hcore h]
      by_cases h2 : 2 < G.nA (other G i)
      · rw [if_pos h2] at hs ⊢
        rw [hneutral' h h2]
        linear_combination c * hs
      · rw [if_neg h2] at hs ⊢
        linear_combination c * hs
    exact ⟨eq.le, fun _ => eq⟩
  · have ha2 : a.val = 2 := by omega
    refine ⟨?_, fun hc => (h hc).elim⟩
    have H := mul_le_mul_of_nonneg_left (hout' ha2) (hm (b 0))
    rw [hr]
    split_ifs at hs ⊢ with h2
    · have H' := mul_le_mul_of_nonneg_left (hout2' ha2 h2) (hm (b 2))
      nlinarith only [H, H', congrArg (c * ·) hs]
    · nlinarith only [H, congrArg (c * ·) hs]

theorem VN_bounds (hp : p ∈ L.Fam θ) (i : (decodeInstance p).G.Player)
    (ρ : Strategy (decodeInstance p).G i) (N : ℕ) (h : (decodeInstance p).G.History) :
    let I := decodeInstance p
    let x := xP p
    let C := (1 - (I.G.δ : ℝ) ^ N) * payoffBase I.G i
    I.VN x i ρ N h ≤ C ∧ (ρ = x i → I.VN x i ρ N h = C) := by
  let I := decodeInstance p
  let x := xP p
  let d : ℝ := I.G.δ
  let c := payoffBase I.G i
  have hd0 : 0 ≤ d := by dsimp only [d]; exact_mod_cast I.G.δ_nonneg
  have hd1 : d ≤ 1 := by dsimp only [d]; exact_mod_cast I.G.δ_lt_one.le
  change I.VN x i ρ N h ≤ (1 - d ^ N) * c ∧
    (ρ = x i → I.VN x i ρ N h = (1 - d ^ N) * c)
  induction N generalizing h with
  | zero => simp [Instance.VN]
  | succ N ih =>
    let μ := I.pred x i h
    obtain ⟨_, _, hμ, hsum⟩ := P4.BayesSpine.main_result.2.2.2.1 I (fam_valid hp) x i h
    have H (a : I.G.Act i) := stage_bounds (fam_unfold hp).2.1 i μ hμ hsum
      (predictive_balanced hp i h) a
    let C := (1 - d ^ (N + 1)) * c
    let F (a : I.G.Act i) := ∑ b, μ b *
      ((1 - d) * (I.G.u i (I.G.join i a b) : ℝ) +
        d * I.VN x i ρ N (h ++ [I.G.join i a b]))
    have hC : (1 - d) * c + d * ((1 - d ^ N) * c) = C := by dsimp [C]; rw [pow_succ]; ring
    have hsumF (a : I.G.Act i) :
        (∑ b, μ b * ((1 - d) * (I.G.u i (I.G.join i a b) : ℝ) +
          d * ((1 - d ^ N) * c))) =
          (1 - d) * (∑ b, μ b * (I.G.u i (I.G.join i a b) : ℝ)) + d * ((1 - d ^ N) * c) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show (∑ b, μ b * (d * ((1 - d ^ N) * c))) = d * ((1 - d ^ N) * c) by
        rw [← Finset.sum_mul, hsum, one_mul]]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    have hF (a : I.G.Act i) : F a ≤ C := by
      calc
        F a ≤ ∑ b, μ b * ((1 - d) * (I.G.u i (I.G.join i a b) : ℝ) +
          d * ((1 - d ^ N) * c)) := by
            exact Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left
              (add_le_add_right (mul_le_mul_of_nonneg_left (ih _).1 hd0) _) (hμ b))
        _ ≤ C := by
          rw [hsumF, ← hC]
          exact add_le_add_left (mul_le_mul_of_nonneg_left (H a).1 (sub_nonneg.mpr hd1)) _
    change (∑ a, ρ.prob h a * F a) ≤ C ∧
      (ρ = x i → (∑ a, ρ.prob h a * F a) = C)
    have htotal : ∑ a, ρ.prob h a * C = C := by rw [← Finset.sum_mul, ρ.sum_one, one_mul]
    refine ⟨?_, fun he => ?_⟩
    · rw [← htotal]
      exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hF a) (ρ.nonneg h a))
    · rw [← htotal]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a.val ≤ 1
      · congr 1
        have hFa : F a = ∑ b, μ b * ((1 - d) * (I.G.u i (I.G.join i a b) : ℝ) +
            d * ((1 - d ^ N) * c)) := by
          unfold F
          exact Finset.sum_congr rfl (fun b _ => by rw [(ih _).2 he])
        rw [hFa, hsumF, (H a).2 ha, hC]
      · have hz : ρ.prob h a = 0 := by
          rw [he]
          change ((coreQ (clamp01 (lkG p i h)) a : ℚ) : ℝ) = 0
          unfold coreQ
          split_ifs <;> first | omega | simp
        rw [hz, zero_mul, zero_mul]

theorem xP_sol (hp : p ∈ L.Fam θ) : xP p ∈ (decodeInstance p).Sol 0 := by
  let I := decodeInstance p
  let x := xP p
  intro i h
  have hv := P4.Value.main_result.1
  have hg := P4.Value.main_result.2.1
  change I.d x i h ≤ ((0 : ℝ) : EReal)
  apply (hg I (fam_valid hp) x i h).2 0 |>.mpr
  intro ρ
  obtain ⟨v, ev, _, _, bv⟩ := hv I (fam_valid hp) x i ρ h
  obtain ⟨w, ew, _, _, bw⟩ := hv I (fam_valid hp) x i (x i) h
  rw [ev, ew, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff]
  let d : ℝ := I.G.δ
  have hd0 : 0 ≤ d := by dsimp only [d]; exact_mod_cast I.G.δ_nonneg
  have hd1 : d < 1 := by dsimp only [d]; exact_mod_cast I.G.δ_lt_one
  by_contra! hlt
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).eventually_lt_const
    (sub_pos.mpr hlt)).exists
  have h1 := (VN_bounds hp i ρ N h).1
  have h2 := (VN_bounds hp i (x i) N h).2 rfl
  change d ^ N < v - w at hN
  linarith [(bv N).2.2, (bw N).2.1]

theorem answer_names (p : ℕ → ℕ) : NamesProfile (decodeInstance p).G (answer p) (xP p) := by
  intro i h a n
  rw [answer_exact, sub_self, abs_zero]
  positivity

theorem exact_of_code {c : OCode}
    (hc : ∀ r, Realizes c r (fun n => answer (tailStream r) n)) : CExactStatement c := by
  intro p hp
  exact ⟨xP p, answer p, xP_sol hp, answer_names p, answer_exact p, fun e => hc (consStream e p)⟩

theorem correct_of_code {c : OCode}
    (hc : ∀ r, Realizes c r (fun n => answer (tailStream r) n)) :
    CCorrectnessStatement (L.Fam θ) c := by
  refine ⟨P4.Registration.main_result.2.2, ?_⟩
  intro r hr
  change 0 < epsOf r ∧ epsOf r ≤ eTol ∧ tailStream r ∈ L.Fam θ at hr
  refine ⟨answer (tailStream r), hc r, xP (tailStream r), ?_, answer_names _⟩
  intro i h
  exact (xP_sol hr.2.2 i h).trans (by exact_mod_cast hr.1.le)

end Optimality

section Witness

open P4.Representations.Proof (branchCode encTree decode_encTree triple decode_toClamped
  toClamped primToClamped)

/-- Matching-pennies rewards. -/
def mpU (i : Fin 2) (a : Fin 2 → Fin 2) : ℚ :=
  if i.val = 0 then (if (a 0).val = (a 1).val then 1 else 0)
  else (if (a 0).val = (a 1).val then 0 else 1)

/-- Matching pennies at discount `1/2`. -/
abbrev mpGame : Game where
  k := 2
  two_le_k := le_rfl
  nA := fun _ => 2
  two_le_nA := fun _ => le_rfl
  u := mpU
  u_nonneg := by
    intro i a
    unfold mpU
    split_ifs <;> norm_num
  u_le_one := by
    intro i a
    unfold mpU
    split_ifs <;> norm_num
  δ := 1 / 2
  δ_nonneg := by norm_num
  δ_lt_one := by norm_num

theorem gameOK_mp : gameOK mpGame := by
  let G := mpGame
  refine ⟨rfl, fun _ => by change 2 ≤ 3; decide, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · change CoreIndiff G i
    change Fin 2 at i
    fin_cases i
    · intro a00 a01 a10 a11 h00 h00' h01 h01' h10 h10' h11 h11'
      change (a00 (1 : Fin 2)).val = 0 at h00'
      change (a01 (1 : Fin 2)).val = 1 at h01'
      change (a10 (1 : Fin 2)).val = 0 at h10'
      change (a11 (1 : Fin 2)).val = 1 at h11'
      change mpU 0 a00 + mpU 0 a01 = mpU 0 a10 + mpU 0 a11
      change (a00 (0 : Fin 2)).val = 0 at h00
      change (a01 (0 : Fin 2)).val = 0 at h01
      change (a10 (0 : Fin 2)).val = 1 at h10
      change (a11 (0 : Fin 2)).val = 1 at h11
      norm_num [mpU, h00, h00', h01, h01', h10, h10', h11, h11']
    · intro a00 a01 a10 a11 h00 h00' h01 h01' h10 h10' h11 h11'
      have hother : other G (1 : Fin 2) = (0 : Fin 2) := by
        apply Fin.ext
        change (1 + 1) % 2 = 0
        decide
      change (a00 (other G (1 : Fin 2))).val = 0 at h00'
      change (a01 (other G (1 : Fin 2))).val = 1 at h01'
      change (a10 (other G (1 : Fin 2))).val = 0 at h10'
      change (a11 (other G (1 : Fin 2))).val = 1 at h11'
      rw [hother] at h00' h01' h10' h11'
      change mpU 1 a00 + mpU 1 a01 = mpU 1 a10 + mpU 1 a11
      change (a00 (1 : Fin 2)).val = 0 at h00
      change (a01 (1 : Fin 2)).val = 0 at h01
      change (a10 (1 : Fin 2)).val = 1 at h10
      change (a11 (1 : Fin 2)).val = 1 at h11
      norm_num [mpU, h00, h00', h01, h01', h10, h10', h11, h11']
  · intro a _ _ ha
    have hlt : (a (other G i)).val < 2 := (a (other G i)).isLt
    exact (hlt.ne ha).elim
  · intro a _ _ _ ha
    have hlt : (a i).val < 2 := (a i).isLt
    exact (hlt.ne ha).elim
  · intro a _ _ ha
    have hlt : (a i).val < 2 := (a i).isLt
    exact (hlt.ne ha).elim

/-- Prior weights: peer `1/8`, noise `1/8`, tree `3/4`. -/
def wts : ℕ → ℚ
  | 0 => 1 / 8
  | 1 => 1 / 8
  | 2 => 3 / 4
  | _ => 0

theorem wts_tail (t : ℕ) (ht : 3 ≤ t) : wts t = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm]
  rfl


def beta (m : ℕ) : ℚ := val (1, 0, 4 * (m + 1) - 1)

theorem beta_formula (m : ℕ) : beta m = 1 / (4 * ((m : ℚ) + 1)) := by
  unfold beta val
  have hn : 1 ≤ 4 * (m + 1) := by omega
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, Nat.sub_add_cancel hn]
  push_cast
  norm_num

theorem beta_pos (m : ℕ) : 0 < beta m := by rw [beta_formula]; positivity

theorem beta_le (m : ℕ) : beta m ≤ 1 / 4 := by
  rw [beta_formula, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [show (0 : ℚ) ≤ m by positivity]

def betaFor (m : ℕ) (i : mpGame.Player) : ℚ := if i.val = 0 then beta m else 0

theorem betaFor_bounds (m : ℕ) (i : mpGame.Player) :
    0 ≤ betaFor m i ∧ betaFor m i ≤ 1 := by
  unfold betaFor
  split_ifs
  · exact ⟨(beta_pos m).le, (beta_le m).trans (by norm_num)⟩
  · norm_num

abbrev witness (m : ℕ) : Instance where
  G := mpGame
  w := fun _ => wts
  tailMod := fun _ _ => 3
  tree := fun i _ h => .coin (betaFor m i) (betaFor_bounds m i)
    (copyTree mpGame i h) (.leaf (copyOut mpGame i 0))

theorem witness_valid (m : ℕ) : (witness m).Valid := by
  constructor
  · intro i t
    change 0 ≤ wts t
    rcases t with _ | _ | _ | t
    all_goals norm_num [wts]
  · intro i
    change HasSum (fun t => (wts t : ℝ)) 1
    have hs : HasSum (fun t => (wts t : ℝ)) (∑ t ∈ Finset.range 3, (wts t : ℝ)) :=
      hasSum_sum_of_ne_finset_zero (fun t ht => by
        rw [wts_tail t (by simpa using ht), Rat.cast_zero])
    convert hs using 1
    norm_num [Finset.sum_range_succ, wts]
  · intro i
    change (1 : ℚ) / 16 ≤ wts 0
    norm_num [wts]
  · intro i
    change (1 : ℚ) / 16 ≤ wts 1
    norm_num [wts]
  · intro i
    change (1 : ℝ) / 16 ≤ ∑' t, (wts (t + 2) : ℝ)
    rw [tsum_eq_single 0]
    · norm_num [wts]
    · intro t ht
      rw [wts_tail (t + 2) (by omega), Rat.cast_zero]
  · intro i n
    change ∑' t, (wts (t + 3) : ℝ) ≤ (1 / 2 : ℝ) ^ n
    simp_rw [wts_tail _ (Nat.le_add_left 3 _), Rat.cast_zero]
    simpa only [tsum_zero] using (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)

theorem witness_mem (m : ℕ) (p : ℕ → ℕ) (hp : decodeInstance p = witness m) : p ∈ L.Fam θ := by
  change (decodeInstance p).Valid ∧ L.gameOK (decodeInstance p).G ∧
    L.weightOK (decodeInstance p).G (decodeInstance p).w ∧
    ∀ i n, (decodeInstance p).w i (n + 2) ≠ 0 →
      ∀ h, L.treeOK θ (decodeInstance p).G i n h ((decodeInstance p).tree i n h)
  rw [hp]
  refine ⟨witness_valid m, gameOK_mp, fun _ => wts_tail, ?_⟩
  intro i n _ h
  left
  refine ⟨betaFor m i, betaFor_bounds m i, .leaf (copyOut mpGame i 0), rfl, ?_, trivial, by simp [curDepth]⟩
  change 8 * betaFor m i ≤ 2
  unfold betaFor
  split_ifs
  · linarith [beta_le m]
  · norm_num


noncomputable def treeName (m i h : ℕ) : ℕ :=
  let j : mpGame.Player := mpGame.decodePlayer i
  let k := Encodable.encode (List.ofFn fun a : mpGame.Act (other mpGame j) =>
    encTree (DTree.leaf (copyOut mpGame j a.val)))
  branchCode 1 (if i = 0 then renc (1, 0, 4 * (m + 1) - 1) else 0)
    (branchCode 2 ((i + 1) % 2) h k) (encTree (DTree.leaf (copyOut mpGame j 0)))

theorem primBranch {α : Type} [Primcodable α] (tag : ℕ) {a b c : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun x => branchCode tag (a x) (b x) (c x)) := by
  exact padd (pmul (Primrec.const 3) (Primrec.encode.comp
    (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb (Primrec.list_cons.comp hc
      (Primrec.const [])))))) (Primrec.const tag)

theorem primTreeName (i : ℕ) : Primrec (fun a : ℕ × ℕ => treeName a.1 i a.2) := by
  let j := mpGame.decodePlayer i
  have hβ : Primrec (fun a : ℕ × ℕ => if i = 0 then renc (1, 0, 4 * (a.1 + 1) - 1) else 0) := by
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact pr_renc.comp (pr3 (Primrec.const 1) (Primrec.const 0)
        (psub (pmul (Primrec.const 4) (psucc Primrec.fst)) (Primrec.const 1)))
    · simpa only [hi, ite_false] using (Primrec.const 0 : Primrec (fun _ : ℕ × ℕ => 0))
  exact primBranch 1 hβ (primBranch 2 (Primrec.const _) Primrec.snd (Primrec.const _))
    (Primrec.const _)

def wtCode (t : ℕ) : ℕ :=
  if t < 2 then renc (1, 0, 7) else if t = 2 then renc (3, 0, 3) else 0

theorem wtCode_ok (t : ℕ) : ratOfNat (wtCode t) = wts t := by
  rcases t with _ | _ | _ | t
  · rw [show wtCode 0 = renc (1, 0, 7) from rfl, ratOfNat_renc]; norm_num [val, wts]
  · rw [show wtCode 1 = renc (1, 0, 7) from rfl, ratOfNat_renc]; norm_num [val, wts]
  · rw [show wtCode 2 = renc (3, 0, 3) from rfl, ratOfNat_renc]; norm_num [val, wts]
  · have hn : ¬t + 1 + 1 + 1 < 2 := by omega
    have he : t + 1 + 1 + 1 ≠ 2 := by omega
    rw [wtCode, if_neg hn, if_neg he]
    norm_num [ratOfNat, wts]

def rewardCode (i a : ℕ) : ℕ :=
  if (i = 0) = (nth a 0 = nth a 1) then renc ro else renc rz

noncomputable def indexTreeEntry (m i h : ℕ) : ℕ :=
  if i = 0 then treeName m 0 h else treeName m 1 h

noncomputable def indexEntries (m i t : ℕ) : List ℕ :=
  [2, 2, rewardCode i t, renc (1, 0, 1), wtCode t, 3, indexTreeEntry m i t.unpair.2]

noncomputable def typedIdx (m k : ℕ) : ℕ :=
  let v := k.unpair.2.unpair
  (indexEntries m v.1 v.2).getD k.unpair.1 0

noncomputable def idx (m k : ℕ) : ℕ := toClamped k (typedIdx m k)

theorem primRewardCode : Primrec₂ rewardCode := by
  let i : ℕ × ℕ → ℕ := Prod.fst
  let a : ℕ × ℕ → ℕ := Prod.snd
  have h0 := Primrec.eq.comp (Primrec.fst : Primrec i) (Primrec.const 0)
  have h1 := Primrec.eq.comp (pr_nth.comp (Primrec.snd : Primrec a) (Primrec.const 0))
    (pr_nth.comp (Primrec.snd : Primrec a) (Primrec.const 1))
  have h := (h0.and h1).or (h0.not.and h1.not)
  exact (Primrec.ite h (Primrec.const (renc ro)) (Primrec.const (renc rz))).of_eq
    (fun z => by
      by_cases H : i z = 0 <;> by_cases J : nth (a z) 0 = nth (a z) 1 <;> simp [rewardCode, H, J, i, a] at *)

theorem primWtCode : Primrec wtCode :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 2)) (Primrec.const (renc (1, 0, 7)))
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const (renc (3, 0, 3)))
      (Primrec.const 0))

theorem primIndexTreeEntry :
    Primrec (fun a : ℕ × ℕ × ℕ => indexTreeEntry a.1 a.2.1 a.2.2) := by
  have hi : Primrec (fun a : ℕ × ℕ × ℕ => a.2.1) := Primrec.fst.comp Primrec.snd
  have hh : Primrec (fun a : ℕ × ℕ × ℕ => a.2.2) := Primrec.snd.comp Primrec.snd
  have hm : Primrec (fun a : ℕ × ℕ × ℕ => (a.1, a.2.2)) := Primrec.pair Primrec.fst hh
  have hc : PrimrecPred (fun a : ℕ × ℕ × ℕ => a.2.1 = 0) :=
    Primrec.eq.comp hi (Primrec.const 0)
  have hl := (primTreeName 0).comp hm
  have hr := (primTreeName 1).comp hm
  have h := Primrec.ite hc hl hr
  exact h.of_eq (fun _ => rfl)

theorem primIndexEntries :
    Primrec (fun a : ℕ × ℕ × ℕ => indexEntries a.1 a.2.1 a.2.2) := by
  have hi : Primrec (fun a : ℕ × ℕ × ℕ => a.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun a : ℕ × ℕ × ℕ => a.2.2) := Primrec.snd.comp Primrec.snd
  have hh := (Primrec.snd.comp Primrec.unpair).comp ht
  have hentry := primIndexTreeEntry.comp
    (Primrec.pair (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ × ℕ → ℕ)) (Primrec.pair hi hh))
  have hl6 := Primrec.list_cons.comp hentry (Primrec.const ([] : List ℕ))
  have hl5 := Primrec.list_cons.comp (Primrec.const 3) hl6
  have hl4 := Primrec.list_cons.comp (primWtCode.comp ht) hl5
  have hl3 := Primrec.list_cons.comp (Primrec.const (renc (1, 0, 1))) hl4
  have hl2 := Primrec.list_cons.comp (primRewardCode.comp hi ht) hl3
  have hl1 := Primrec.list_cons.comp (Primrec.const 2) hl2
  exact Primrec.list_cons.comp (Primrec.const 2) hl1

theorem primTypedIdx : Primrec₂ typedIdx := by
  apply Primrec₂.mk
  have htag : Primrec (fun a : ℕ × ℕ => a.2.unpair.1) := (Primrec.fst.comp Primrec.unpair).comp Primrec.snd
  have hv : Primrec (fun a : ℕ × ℕ => a.2.unpair.2.unpair) := Primrec.unpair.comp
    ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd)
  exact (Primrec.list_getD 0).comp (primIndexEntries.comp (Primrec.pair Primrec.fst hv)) htag

theorem primIdx : Primrec₂ idx :=
  primToClamped.comp Primrec.snd primTypedIdx

theorem decode_coin_fuel {G : Game} {i : G.Player} (q : ℕ) (T S : DTree G i) (f : ℕ)
    (hf : branchCode 1 q (encTree T) (encTree S) ≤ f) :
    G.decodeTreeFuel i f (branchCode 1 q (encTree T) (encTree S)) =
      DTree.coin (clamp01 (ratOfNat q)) (clamp01_mem _) T S := by
  have hc := P4.Representations.Proof.branch_child 1 q (encTree T) (encTree S)
  cases f with
  | zero => omega
  | succ f =>
    have hT : encTree T ≤ f := by omega
    have hS : encTree S ≤ f := by omega
    simp only [Game.decodeTreeFuel, P4.Representations.Proof.branch_mod _ _ _ _ (by decide : 1 < 3),
      P4.Representations.Proof.branch_div _ _ _ _ (by decide : 1 < 3),
      one_ne_zero, ite_false, ite_true, P4.Representations.Proof.triple_nth0,
      P4.Representations.Proof.triple_nth1, P4.Representations.Proof.triple_nth2,
      P4.Representations.Proof.decode_encTree_fuel T f hT,
      P4.Representations.Proof.decode_encTree_fuel S f hS]

theorem decode_coin_code {G : Game} {i : G.Player} (q : ℕ) (T S : DTree G i) :
    G.decodeTree i (branchCode 1 q (encTree T) (encTree S)) =
      DTree.coin (clamp01 (ratOfNat q)) (clamp01_mem _) T S :=
  decode_coin_fuel q T S _ le_rfl

theorem treeName_eq (m : ℕ) (i : mpGame.Player) (h : mpGame.History) :
    treeName m i.val (codeHist h) =
      branchCode 1 (if i.val = 0 then renc (1, 0, 4 * (m + 1) - 1) else 0)
        (encTree (copyTree mpGame i h)) (encTree (DTree.leaf (copyOut mpGame i 0))) := by
  have hj : mpGame.decodePlayer i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  unfold treeName
  rw [hj]
  rfl

theorem treeName_decode (m : ℕ) (i : mpGame.Player) (h : mpGame.History) :
    mpGame.decodeTree i (treeName m i.val (codeHist h)) = (witness m).tree i 0 h := by
  rw [treeName_eq, decode_coin_code]
  have hq : clamp01 (ratOfNat (if i.val = 0 then renc (1, 0, 4 * (m + 1) - 1) else 0)) =
      betaFor m i := by
    have hr : ratOfNat (if i.val = 0 then renc (1, 0, 4 * (m + 1) - 1) else 0) = betaFor m i := by
      unfold betaFor
      split_ifs
      · exact ratOfNat_renc _
      · norm_num [ratOfNat]
    rw [hr]
    exact clamp01_of_mem (betaFor_bounds m i).1 (betaFor_bounds m i).2
  change _ = DTree.coin (betaFor m i) (betaFor_bounds m i)
    (copyTree mpGame i h) (.leaf (copyOut mpGame i 0))
  rw [DTree.coin.injEq]
  exact ⟨hq, rfl, rfl⟩

theorem idx_decodes (m : ℕ) : decodeInstance (idx m) = witness m := by
  apply decode_toClamped
  refine ⟨rfl, fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [typedIdx, indexEntries]
  · intro i a
    simp only [typedIdx, Nat.unpair_pair]
    change ratOfNat (rewardCode i.val (codeJoint a)) = mpU i a
    have e0 := nth_codeJoint a (0 : mpGame.Player)
    have e1 := nth_codeJoint a (1 : mpGame.Player)
    unfold rewardCode mpU
    change ratOfNat (if (i.val = 0) = (nth (codeJoint a) (0 : mpGame.Player).val =
      nth (codeJoint a) (1 : mpGame.Player).val) then renc ro else renc rz) = _
    rw [e0, e1]
    by_cases H : i.val = 0 <;> by_cases J : (a 0).val = (a 1).val <;>
      simp [H, J, ratOfNat_renc]
  · simp only [typedIdx, Nat.unpair_pair]
    change ratOfNat (renc (1, 0, 1)) = 1 / 2
    rw [ratOfNat_renc]
    norm_num [val]
  · intro i t
    simpa [typedIdx, indexEntries] using wtCode_ok t
  · intros
    simp [typedIdx, indexEntries]
  · intro i n h
    simp only [typedIdx, Nat.unpair_pair]
    simp only [indexEntries, indexTreeEntry, Nat.unpair_pair]
    change mpGame.decodeTree i (if i.val = 0 then treeName m 0 (codeHist h)
      else treeName m 1 (codeHist h)) = _
    have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; change i.val < 2 at this; omega
    rcases hi with hi | hi
    · rw [if_pos hi]
      exact (congrArg (mpGame.decodeTree i) (congrArg (fun j => treeName m j (codeHist h)) hi.symm)).trans
        (treeName_decode m i h)
    · rw [if_neg (by omega : i.val ≠ 0)]
      exact (congrArg (mpGame.decodeTree i) (congrArg (fun j => treeName m j (codeHist h)) hi.symm)).trans
        (treeName_decode m i h)

def rootCoin {G : Game} {i : G.Player} (t : DTree G i) : ℚ :=
  match t with
  | .coin q _ _ _ => q
  | _ => 0

theorem idx_injective : Function.Injective idx := by
  intro m n e
  have h : witness m = witness n := (idx_decodes m).symm.trans
    ((congrArg decodeInstance e).trans (idx_decodes n))
  have hβ : beta m = beta n :=
    congrArg (fun I : Instance => rootCoin (I.tree (P0 I.G) 0 [])) h
  rw [beta_formula, beta_formula] at hβ
  have hm : (4 * ((m : ℚ) + 1)) ≠ 0 := by positivity
  have hn : (4 * ((n : ℚ) + 1)) ≠ 0 := by positivity
  field_simp at hβ
  exact_mod_cast (show (m : ℚ) = n by linarith)

theorem index_code : ∃ g : OCode, ∀ m, Realizes g (fun _ => m) (idx m) := by
  obtain ⟨g, hg⟩ := realizes_of_bound' (f := fun r n => idx (r 0) n) (bound := fun _ => 1)
    (primIdx.comp ((Primrec.list_getD 0).comp Primrec.fst (Primrec.const 0)) Primrec.snd)
    (Primrec.const 1) (fun h => by rw [h 0 (by decide)])
  exact ⟨g, fun m => hg (fun _ => m)⟩

theorem eval_copy_real {G : Game} (hk : G.k = 2) (x : Profile G)
    (i : G.Player) (h : G.History) (b : G.OppAction i) :
    (copyTree G i h).eval x b = (x (other G i)).prob h (b (oppO G i)) := by
  simp only [copyTree, DTree.eval, opp_eq_iff hk, copyOut_val, Nat.mod_eq_of_lt (Fin.isLt _)]
  exact sum_fin_test (b (oppO G i)) _

theorem lik_step (I : Instance) (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (t : ℕ) (e : I.G.JointAction) :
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

theorem lik_empty (I : Instance) (x : Profile I.G) (i : I.G.Player) (t : ℕ) :
    I.lik x i t [] = 1 := by
  exact Fin.prod_univ_zero _

def allZero : mpGame.JointAction := fun _ => 0

def zeroHistory : ℕ → mpGame.History
  | 0 => []
  | k + 1 => zeroHistory k ++ [allZero]

theorem witness_nonfinite (m : ℕ) (x : Profile mpGame) (hx : BalancedNumerator (witness m) x) :
    ¬ x.FiniteState := by
  let I := witness m
  let i := P0 mpGame
  let j := P1 mpGame
  let b0 := copyOut mpGame i 0
  let b1 := copyOut mpGame i 1
  let b : ℝ := beta m
  have hb : 0 < b := by dsimp only [b]; exact_mod_cast beta_pos m
  have hb' : b ≤ 1 / 4 := by
    have H := (Rat.cast_le (K := ℝ)).mpr (beta_le m)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using H
  have hbo : mpGame.opp i allZero = b0 := by
    apply (opp_eq_iff rfl _ _).mpr
    rw [copyOut0]
    rfl
  have ha0 : (b0 (oppO mpGame i)) = (0 : mpGame.Act j) := by
    apply Fin.ext
    exact copyOut0 mpGame i
  have ha1 : (b1 (oppO mpGame i)) = (1 : mpGame.Act j) := by
    apply Fin.ext
    exact copyOut1 mpGame i
  have hj : other mpGame i = j := other_P0 rfl
  let y (k : ℕ) := (x j).prob (zeroHistory k) 0
  let U (k : ℕ) := (1 / 8 : ℝ) * I.lik x i 0 (zeroHistory k)
  let W (k : ℕ) := (3 / 4 : ℝ) * I.lik x i 2 (zeroHistory k)
  have hy0 k : 0 ≤ y k := (x j).nonneg _ _
  have hy1 k : (x j).prob (zeroHistory k) 1 = 1 - y k := by
    have H := (x j).sum_one (zeroHistory k)
    change (∑ a : Fin 2, (x j).prob (zeroHistory k) a) = 1 at H
    rw [Fin.sum_univ_two] at H
    change y k + (x j).prob (zeroHistory k) 1 = 1 at H
    linarith
  have peer0 k : I.kernel x i 0 (zeroHistory k) b0 = y k := by
    change (∏ u : mpGame.Opp i, (x u.1).prob (zeroHistory k) (b0 u)) = _
    rw [prod_opp (G := mpGame) rfl]
    exact congrArg ((x j).prob (zeroHistory k)) ha0
  have peer1 k : I.kernel x i 0 (zeroHistory k) b1 = 1 - y k := by
    change (∏ u : mpGame.Opp i, (x u.1).prob (zeroHistory k) (b1 u)) = _
    rw [prod_opp (G := mpGame) rfl]
    exact (congrArg ((x j).prob (zeroHistory k)) ha1).trans (hy1 k)
  have tree0 k : I.kernel x i 2 (zeroHistory k) b0 = (1 - b) * y k + b := by
    change (I.tree i 0 (zeroHistory k)).eval x b0 = _
    change (1 - b) * (copyTree mpGame i (zeroHistory k)).eval x b0 +
      b * (if b0 = b0 then 1 else 0) = _
    rw [eval_copy_real rfl]
    change (1 - b) * (x j).prob (zeroHistory k) (b0 (oppO mpGame i)) + b * _ = _
    simp [ha0, y]
  have tree1 k : I.kernel x i 2 (zeroHistory k) b1 = (1 - b) * (1 - y k) := by
    change (I.tree i 0 (zeroHistory k)).eval x b1 = _
    change (1 - b) * (copyTree mpGame i (zeroHistory k)).eval x b1 +
      b * (if b1 = b0 then 1 else 0) = _
    rw [eval_copy_real rfl]
    change (1 - b) * (x j).prob (zeroHistory k) (b1 (oppO mpGame i)) + b * _ = _
    rw [ha1, hy1, if_neg (copyOut01_ne mpGame i).symm, mul_zero, add_zero]
  have Hu k : U (k + 1) = U k * y k := by
    simp only [U, zeroHistory]
    rw [lik_step, hbo, peer0]
    ring
  have Hw k : W (k + 1) = W k * ((1 - b) * y k + b) := by
    simp only [W, zeroHistory]
    rw [lik_step, hbo, tree0]
    ring
  have hW k : 0 < W k := by
    induction k with
    | zero =>
      change 0 < (3 / 4 : ℝ) * I.lik x i 2 []
      rw [lik_empty I x i 2]
      norm_num
    | succ k ih =>
      rw [Hw]
      exact mul_pos ih (add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith) (hy0 k)) hb)
  have hU k : 0 ≤ U k := by
    induction k with
    | zero =>
      change 0 ≤ (1 / 8 : ℝ) * I.lik x i 0 []
      rw [lik_empty I x i 0]
      norm_num
    | succ k ih => rw [Hu]; exact mul_nonneg ih (hy0 k)
  have eqn k : (U k / W k + (1 - b)) * (1 - 2 * y k) = b := by
    specialize hx i (zeroHistory k)
    change (∑ t ∈ Finset.range 3, (wts t : ℝ) * I.lik x i t (zeroHistory k) *
      (I.kernel x i t (zeroHistory k) b0 - I.kernel x i t (zeroHistory k) b1)) = 0 at hx
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hx
    rw [peer0, peer1, tree0, tree1] at hx
    have hn : I.kernel x i 1 (zeroHistory k) b0 = I.kernel x i 1 (zeroHistory k) b1 := rfl
    rw [hn, sub_self, mul_zero, add_zero] at hx
    norm_num [wts] at hx
    change U k * (y k - (1 - y k)) +
      W k * ((1 - b) * y k + b - (1 - b) * (1 - y k)) = 0 at hx
    have hne := (hW k).ne'
    field_simp [hne]
    linear_combination -hx
  have hD k : 0 < U k / W k + (1 - b) :=
    add_pos_of_nonneg_of_pos (div_nonneg (hU k) (hW k).le) (by linarith)
  have hy_lt k : y k < 1 / 2 := by
    have h := eqn k
    by_contra! hle
    have hn := mul_nonpos_of_nonneg_of_nonpos (hD k).le (show 1 - 2 * y k ≤ 0 by linarith)
    linarith
  have hy_pos k : 0 < y k := by
    have h := eqn k
    by_contra! he
    have hy : y k = 0 := le_antisymm he (hy0 k)
    rw [hy, mul_zero, sub_zero, mul_one] at h
    linarith [div_nonneg (hU k) (hW k).le]
  have hUp k : 0 < U k := by
    induction k with
    | zero =>
      change 0 < (1 / 8 : ℝ) * I.lik x i 0 []
      rw [lik_empty I x i 0]
      norm_num
    | succ k ih => rw [Hu]; exact mul_pos ih (hy_pos k)
  have hratio k : U (k + 1) / W (k + 1) < U k / W k := by
    apply (div_lt_div_iff₀ (hW (k + 1)) (hW k)).mpr
    rw [Hu, Hw]
    have hstrict : y k < (1 - b) * y k + b := by
      nlinarith only [mul_pos hb (show 0 < 1 - y k by linarith [hy_lt k])]
    have ht := mul_lt_mul_of_pos_left hstrict (mul_pos (hUp k) (hW k))
    nlinarith only [ht]
  have hstep k : y (k + 1) < y k := by
    by_contra! he
    have hsmall : 0 < 1 - 2 * y (k + 1) := by linarith [hy_lt (k + 1)]
    have first := mul_lt_mul_of_pos_right (add_lt_add_right (hratio k) (1 - b)) hsmall
    have second := mul_le_mul_of_nonneg_left
      (show 1 - 2 * y (k + 1) ≤ 1 - 2 * y k by linarith) (hD k).le
    linarith [eqn k, eqn (k + 1)]
  intro hfs
  obtain ⟨n, s, step, out, h⟩ := hfs j
  let f (k : ℕ) := (zeroHistory k).foldl step s
  apply not_injective_infinite_finite f
  intro k l e
  apply (strictAnti_nat_of_succ_lt hstep).injective
  change (x j).prob (zeroHistory k) 0 = (x j).prob (zeroHistory l) 0
  rw [h, h]
  exact congrArg (fun z => out z 0) e

theorem finite_obstruction {I : Instance} {m : ℕ} (e : I = witness m) (x : Profile I.G)
    (hx : BalancedNumerator I x) : ¬ x.FiniteState := by
  subst I
  exact witness_nonfinite m x hx

theorem no_finite_of_code {c : OCode}
    (hc : ∀ r, Realizes c r (fun n => answer (tailStream r) n)) :
    CNoFiniteStateStatement (L.Fam θ) c := by
  obtain ⟨g, hg⟩ := index_code
  refine ⟨g, idx, idx_injective, fun m => ?_⟩
  have e := idx_decodes m
  have hm := witness_mem m (idx m) e
  refine ⟨hg m, hm, by rw [e], ?_⟩
  intro r _ _ q hq x hx
  have he : q = answer (idx m) := hq.unique (hc (consStream r (idx m)))
  subst q
  have ex : x = xP (idx m) := P4.Representations.Proof.profileUnique _ _ _ _ hx (answer_names _)
  subst x
  exact finite_obstruction e _ (balanced_numerator hm)

end Witness

end AlgorithmProof

theorem cpos_algorithm : ∃ c : OCode, CCorrectnessStatement (L.Fam θ) c ∧ CNoFiniteStateStatement (L.Fam θ) c ∧ CExactStatement c := by
  obtain ⟨c, hc⟩ := AlgorithmProof.exists_code
  exact ⟨c, AlgorithmProof.correct_of_code hc, AlgorithmProof.no_finite_of_code hc,
    AlgorithmProof.exact_of_code hc⟩

namespace StageIndependentFailsProof

noncomputable section

open scoped BigOperators

/-- Matching-pennies payoffs: row (player 0) paid on equal actions, column on unequal ones. -/
def payoff (i : Fin 2) (a : Fin 2 → Fin 2) : ℚ :=
  if i.val = 0 then (if (a 0).val = (a 1).val then 1 else 0)
  else (if (a 0).val = (a 1).val then 0 else 1)

/-- Matching pennies with discount `1/2`. -/
abbrev GMP : Game where
  k := 2
  two_le_k := le_rfl
  nA := fun _ => 2
  two_le_nA := fun _ => le_rfl
  u := payoff
  u_nonneg := by
    intro i a
    unfold payoff
    split_ifs <;> norm_num
  u_le_one := by
    intro i a
    unfold payoff
    split_ifs <;> norm_num
  δ := 1 / 2
  δ_nonneg := by norm_num
  δ_lt_one := by norm_num

/-- Weights `(1/16, 1/16, 7/8, 0, 0, …)`. -/
def weights : ℕ → ℚ
  | 0 => 1 / 16
  | 1 => 1 / 16
  | 2 => 7 / 8
  | _ => 0

theorem weights_tail (t : ℕ) (ht : 3 ≤ t) : weights t = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm]
  rfl

/-- The instance `I_SF`. -/
abbrev ISF : Instance where
  G := GMP
  w := fun _ => weights
  tailMod := fun _ _ => 3
  tree := fun i _ h => .coin (1 / 4) (by norm_num) (copyTree GMP i h) (.leaf (copyOut GMP i 0))

theorem ISF_valid : ISF.Valid := by
  constructor
  · intro i t
    change 0 ≤ weights t
    rcases t with _ | _ | _ | t
    all_goals norm_num [weights]
  · intro i
    change HasSum (fun t => (weights t : ℝ)) 1
    have hs : HasSum (fun t => (weights t : ℝ)) (∑ t ∈ Finset.range 3, (weights t : ℝ)) :=
      hasSum_sum_of_ne_finset_zero (fun t ht => by
        rw [weights_tail t (by simpa using ht), Rat.cast_zero])
    convert hs using 1
    norm_num [Finset.sum_range_succ, weights]
  · intro i
    change (1 : ℚ) / 16 ≤ weights 0
    norm_num [weights]
  · intro i
    change (1 : ℚ) / 16 ≤ weights 1
    norm_num [weights]
  · intro i
    change (1 : ℝ) / 16 ≤ ∑' t, (weights (t + 2) : ℝ)
    rw [tsum_eq_single 0]
    · norm_num [weights]
    · intro t ht
      rw [weights_tail (t + 2) (by omega), Rat.cast_zero]
  · intro i n
    change ∑' t, (weights (t + 3) : ℝ) ≤ (1 / 2 : ℝ) ^ n
    simp_rw [weights_tail _ (Nat.le_add_left 3 _), Rat.cast_zero]
    simpa only [tsum_zero] using (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)

theorem GMP_ok : gameOK GMP := by
  let G := GMP
  refine ⟨rfl, fun _ => by change 2 ≤ 3; decide, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · change CoreIndiff G i
    change Fin 2 at i
    fin_cases i
    · intro a00 a01 a10 a11 h00 h00' h01 h01' h10 h10' h11 h11'
      change (a00 (1 : Fin 2)).val = 0 at h00'
      change (a01 (1 : Fin 2)).val = 1 at h01'
      change (a10 (1 : Fin 2)).val = 0 at h10'
      change (a11 (1 : Fin 2)).val = 1 at h11'
      change payoff 0 a00 + payoff 0 a01 = payoff 0 a10 + payoff 0 a11
      change (a00 (0 : Fin 2)).val = 0 at h00
      change (a01 (0 : Fin 2)).val = 0 at h01
      change (a10 (0 : Fin 2)).val = 1 at h10
      change (a11 (0 : Fin 2)).val = 1 at h11
      norm_num [payoff, h00, h00', h01, h01', h10, h10', h11, h11']
    · intro a00 a01 a10 a11 h00 h00' h01 h01' h10 h10' h11 h11'
      have hother : other G (1 : Fin 2) = (0 : Fin 2) := by
        apply Fin.ext
        change (1 + 1) % 2 = 0
        decide
      change (a00 (other G (1 : Fin 2))).val = 0 at h00'
      change (a01 (other G (1 : Fin 2))).val = 1 at h01'
      change (a10 (other G (1 : Fin 2))).val = 0 at h10'
      change (a11 (other G (1 : Fin 2))).val = 1 at h11'
      rw [hother] at h00' h01' h10' h11'
      change payoff 1 a00 + payoff 1 a01 = payoff 1 a10 + payoff 1 a11
      change (a00 (1 : Fin 2)).val = 0 at h00
      change (a01 (1 : Fin 2)).val = 0 at h01
      change (a10 (1 : Fin 2)).val = 1 at h10
      change (a11 (1 : Fin 2)).val = 1 at h11
      norm_num [payoff, h00, h00', h01, h01', h10, h10', h11, h11']
  · intro a _ _ ha
    have hlt : (a (other G i)).val < 2 := (a (other G i)).isLt
    exact (hlt.ne ha).elim
  · intro a _ _ _ ha
    have hlt : (a i).val < 2 := (a i).isLt
    exact (hlt.ne ha).elim
  · intro a _ _ ha
    have hlt : (a i).val < 2 := (a i).isLt
    exact (hlt.ne ha).elim

theorem ISF_mem : ISF.Valid ∧ L.gameOK ISF.G ∧ L.weightOK ISF.G ISF.w ∧
    ∀ (i : ISF.G.Player) (n : ℕ), ISF.w i (n + 2) ≠ 0 →
      ∀ h, L.treeOK θ ISF.G i n h (ISF.tree i n h) := by
  refine ⟨ISF_valid, GMP_ok, fun _ => weights_tail, ?_⟩
  intro i n _ h
  left
  refine ⟨1 / 4, by norm_num, .leaf (copyOut GMP i 0), rfl, ?_, trivial, ?_⟩
  · change (8 : ℚ) * (1 / 4) ≤ ((2 : ℕ) : ℚ)
    norm_num
  · change curDepth h (DTree.leaf (copyOut GMP i 0) : DTree GMP i) ≤ 1
    simp [curDepth]

/-! ### Step 3: a stage-wise Nash profile plays uniformly everywhere -/

theorem sum_pi_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ a, f a = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [← add_assoc]
  rfl

theorem stagePayoff_eq (i : ISF.G.Player) (σ : (j : ISF.G.Player) → ISF.G.Act j → ℝ) :
    ISF.G.stagePayoff i σ =
      σ (0 : Fin 2) (0 : Fin 2) * σ (1 : Fin 2) (0 : Fin 2) * (payoff i ![0, 0] : ℝ)
      + σ (0 : Fin 2) (0 : Fin 2) * σ (1 : Fin 2) (1 : Fin 2) * (payoff i ![0, 1] : ℝ)
      + σ (0 : Fin 2) (1 : Fin 2) * σ (1 : Fin 2) (0 : Fin 2) * (payoff i ![1, 0] : ℝ)
      + σ (0 : Fin 2) (1 : Fin 2) * σ (1 : Fin 2) (1 : Fin 2) * (payoff i ![1, 1] : ℝ) := by
  unfold Game.stagePayoff
  show ∑ a : Fin 2 → Fin 2, (∏ j : Fin 2, σ j (a j)) * ((payoff i a : ℚ) : ℝ) = _
  rw [sum_pi_two]
  simp only [Fin.prod_univ_two]
  rfl

theorem sum_act (i : ISF.G.Player) (f : ISF.G.Act i → ℝ) :
    ∑ a, f a = f (0 : Fin 2) + f (1 : Fin 2) :=
  Fin.sum_univ_two (f := f)

theorem strat_sum (i : ISF.G.Player) (s : Strategy ISF.G i) (h : ISF.G.History) :
    s.prob h (0 : Fin 2) + s.prob h (1 : Fin 2) = 1 :=
  (sum_act i (s.prob h)).symm.trans (s.sum_one h)

theorem stage_uniform (x : Profile ISF.G) (hx : x.IsStagewiseNash) (h : ISF.G.History) :
    (x (0 : Fin 2)).prob h (0 : Fin 2) = 1 / 2 ∧ (x (1 : Fin 2)).prob h (0 : Fin 2) = 1 / 2 := by
  obtain ⟨_, _, hdev⟩ := hx h
  have s0 := strat_sum _ (x (0 : Fin 2)) h
  have s1 := strat_sum _ (x (1 : Fin 2)) h
  have hτ0 : ∀ a : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) a := by
    intro a; fin_cases a <;> simp
  have hτ1 : ∀ a : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℝ) a := by
    intro a; fin_cases a <;> simp
  have hs0 : ∑ a : ISF.G.Act (0 : Fin 2), (![1, 0] : Fin 2 → ℝ) a = 1 :=
    (sum_act _ _).trans (by simp)
  have hs1 : ∑ a : ISF.G.Act (0 : Fin 2), (![0, 1] : Fin 2 → ℝ) a = 1 :=
    (sum_act _ _).trans (by simp)
  have d00 := hdev (0 : Fin 2) ![1, 0] hτ0 hs0
  have d01 := hdev (0 : Fin 2) ![0, 1] hτ1 hs1
  have d10 := hdev (1 : Fin 2) ![1, 0] hτ0 hs0
  have d11 := hdev (1 : Fin 2) ![0, 1] hτ1 hs1
  rw [stagePayoff_eq, stagePayoff_eq] at d00 d01 d10 d11
  simp [payoff] at d00 d01 d10 d11
  constructor <;> nlinarith [d00, d01, d10, d11, s0, s1]

theorem uniform_all (x : Profile ISF.G) (hx : x.IsStagewiseNash) (i : Fin 2) (h : ISF.G.History)
    (a : Fin 2) : (x i).prob h a = 1 / 2 := by
  have hu := stage_uniform x hx h
  have hi : (x i).prob h (0 : Fin 2) = 1 / 2 := by
    fin_cases i
    · exact hu.1
    · exact hu.2
  have hs := strat_sum _ (x i) h
  fin_cases a
  · exact hi
  · change (x i).prob h (1 : Fin 2) = 1 / 2
    linarith

/-! ### Step 4: value bounds -/

theorem SPost : SPosteriorStatement := P4.BayesSpine.main_result.2.2.2.1
theorem SKer : SKernelStatement := P4.BayesSpine.main_result.2.2.1
theorem SVal : SValueStatement := P4.Value.main_result.1
theorem SGap : SGapStatement := P4.Value.main_result.2.1

theorem delta_eq : ((ISF.G.δ : ℚ) : ℝ) = 1 / 2 := by
  show ((1 / 2 : ℚ) : ℝ) = 1 / 2
  norm_num

theorem u_sum (b : ISF.G.OppAction (0 : Fin 2)) :
    ((ISF.G.u (0 : Fin 2) (ISF.G.join (0 : Fin 2) (0 : Fin 2) b) : ℚ) : ℝ)
      + ((ISF.G.u (0 : Fin 2) (ISF.G.join (0 : Fin 2) (1 : Fin 2) b) : ℚ) : ℝ) = 1 := by
  have hb : b ⟨1, by decide⟩ = (0 : Fin 2) ∨ b ⟨1, by decide⟩ = (1 : Fin 2) := by
    rcases Fin.exists_fin_two.mp ⟨b ⟨1, by decide⟩, rfl⟩ with h | h
    · exact Or.inl h
    · exact Or.inr h
  simp only [Game.join, payoff]
  rcases hb with hb | hb <;> simp [hb]

theorem claimA (x : Profile ISF.G) (σ : Strategy ISF.G (0 : Fin 2)) (P : ISF.G.History → Prop)
    (hP : ∀ g e, P g → P (g ++ [e])) (hσ : ∀ g a, P g → σ.prob g a = 1 / 2) :
    ∀ N g, P g → ISF.VN x (0 : Fin 2) σ N g = (1 - (1 / 2 : ℝ) ^ N) / 2 := by
  intro N
  induction N with
  | zero => intro g _; simp [Instance.VN]
  | succ N ih =>
    intro g hg
    have hpred := (SPost ISF ISF_valid x (0 : Fin 2) g).2.2.2
    rw [Instance.VN, sum_act, hσ g _ hg, hσ g _ hg, delta_eq, ← mul_add,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun b => ISF.pred x (0 : Fin 2) g b *
      (1 / 2 * (1 / 2) * 2 + 1 / 2 * ((1 - (1 / 2 : ℝ) ^ N) / 2) * 2)) (fun b _ => by
        rw [ih _ (hP _ _ hg), ih _ (hP _ _ hg)]
        linear_combination (ISF.pred x (0 : Fin 2) g b * (1 / 2)) * u_sum b)]
    rw [← Finset.sum_mul, hpred]
    ring

/-- The deviation: action `0` at the root, uniform elsewhere. -/
def rho : Strategy ISF.G (0 : Fin 2) where
  prob h a := match h with
    | [] => if a = (0 : Fin 2) then 1 else 0
    | _ :: _ => 1 / 2
  nonneg := by
    intro h a
    rcases h with _ | _
    · dsimp only; split_ifs <;> norm_num
    · dsimp only; norm_num
  sum_one := by
    intro h
    rw [sum_act]
    rcases h with _ | _
    · simp
    · norm_num

/-- The opponent action `b₀` (column plays `0`). -/
abbrev b0 : ISF.G.OppAction (0 : Fin 2) := copyOut GMP (0 : Fin 2) 0

theorem b0_val (j : ISF.G.Opp (0 : Fin 2)) : (b0 j).val = 0 := by
  obtain ⟨⟨n, hn⟩, _⟩ := j
  have : n = 0 ∨ n = 1 := by
    change n < 2 at hn
    omega
  rcases this with rfl | rfl <;>
    simp [b0, copyOut, Game.decodeOpp, Game.decodeAct, nth, listOf, other, Game.decodePlayer]

theorem pred_b0 (x : Profile ISF.G) (hx1 : (x (1 : Fin 2)).prob [] (0 : Fin 2) = 1 / 2) :
    35 / 64 ≤ ISF.pred x (0 : Fin 2) [] b0 := by
  have hpost := SPost ISF ISF_valid x (0 : Fin 2) []
  have hker := fun t => SKer ISF x (0 : Fin 2) t []
  have hle1 : ∀ t, ISF.kernel x (0 : Fin 2) t [] b0 ≤ 1 := fun t => by
    have := Finset.single_le_sum (fun b _ => (hker t).1 b) (Finset.mem_univ b0)
    rw [(hker t).2] at this
    exact this
  have hsumm : Summable (fun t => ISF.posterior x (0 : Fin 2) [] t *
      ISF.kernel x (0 : Fin 2) t [] b0) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (hpost.1 t) ((hker t).1 b0))
      (fun t => mul_le_of_le_one_right (hpost.1 t) (hle1 t)) hpost.2.1.summable
  have h2 := hsumm.le_tsum 2 (fun j _ => mul_nonneg (hpost.1 j) ((hker j).1 b0))
  have hlik : ∀ t, ISF.lik x (0 : Fin 2) t [] = 1 := by
    intro t
    simp [Instance.lik]
  have hZ : ISF.Z x (0 : Fin 2) [] = 1 := by
    unfold Instance.Z
    simp only [hlik, mul_one]
    exact (ISF_valid.w_sum (0 : Fin 2)).tsum_eq
  have hp2 : ISF.posterior x (0 : Fin 2) [] 2 = 7 / 8 := by
    unfold Instance.posterior
    rw [hlik, hZ]
    show ((7 / 8 : ℚ) : ℝ) * 1 / 1 = 7 / 8
    norm_num
  have hk : 5 / 8 ≤ ISF.kernel x (0 : Fin 2) 2 [] b0 := by
    change 5 / 8 ≤ (ISF.tree (0 : Fin 2) 0 []).eval x b0
    simp only [ISF, DTree.eval, copyTree]
    rw [Fin.sum_univ_two]
    have e0 : (x (other GMP (0 : Fin 2))).prob [] 0 = 1 / 2 := hx1
    have n1 : 0 ≤ (x (other GMP (0 : Fin 2))).prob [] 1 *
        (if b0 = copyOut GMP (0 : Fin 2) ((1 : Fin 2) : ℕ) then (1 : ℝ) else 0) :=
      mul_nonneg ((x _).nonneg _ _) (by split_ifs <;> norm_num)
    have i0 : (if b0 = copyOut GMP (0 : Fin 2) ((0 : Fin 2) : ℕ) then (1 : ℝ) else 0) = 1 :=
      ite_eq_left_iff.mpr (fun h => (h rfl).elim)
    have iT : (if True then (1 : ℝ) else 0) = 1 := by simp
    rw [i0, e0, iT]
    push_cast
    linarith
  unfold Instance.pred
  rw [hp2] at h2
  nlinarith

theorem u_b0 : ((ISF.G.u (0 : Fin 2) (ISF.G.join (0 : Fin 2) (0 : Fin 2) b0) : ℚ) : ℝ) = 1 := by
  have hb : b0 ⟨1, by decide⟩ = (0 : Fin 2) := Fin.ext (b0_val _)
  simp only [Game.join, payoff]
  simp [hb]

theorem rho_value (x : Profile ISF.G) (hx1 : (x (1 : Fin 2)).prob [] (0 : Fin 2) = 1 / 2) :
    133 / 256 ≤ ISF.VN x (0 : Fin 2) rho 7 [] := by
  have hpost := SPost ISF ISF_valid x (0 : Fin 2) []
  have hA : ∀ e, ISF.VN x (0 : Fin 2) rho 6 ([] ++ [e]) = (1 - (1 / 2 : ℝ) ^ 6) / 2 := fun e =>
    claimA x rho (fun g => g ≠ []) (fun g e _ => by simp) (fun g a hg => by
      rcases g with _ | _
      · exact (hg rfl).elim
      · rfl) 6 _ (by simp)
  have r0 : rho.prob [] (0 : Fin 2) = 1 := by simp [rho]
  have r1 : rho.prob [] (1 : Fin 2) = 0 := by simp [rho]
  rw [Instance.VN, sum_act, r0, r1, zero_mul, add_zero, one_mul, delta_eq]
  simp only [hA, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hpost.2.2.2]
  have hsingle := Finset.single_le_sum
    (f := fun b => ISF.pred x (0 : Fin 2) [] b *
      ((1 - 1 / 2) * ((ISF.G.u (0 : Fin 2) (ISF.G.join (0 : Fin 2) (0 : Fin 2) b) : ℚ) : ℝ)))
    (fun b _ => mul_nonneg (hpost.2.2.1 b) (mul_nonneg (by norm_num)
      (by exact_mod_cast ISF.G.u_nonneg _ _))) (Finset.mem_univ b0)
  have hp := pred_b0 x hx1
  norm_num at hsingle ⊢
  have hu1 : ((payoff (0 : Fin 2) (GMP.join (0 : Fin 2) (0 : Fin 2) b0) : ℚ) : ℝ) = 1 := u_b0
  rw [hu1] at hsingle
  linarith

/-! ### Step 5: conclusion -/

theorem main (x : Profile ISF.G) (hx : x.IsStagewiseNash) : x ∉ ISF.Sol eTol := by
  intro hsol
  have hu := uniform_all x hx
  have hd := hsol (0 : Fin 2) []
  have hgap := ((SGap ISF ISF_valid x (0 : Fin 2) []).2 ((eTol : ℚ) : ℝ)).1 hd rho
  obtain ⟨vr, hvr, -, -, hvrN⟩ := SVal ISF ISF_valid x (0 : Fin 2) rho []
  obtain ⟨vx, hvx, -, -, hvxN⟩ := SVal ISF ISF_valid x (0 : Fin 2) (x (0 : Fin 2)) []
  rw [hvr, hvx, ← EReal.coe_add, EReal.coe_le_coe_iff] at hgap
  have h1 := (hvrN 7).2.1
  have h2 := (hvxN 7).2.2
  have hA := claimA x (x (0 : Fin 2)) (fun _ => True) (fun _ _ _ => trivial)
    (fun g a _ => hu 0 g a) 7 [] trivial
  have hB := rho_value x (hu 1 [] 0)
  rw [delta_eq, hA] at h2
  have he : ((eTol : ℚ) : ℝ) = 1 / 128 := by
    unfold eTol
    norm_num
  rw [he] at hgap
  norm_num at h2
  linarith

end

end StageIndependentFailsProof

theorem cpos_stage_independent_fails : CStageIndependentFailsStatement (L.Fam θ) := by
  obtain ⟨p, hp⟩ :=
    P4.Representations.Proof.representation.1 StageIndependentFailsProof.ISF
  refine ⟨p, ?_, ?_⟩
  · change (decodeInstance p).Valid ∧ L.gameOK (decodeInstance p).G ∧
      L.weightOK (decodeInstance p).G (decodeInstance p).w ∧
      ∀ (i : (decodeInstance p).G.Player) (n : ℕ), (decodeInstance p).w i (n + 2) ≠ 0 →
        ∀ h, L.treeOK θ (decodeInstance p).G i n h ((decodeInstance p).tree i n h)
    rw [hp]
    exact StageIndependentFailsProof.ISF_mem
  · rw [hp]
    exact StageIndependentFailsProof.main

namespace StageFailsNonemptyProof

noncomputable section

open scoped BigOperators

/-- Matching-pennies rewards. -/
def mpU (i : Fin 2) (a : Fin 2 → Fin 2) : ℚ :=
  if i.val = 0 then (if (a 0).val = (a 1).val then 1 else 0)
  else (if (a 0).val = (a 1).val then 0 else 1)

/-- Matching pennies at discount `1/2`. -/
abbrev mpGame : Game where
  k := 2
  two_le_k := le_rfl
  nA := fun _ => 2
  two_le_nA := fun _ => le_rfl
  u := mpU
  u_nonneg := by
    intro i a
    unfold mpU
    split_ifs <;> norm_num
  u_le_one := by
    intro i a
    unfold mpU
    split_ifs <;> norm_num
  δ := 1 / 2
  δ_nonneg := by norm_num
  δ_lt_one := by norm_num

def P0 : mpGame.Player := (0 : Fin 2)
def P1 : mpGame.Player := (1 : Fin 2)
def a0 : mpGame.Act P0 := (0 : Fin 2)
def a1 : mpGame.Act P0 := (1 : Fin 2)

theorem sum_act (f : mpGame.Act P0 → ℝ) : ∑ a, f a = f a0 + f a1 := Fin.sum_univ_two f

theorem sum_joint (f : mpGame.JointAction → ℝ) :
    ∑ a, f a = f ((piFinTwoEquiv fun _ => Fin 2).symm ((0 : Fin 2), (0 : Fin 2)))
      + f ((piFinTwoEquiv fun _ => Fin 2).symm ((0 : Fin 2), (1 : Fin 2)))
      + f ((piFinTwoEquiv fun _ => Fin 2).symm ((1 : Fin 2), (0 : Fin 2)))
      + f ((piFinTwoEquiv fun _ => Fin 2).symm ((1 : Fin 2), (1 : Fin 2))) := by
  change ∑ a : Fin 2 → Fin 2, f a = _
  rw [← Equiv.sum_comp (piFinTwoEquiv fun _ => Fin 2).symm, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  ring

theorem u_sum (b : mpGame.OppAction P0) :
    ((mpGame.u P0 (mpGame.join P0 a0 b) : ℚ) : ℝ) + ((mpGame.u P0 (mpGame.join P0 a1 b) : ℚ) : ℝ)
      = 1 := by
  change ((mpU (0 : Fin 2) (mpGame.join P0 a0 b) : ℚ) : ℝ)
    + ((mpU (0 : Fin 2) (mpGame.join P0 a1 b) : ℚ) : ℝ) = 1
  simp [mpU, Game.join, P0, a0, a1]
  have := (b ⟨(1 : Fin 2), by decide⟩).isLt
  split_ifs <;> norm_num <;> omega

theorem prod_pl (f : mpGame.Player → ℝ) : ∏ j, f j = f P0 * f P1 := Fin.prod_univ_two f

theorem pay0 (σ : (j : mpGame.Player) → mpGame.Act j → ℝ) :
    mpGame.stagePayoff P0 σ
      = σ P0 (0 : Fin 2) * σ P1 (0 : Fin 2) + σ P0 (1 : Fin 2) * σ P1 (1 : Fin 2) := by
  unfold Game.stagePayoff
  rw [sum_joint]
  simp [mpU, P0, P1, piFinTwoEquiv]
  rw [prod_pl, prod_pl]
  rfl

theorem pay1 (σ : (j : mpGame.Player) → mpGame.Act j → ℝ) :
    mpGame.stagePayoff P1 σ
      = σ P0 (0 : Fin 2) * σ P1 (1 : Fin 2) + σ P0 (1 : Fin 2) * σ P1 (0 : Fin 2) := by
  unfold Game.stagePayoff
  rw [sum_joint]
  simp [mpU, P0, P1, piFinTwoEquiv]
  rw [prod_pl, prod_pl]
  rfl

theorem stageNash_unif (σ : (j : mpGame.Player) → mpGame.Act j → ℝ)
    (hσ : mpGame.IsStageNash σ) : ∀ j a, σ j a = 1 / 2 := by
  obtain ⟨hnn, hsum, hdev⟩ := hσ
  have s0 : σ P0 (0 : Fin 2) + σ P0 (1 : Fin 2) = 1 := by
    have := hsum P0; rwa [Fin.sum_univ_two] at this
  have s1 : σ P1 (0 : Fin 2) + σ P1 (1 : Fin 2) = 1 := by
    have := hsum P1; rwa [Fin.sum_univ_two] at this
  have n00 := hnn P0 (0 : Fin 2)
  have n01 := hnn P0 (1 : Fin 2)
  have n10 := hnn P1 (0 : Fin 2)
  have n11 := hnn P1 (1 : Fin 2)
  have hP : P1 ≠ P0 := by decide
  have pure (c : Fin 2) : (∀ a : Fin 2, (0 : ℝ) ≤ if a = c then 1 else 0) ∧
      ∑ a : Fin 2, (if a = c then (1 : ℝ) else 0) = 1 := by
    refine ⟨fun a => by split_ifs <;> norm_num, by simp⟩
  have d (i : mpGame.Player) (c : Fin 2) :=
    hdev i (fun a : Fin 2 => if a = c then (1 : ℝ) else 0) (pure c).1 (pure c).2
  have d1 := d P0 0
  have d2 := d P0 1
  have d3 := d P1 0
  have d4 := d P1 1
  rw [pay0, pay0] at d1 d2
  rw [pay1, pay1] at d3 d4
  have hP' : P0 ≠ P1 := by decide
  simp [Function.update_of_ne hP, Function.update_of_ne hP'] at d1 d2 d3 d4
  have hq : σ P1 (0 : Fin 2) = 1 / 2 := by
    rcases lt_trichotomy (σ P1 (0 : Fin 2)) (1 / 2) with h | h | h
    · have hp : σ P0 (0 : Fin 2) = 0 := by nlinarith
      nlinarith
    · exact h
    · have hp : σ P0 (1 : Fin 2) = 0 := by nlinarith
      nlinarith
  have hp : σ P0 (0 : Fin 2) = 1 / 2 := by
    rw [hq] at d3 d4
    nlinarith
  have key : ∀ (j : Fin 2) (a : Fin 2), σ j a = 1 / 2 := by
    intro j a
    fin_cases j <;> fin_cases a
    · exact hp
    · change σ P0 (1 : Fin 2) = 1 / 2; linarith
    · exact hq
    · change σ P1 (1 : Fin 2) = 1 / 2; linarith
  exact key

theorem unif (x : Profile mpGame) (hx : x.IsStagewiseNash) :
    ∀ j h a, (x j).prob h a = 1 / 2 := fun j h a => stageNash_unif _ (hx h) j a

theorem gameOK_mp : gameOK mpGame := by
  let G := mpGame
  refine ⟨rfl, fun _ => by change 2 ≤ 3; decide, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · change CoreIndiff G i
    change Fin 2 at i
    fin_cases i
    · intro a00 a01 a10 a11 h00 h00' h01 h01' h10 h10' h11 h11'
      change (a00 (1 : Fin 2)).val = 0 at h00'
      change (a01 (1 : Fin 2)).val = 1 at h01'
      change (a10 (1 : Fin 2)).val = 0 at h10'
      change (a11 (1 : Fin 2)).val = 1 at h11'
      change mpU 0 a00 + mpU 0 a01 = mpU 0 a10 + mpU 0 a11
      change (a00 (0 : Fin 2)).val = 0 at h00
      change (a01 (0 : Fin 2)).val = 0 at h01
      change (a10 (0 : Fin 2)).val = 1 at h10
      change (a11 (0 : Fin 2)).val = 1 at h11
      norm_num [mpU, h00, h00', h01, h01', h10, h10', h11, h11']
    · intro a00 a01 a10 a11 h00 h00' h01 h01' h10 h10' h11 h11'
      have hother : other G (1 : Fin 2) = (0 : Fin 2) := by
        apply Fin.ext
        change (1 + 1) % 2 = 0
        decide
      change (a00 (other G (1 : Fin 2))).val = 0 at h00'
      change (a01 (other G (1 : Fin 2))).val = 1 at h01'
      change (a10 (other G (1 : Fin 2))).val = 0 at h10'
      change (a11 (other G (1 : Fin 2))).val = 1 at h11'
      rw [hother] at h00' h01' h10' h11'
      change mpU 1 a00 + mpU 1 a01 = mpU 1 a10 + mpU 1 a11
      change (a00 (1 : Fin 2)).val = 0 at h00
      change (a01 (1 : Fin 2)).val = 0 at h01
      change (a10 (1 : Fin 2)).val = 1 at h10
      change (a11 (1 : Fin 2)).val = 1 at h11
      norm_num [mpU, h00, h00', h01, h01', h10, h10', h11, h11']
  · intro a _ _ ha
    have hlt : (a (other G i)).val < 2 := (a (other G i)).isLt
    exact (hlt.ne ha).elim
  · intro a _ _ _ ha
    have hlt : (a i).val < 2 := (a i).isLt
    exact (hlt.ne ha).elim
  · intro a _ _ ha
    have hlt : (a i).val < 2 := (a i).isLt
    exact (hlt.ne ha).elim

/-- Prior weights: peer `1/16`, noise `1/16`, tree `7/8`. -/
def wts : ℕ → ℚ
  | 0 => 1 / 16
  | 1 => 1 / 16
  | 2 => 7 / 8
  | _ => 0

theorem wts_tail (t : ℕ) (ht : 3 ≤ t) : wts t = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm]
  rfl

/-- The witness instance. -/
abbrev instSF : Instance where
  G := mpGame
  w := fun _ => wts
  tailMod := fun _ _ => 3
  tree := fun i _ h => .coin (1 / 4) (by norm_num) (copyTree mpGame i h) (.leaf (copyOut mpGame i 0))

theorem valid : instSF.Valid := by
  constructor
  · intro i t
    change 0 ≤ wts t
    rcases t with _ | _ | _ | t
    all_goals norm_num [wts]
  · intro i
    change HasSum (fun t => (wts t : ℝ)) 1
    have hs : HasSum (fun t => (wts t : ℝ)) (∑ t ∈ Finset.range 3, (wts t : ℝ)) :=
      hasSum_sum_of_ne_finset_zero (fun t ht => by
        rw [wts_tail t (by simpa using ht), Rat.cast_zero])
    convert hs using 1
    norm_num [Finset.sum_range_succ, wts]
  · intro i
    change (1 : ℚ) / 16 ≤ wts 0
    norm_num [wts]
  · intro i
    change (1 : ℚ) / 16 ≤ wts 1
    norm_num [wts]
  · intro i
    change (1 : ℝ) / 16 ≤ ∑' t, (wts (t + 2) : ℝ)
    rw [tsum_eq_single 0]
    · norm_num [wts]
    · intro t ht
      rw [wts_tail (t + 2) (by omega), Rat.cast_zero]
  · intro i n
    change ∑' t, (wts (t + 3) : ℝ) ≤ (1 / 2 : ℝ) ^ n
    simp_rw [wts_tail _ (Nat.le_add_left 3 _), Rat.cast_zero]
    simpa only [tsum_zero] using (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)

theorem mem (p : ℕ → ℕ) (hp : decodeInstance p = instSF) : p ∈ L.Fam θ := by
  change (decodeInstance p).Valid ∧ L.gameOK (decodeInstance p).G ∧
    L.weightOK (decodeInstance p).G (decodeInstance p).w ∧
    ∀ i n, (decodeInstance p).w i (n + 2) ≠ 0 →
      ∀ h, L.treeOK θ (decodeInstance p).G i n h ((decodeInstance p).tree i n h)
  rw [hp]
  refine ⟨valid, gameOK_mp, fun _ => wts_tail, ?_⟩
  intro i n _ h
  left
  refine ⟨1 / 4, by norm_num, .leaf (copyOut mpGame i 0), rfl, ?_, trivial, by simp [curDepth]⟩
  simp [θ]
  norm_num

/-- The leaf output of the tree type. -/
def b0 : instSF.G.OppAction P0 := copyOut mpGame P0 0

theorem post_nil (x : Profile instSF.G) (t : ℕ) :
    instSF.posterior x P0 [] t = (wts t : ℝ) := by
  have hlik : ∀ t, instSF.lik x P0 t [] = 1 := fun t => by simp [Instance.lik]
  have hZ : instSF.Z x P0 [] = 1 := by
    simp only [Instance.Z, hlik, mul_one]
    exact (valid.w_sum P0).tsum_eq
  simp only [Instance.posterior, hlik, hZ, mul_one, div_one]

theorem pred_b0 (x : Profile instSF.G) (hu : ∀ j h a, (x j).prob h a = 1 / 2) :
    (35 / 64 : ℝ) ≤ instSF.pred x P0 [] b0 := by
  unfold Instance.pred
  have hfun : (fun t => instSF.posterior x P0 [] t * instSF.kernel x P0 t [] b0)
      = fun t => (wts t : ℝ) * instSF.kernel x P0 t [] b0 := funext fun t => by rw [post_nil]
  rw [hfun]
  rw [tsum_eq_sum (s := Finset.range 3) (fun t ht => by
    rw [wts_tail t (by simpa using ht)]; simp)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hk := fun t => (P4.BayesSpine.main_result.2.2.1 instSF x P0 t []).1 b0
  have h2 : (5 / 8 : ℝ) ≤ instSF.kernel x P0 2 [] b0 := by
    change (5 / 8 : ℝ) ≤ (DTree.coin (1 / 4) (by norm_num) (copyTree mpGame P0 [])
      (.leaf (copyOut mpGame P0 0))).eval x b0
    have hc : (1 / 2 : ℝ) ≤ (copyTree mpGame P0 []).eval x b0 := by
      unfold copyTree
      rw [DTree.eval]
      calc (1 / 2 : ℝ) = (x (other mpGame P0)).prob [] ⟨0, Nat.zero_lt_two⟩ *
            DTree.eval x (DTree.leaf (copyOut mpGame P0 0)) b0 := by
              rw [hu]; simp [DTree.eval, b0]
        _ ≤ _ := Finset.single_le_sum
              (f := fun a => (x (other mpGame P0)).prob [] a *
                DTree.eval x (DTree.leaf (copyOut mpGame P0 a.val)) b0)
              (fun a _ => mul_nonneg ((x _).nonneg _ _) (by
                simp only [DTree.eval]; split_ifs <;> norm_num)) (Finset.mem_univ _)
    simp only [DTree.eval]
    split_ifs with hb
    · push_cast
      linarith
    · exact absurd rfl hb
  norm_num [wts]
  nlinarith [hk 0, hk 1, h2]

theorem hδ : ((instSF.G.δ : ℚ) : ℝ) = 1 / 2 := by norm_num

theorem VN_unif (x : Profile instSF.G) (S : instSF.G.History → Prop)
    (hS : ∀ h c, S h → S (h ++ [c])) (ρ : Strategy instSF.G P0)
    (hρ : ∀ h a, S h → ρ.prob h a = 1 / 2) :
    ∀ N h, S h → instSF.VN x P0 ρ N h = (1 - (1 / 2 : ℝ) ^ N) / 2 := by
  intro N
  induction N with
  | zero => intro h _; simp [Instance.VN]
  | succ N ih =>
    intro h hh
    rw [Instance.VN]
    have hsum := (P4.BayesSpine.main_result.2.2.2.1 instSF valid x P0 h).2.2.2
    rw [sum_act]
    simp only [hρ h _ hh, ih _ (hS _ _ hh)]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    trans ∑ b, instSF.pred x P0 h b * (1 / 4 + (1 - (1 / 2 : ℝ) ^ N) / 4)
    · refine Finset.sum_congr rfl fun b _ => ?_
      have := u_sum b
      simp only at this
      push_cast at this ⊢
      linear_combination (instSF.pred x P0 h b / 4) * this
    · rw [← Finset.sum_mul, hsum]
      ring

/-- The profitable continuation: at the root play the action matching the leaf `b0`, and
follow `x 0` elsewhere. -/
def astar : instSF.G.Act P0 := b0 ⟨P1, by decide⟩

def rhoStar (x : Profile instSF.G) : Strategy instSF.G P0 where
  prob h a := match h with
    | [] => if a = astar then 1 else 0
    | c :: t => (x P0).prob (c :: t) a
  nonneg h a := by
    rcases h with _ | ⟨c, t⟩
    · dsimp only; split_ifs <;> norm_num
    · exact (x P0).nonneg _ a
  sum_one h := by
    rcases h with _ | ⟨c, t⟩
    · simp
    · exact (x P0).sum_one _

theorem u_star : ((instSF.G.u P0 (instSF.G.join P0 astar b0) : ℚ) : ℝ) = 1 := by
  change ((mpU (0 : Fin 2) (mpGame.join P0 astar b0) : ℚ) : ℝ) = 1
  simp [mpU, Game.join, P0, astar, P1]

theorem VN_star (x : Profile instSF.G) (hu : ∀ j h a, (x j).prob h a = 1 / 2) (N : ℕ) :
    35 / 128 + (1 - (1 / 2 : ℝ) ^ N) / 4 ≤ instSF.VN x P0 (rhoStar x) (N + 1) [] := by
  have hc : ∀ c, instSF.VN x P0 (rhoStar x) N ([] ++ [c]) = (1 - (1 / 2 : ℝ) ^ N) / 2 := by
    intro c
    refine VN_unif x (fun h => h ≠ []) (fun h c _ => by simp) (rhoStar x) ?_ N _ (by simp)
    intro h a hh
    rcases h with _ | ⟨c, t⟩
    · exact absurd rfl hh
    · exact hu P0 _ a
  have hsum := (P4.BayesSpine.main_result.2.2.2.1 instSF valid x P0 []).2.2.2
  have hnn := (P4.BayesSpine.main_result.2.2.2.1 instSF valid x P0 []).2.2.1
  have hstar : (rhoStar x).prob [] astar = 1 := by simp [rhoStar]
  rw [Instance.VN, Finset.sum_eq_single astar (fun a _ ha => by simp [rhoStar, ha]) (by simp),
    hstar, one_mul]
  simp only [hc]
  have hle : instSF.pred x P0 [] b0 * ((instSF.G.u P0 (instSF.G.join P0 astar b0) : ℚ) : ℝ)
      ≤ ∑ b, instSF.pred x P0 [] b * ((instSF.G.u P0 (instSF.G.join P0 astar b) : ℚ) : ℝ) :=
    Finset.single_le_sum
      (f := fun b => instSF.pred x P0 [] b * ((instSF.G.u P0 (instSF.G.join P0 astar b) : ℚ) : ℝ))
      (fun b _ => mul_nonneg (hnn b) (by exact_mod_cast instSF.G.u_nonneg _ _))
      (Finset.mem_univ _)
  rw [u_star, mul_one] at hle
  have hp := pred_b0 x hu
  calc 35 / 128 + (1 - (1 / 2 : ℝ) ^ N) / 4
      ≤ 1 / 2 * ∑ b, instSF.pred x P0 [] b * ((instSF.G.u P0 (instSF.G.join P0 astar b) : ℚ) : ℝ)
        + (1 - (1 / 2 : ℝ) ^ N) / 4 * ∑ b, instSF.pred x P0 [] b := by
        rw [hsum]; linarith
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        push_cast
        ring

theorem stage_fails (x : Profile instSF.G) (hx : x.IsStagewiseNash) : x ∉ instSF.Sol eTol := by
  intro hsol
  have hu := unif x hx
  have hd := hsol P0 []
  rw [(P4.Value.main_result.2.1 instSF valid x P0 []).2] at hd
  have h1 := hd (rhoStar x)
  have h2 : instSF.V x P0 (x P0) [] ≤ ((1 / 2 : ℝ) : EReal) := by
    unfold Instance.V
    refine iSup_le fun N => EReal.coe_le_coe_iff.2 ?_
    rw [VN_unif x (fun _ => True) (fun _ _ _ => trivial) (x P0) (fun h a _ => hu P0 h a) N []
      trivial]
    have : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
    linarith
  have h3 : ((66 / 128 : ℝ) : EReal) ≤ instSF.V x P0 (rhoStar x) [] := by
    unfold Instance.V
    refine le_iSup_of_le 6 (EReal.coe_le_coe_iff.2 ?_)
    have := VN_star x hu 5
    norm_num at this ⊢
    linarith
  have h4 := h3.trans (h1.trans (add_le_add h2 le_rfl))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h4
  norm_num [eTol] at h4

end

end StageFailsNonemptyProof

theorem cpos_stage_fails_nonempty : CStageFailsNonemptyStatement := by
  obtain ⟨p, hp⟩ := P4.Representations.Proof.representation.1 StageFailsNonemptyProof.instSF
  have hmem := StageFailsNonemptyProof.mem p hp
  have hne := P4.Existence.main_result.2.1 p (L.Fam_subset_MAIN θ hmem) eTol
    (by norm_num [eTol]) le_rfl
  refine ⟨p, hmem, ?_, hne, ?_⟩
  · rw [hp]
  · rw [hp]
    exact StageFailsNonemptyProof.stage_fails

theorem main_result : CPosStatement :=
  by
  obtain ⟨c, h1, h2, h3⟩ := cpos_algorithm
  exact And.intro ⟨c, And.intro (And.intro h1 (And.intro h2 cpos_stage_independent_fails)) h3⟩ cpos_stage_fails_nonempty

end P4.PositiveSide
