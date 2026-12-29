import Library.P4.Hard.ExactCells
import Library.P4.Upper.TreeReduction

namespace P4.RegularizedSolutionsAreAnEffectiveZeroSet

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
  (1 / 128) * (1 - (I.G.δ : ℝ)) * post I z i h 1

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
      (1 / 128) * (1 - (((decodeInstance p).G).δ : ℝ)) * (decodeInstance p).posterior x i h 1 ∧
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
  times (times (exactBound (Fraction.inv (Fraction.nat 128))) (remB p)) (pb p q v 1)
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
  simpa only [bonus, bonusB, Gp, Ip, Fraction.value_inv, Fraction.value_nat, Nat.cast_ofNat, one_div] using
    ((constG (Fraction.inv (Fraction.nat 128)) (by simp)).mul (remG p)).mul (postG hp hz hq i h 1)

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
  have res := Program.map₂ prim_times (Program.map₂ prim_times (Program.constant (exactBound (Fraction.inv (Fraction.nat 128))))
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

end P4.RegularizedSolutionsAreAnEffectiveZeroSet

