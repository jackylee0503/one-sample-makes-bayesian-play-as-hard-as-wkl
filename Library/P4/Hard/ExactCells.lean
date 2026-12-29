import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value
import Library.P4.Model.OracleCodes
import Library.P4.Model.WeihrauchPreorder
import Library.P4.Reflective.ROTotalTotality
import Library.P4.Model.Representations
import Library.P4.Model.Bellman
import Library.P4.Upper.Existence


namespace P4.ExactCells

/-!
# ExactCells — the exact cells: `WKL ≤W Sol_0` on `D_0` and on `D_1`, without a single policy sample

The lower halves of `P4.BCellDegreeStatement 0 0 Cal.wkl` and `P4.BCellDegreeStatement 1 0 Cal.wkl`
are stated with the frozen objects `Cal.wkl.problem`, `SolProblem`, `D`.  The first conjunct is the
sharper form given by the proof: the encoder's instances lie in `D00`, the part of `D_0` whose
trees have no policy-sample node at all (leaves and rational coins only), so the hardness of the
exact cells does not come from reflective sampling.  It also carries the decoder clause of ST.10:
the decoder reads one coordinate per output bit at precision `1/4`, and that coordinate is exactly
a vertex in every exact solution once the race is decided.
-/

open P4

/-- Names in `D_0` none of whose trees (any player, any type index, any history) contains a
policy-sample node. -/
def D00 : Set (ℕ → ℕ) :=
  {p | p ∈ D 0 ∧ ∀ (i : (decodeInstance p).G.Player) (n : ℕ) (h : (decodeInstance p).G.History),
    ((decodeInstance p).tree i n h).sampleDepth = 0}

/-- The row player of a game (player `0`, through the total decoder). -/
def rowOf (G : Game) : G.Player := G.decodePlayer 0

/-- Action `1` of the row player (through the total decoder). -/
def actOne (G : Game) : G.Act (rowOf G) := G.decodeAct (rowOf G) 1

/-- `dead(τ, s)` for the set of strings with membership name `p`: no string of the set extends
`τ` by exactly `s` symbols. -/
def Dead (p : ℕ → ℕ) (τ : List Bool) (s : ℕ) : Prop :=
  ∀ ρ : List Bool, τ <+: ρ → ρ.length = τ.length + s → p (Encodable.encode ρ) ≠ 1

/-- The race at `σ` is decided against the child `σ·c`: at some stage `σ·c` is dead and the other
child is not.  On prefix-closed sets this is `s_c(σ) < s_{¬c}(σ)` (with `s_{¬c}(σ) = ∞` allowed). -/
def DiesFirst (p : ℕ → ℕ) (σ : List Bool) (c : Bool) : Prop :=
  ∃ s, Dead p (σ ++ [c]) s ∧ ¬ Dead p (σ ++ [!c]) s

/-- The first `n` output bits of a decoder output `q`, as a binary string. -/
def outPrefix (q : ℕ → ℕ) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => decide (q i = 1)

/-- ST.10: explicit oracle codes reduce WKL to exact solutions on the sample-free slice, with the
decoder clause of the row.  `hk` lists the codes of the address histories: `hk k` codes `h_k`, the
address of the string `σ_k` with `k = Encodable.encode σ_k`.  For every promised tree name `p` and
the instance name `p'` computed by `H0`:

* (vertex) in **every** exact solution `x`, the coordinate `x_row(1 | h_k)` is exactly `0` if the
  child `σ_k·1` dies first and exactly `1` if the child `σ_k·0` dies first;
* (one coordinate per bit, precision `1/4`) for every name `q'` of an exact solution, output bit
  `n` of `K0` is `1` iff the single entry of `q'` answering the query
  `(row, h_k, action 1, precision 2^{-2})`, `σ_k` the string of the earlier output bits, is
  `≥ 1/2`. -/
def ZeroSampleFreeStatement : Prop :=
  ∃ (H0 K0 : OCode) (hk : ℕ → ℕ),
    ReducesVia H0 K0 WKL (SolProblem D00 0) ∧
    ∀ p ∈ WKL.dom, ∀ p', Realizes H0 p p' →
      (∀ x ∈ (decodeInstance p').Sol 0, ∀ σ : List Bool,
        (DiesFirst p σ true →
          (x (rowOf (decodeInstance p').G)).prob
            ((decodeInstance p').G.decodeHist (hk (Encodable.encode σ)))
            (actOne (decodeInstance p').G) = 0) ∧
        (DiesFirst p σ false →
          (x (rowOf (decodeInstance p').G)).prob
            ((decodeInstance p').G.decodeHist (hk (Encodable.encode σ)))
            (actOne (decodeInstance p').G) = 1)) ∧
      (∀ q' ∈ (SolProblem D00 0).sol p', ∀ q, Realizes K0 (pairStream p q') q → ∀ n,
        q n = if (1 / 2 : ℚ) ≤ ratOfNat (q' (queryCode (rowOf (decodeInstance p').G)
                  ((decodeInstance p').G.decodeHist (hk (Encodable.encode (outPrefix q n))))
                  (actOne (decodeInstance p').G) 2))
              then 1 else 0)

/-- B.00.3 ∧ B.10.3 with calibration `Cal.wkl`. -/
def ZeroCellsLowerStatement : Prop :=
  Cal.wkl.problem ≤W SolProblem (D 0) 0 ∧ Cal.wkl.problem ≤W SolProblem (D 1) 0

/-- ST.10 ∧ B.00.3 ∧ B.10.3. -/
def ZeroStatement : Prop :=
  ZeroSampleFreeStatement ∧ ZeroCellsLowerStatement

namespace Proof

open scoped BigOperators
open Encodable

open P4.OracleCodes.Proof (eval_comp eval_pair eval_prec_zero eval_prec_succ)
open P4.Representations.Proof (rat_even rat_odd_neg)

/-- The oracle instructions used by the encoder and decoder need no unbounded search. -/
def SearchFree : OCode → Prop
  | .rfind' _ => False
  | .pair f g | .comp f g | .prec f g => SearchFree f ∧ SearchFree g
  | _ => True

theorem primitiveCode {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : OCode, SearchFree c ∧ ∀ g n, c.eval g n = Part.some (f n) := by
  induction hf with
  | zero => exact ⟨.zero, trivial, fun _ _ => rfl⟩
  | succ => exact ⟨.succ, trivial, fun _ _ => rfl⟩
  | left => exact ⟨.left, trivial, fun _ _ => rfl⟩
  | right => exact ⟨.right, trivial, fun _ _ => rfl⟩
  | pair _ _ ihf ihg =>
    obtain ⟨c, hcf, hc⟩ := ihf
    obtain ⟨d, hdf, hd⟩ := ihg
    exact ⟨.pair c d, ⟨hcf, hdf⟩, fun g n => by
      rw [eval_pair, hc, hd, Part.bind_some, Part.map_some]⟩
  | comp _ _ ihf ihg =>
    obtain ⟨c, hcf, hc⟩ := ihf
    obtain ⟨d, hdf, hd⟩ := ihg
    exact ⟨.comp c d, ⟨hcf, hdf⟩, fun g n => by rw [eval_comp, hd, Part.bind_some, hc]⟩
  | @prec f step _ _ ihf ihg =>
    obtain ⟨c, hcf, hc⟩ := ihf
    obtain ⟨d, hdf, hd⟩ := ihg
    refine ⟨.prec c d, ⟨hcf, hdf⟩, fun g n => ?_⟩
    rw [← Nat.pair_unpair n]
    generalize n.unpair.1 = a
    generalize n.unpair.2 = k
    simp only [Nat.unpaired, Nat.unpair_pair]
    induction k with
    | zero => exact (eval_prec_zero g c d a).trans (hc g a)
    | succ k ih =>
      rw [eval_prec_succ, ih, Part.bind_some, hd]

/-- A total oracle operation on encoded inputs and outputs. -/
def Effective {α β : Type} [Encodable α] [Encodable β] (f : (ℕ → ℕ) → α → β) : Prop :=
  ∃ c : OCode, SearchFree c ∧ ∀ g a, c.eval g (encode a) = Part.some (encode (f g a))

namespace Effective

theorem pure {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Primrec f) : Effective (fun _ => f) := by
  have h := Primrec.option_casesOn (Primrec.decode (α := α)) (Primrec.const 0)
    ((Primrec.encode.comp hf).comp₂ Primrec₂.right)
  obtain ⟨c, hs, hc⟩ := primitiveCode (Primrec.nat_iff.mp h)
  exact ⟨c, hs, fun g a => by rw [hc]; simp [encodek]⟩

theorem read : Effective (fun g (n : ℕ) => g n) := ⟨.oracle, trivial, fun _ _ => rfl⟩

theorem comp {α β γ : Type} [Encodable α] [Encodable β] [Encodable γ]
    {f : (ℕ → ℕ) → β → γ} {h : (ℕ → ℕ) → α → β}
    (hf : Effective f) (hh : Effective h) : Effective (fun g a => f g (h g a)) := by
  obtain ⟨c, hcf, hc⟩ := hf
  obtain ⟨d, hdf, hd⟩ := hh
  exact ⟨.comp c d, ⟨hcf, hdf⟩, fun g a => by rw [eval_comp, hd, Part.bind_some, hc]⟩

theorem pair {α β γ : Type} [Encodable α] [Encodable β] [Encodable γ]
    {f : (ℕ → ℕ) → α → β} {h : (ℕ → ℕ) → α → γ}
    (hf : Effective f) (hh : Effective h) : Effective (fun g a => (f g a, h g a)) := by
  obtain ⟨c, hcf, hc⟩ := hf
  obtain ⟨d, hdf, hd⟩ := hh
  exact ⟨.pair c d, ⟨hcf, hdf⟩, fun g a => by
    rw [eval_pair, hc, hd, Part.bind_some, Part.map_some]
    rfl⟩

theorem map {α β γ : Type} [Encodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {h : (ℕ → ℕ) → α → β}
    (hf : Primrec f) (hh : Effective h) : Effective (fun g a => f (h g a)) :=
  (pure hf).comp hh

theorem map₂ {α β γ δ : Type} [Encodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
    {f : β → γ → δ} {h : (ℕ → ℕ) → α → β} {j : (ℕ → ℕ) → α → γ}
    (hf : Primrec₂ f) (hh : Effective h) (hj : Effective j) :
    Effective (fun g a => f (h g a) (j g a)) :=
  map hf (hh.pair hj)

theorem natRec {α β : Type} [Encodable α] [Encodable β]
    {base : (ℕ → ℕ) → α → β} {step : (ℕ → ℕ) → α × (ℕ × β) → β}
    (hb : Effective base) (hs : Effective step) :
    Effective (fun g (a : α × ℕ) => Nat.rec (motive := fun _ => β) (base g a.1) (fun n v => step g (a.1, n, v)) a.2) := by
  obtain ⟨b, hbf, hb⟩ := hb
  obtain ⟨s, hsf, hs⟩ := hs
  refine ⟨.prec b s, ⟨hbf, hsf⟩, fun g ⟨a, n⟩ => ?_⟩
  induction n with
  | zero => exact (eval_prec_zero g b s (encode a)).trans (hb g a)
  | succ n ih =>
    change (.prec b s : OCode).eval g (Nat.pair (encode a) (n + 1)) = _
    change (.prec b s : OCode).eval g (Nat.pair (encode a) n) = _ at ih
    rw [eval_prec_succ, ih, Part.bind_some]
    exact hs g (a, n, Nat.rec (base g a) (fun k v => step g (a, k, v)) n)

theorem realizes {f : (ℕ → ℕ) → ℕ → ℕ} (hf : Effective f) :
    ∃ c : OCode, SearchFree c ∧ ∀ g, Realizes c g (f g) := by
  obtain ⟨c, hcf, hc⟩ := hf
  exact ⟨c, hcf, fun g n => Part.eq_some_iff.mp (hc g n)⟩

end Effective

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem primBit : Primrec bit :=
  Primrec.dom_bool bit

/-! ### Finite tree tests -/

def allBelow (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true (fun n v => v && f n)

theorem allBelow_spec (f : ℕ → Bool) (n : ℕ) :
    allBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    change (allBelow f n && f n) = true ↔ _
    simp only [Bool.and_eq_true, ih, Nat.lt_succ_iff]
    exact ⟨fun ⟨h, hn⟩ i hi => (lt_or_eq_of_le hi).elim (h i) (fun e => e ▸ hn),
      fun h => ⟨fun i hi => h i hi.le, h n le_rfl⟩⟩

theorem effectiveAll {α : Type} [Primcodable α]
    {f : (ℕ → ℕ) → α × ℕ → Bool} (hf : Effective f) :
    Effective (fun g (a : α × ℕ) => allBelow (fun i => f g (a.1, i)) a.2) := by
  apply Effective.natRec (base := fun _ (_ : α) => true) (step := fun g a =>
    a.2.2 && f g (a.1, a.2.1))
  · exact Effective.pure (Primrec.const true)
  · exact Effective.map₂ Primrec.and
      (Effective.pure (Primrec.snd.comp Primrec.snd))
      (hf.comp (Effective.pure (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))))

def words : ℕ → List (List Bool) :=
  Nat.rec [[]] (fun _ w => (w.map (false :: ·)) ++ (w.map (true :: ·)))

theorem mem_words (u : List Bool) (n : ℕ) : u ∈ words n ↔ u.length = n := by
  induction n generalizing u with
  | zero => simp [words]
  | succ n ih =>
    change u ∈ (words n).map (false :: ·) ++ (words n).map (true :: ·) ↔ _
    cases u with
    | nil => simp
    | cons b u => cases b <;> simp [ih]

theorem primWords : Primrec words := by
  apply Primrec.nat_rec₁
  exact (Primrec.list_append.comp
    (Primrec.list_map Primrec.snd (Primrec.list_cons.comp₂ (Primrec₂.const false) Primrec₂.right))
    (Primrec.list_map Primrec.snd (Primrec.list_cons.comp₂ (Primrec₂.const true) Primrec₂.right))).to₂

def dead (p : ℕ → ℕ) (s : List Bool) (n : ℕ) : Bool :=
  let w := words n
  allBelow (fun i => !(decide (p (encode (s ++ w.getD i [])) = 1))) w.length

theorem dead_words (p : ℕ → ℕ) (s : List Bool) (n : ℕ) :
    dead p s n = true ↔ ∀ u : List Bool, u.length = n → p (encode (s ++ u)) ≠ 1 := by
  simp only [dead, allBelow_spec, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_words u n).mpr hu)
    simpa [List.getD_eq_getElem, hi] using h i hi
  · intro h i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ ((mem_words _ _).mp (List.getElem_mem hi))

theorem effectiveDead : Effective (fun p (a : List Bool × ℕ) => dead p a.1 a.2) := by
  have query : Primrec (fun a : (List Bool × List (List Bool)) × ℕ =>
      encode (a.1.1 ++ a.1.2.getD a.2 [])) :=
    Primrec.encode.comp (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
      ((Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have test : Primrec (fun x : ℕ => !(decide (x = 1))) :=
    Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
  exact (effectiveAll (Effective.map test (Effective.read.comp (Effective.pure query)))).comp
    (Effective.pure ((Primrec.fst.pair (primWords.comp Primrec.snd)).pair
      (Primrec.list_length.comp (primWords.comp Primrec.snd))))

def tree (p : ℕ → ℕ) : Set (List Bool) := {s | p (encode s) = 1}

def extendible (p : ℕ → ℕ) (s : List Bool) : Prop := ∀ n, dead p s n ≠ true

theorem dead_mono {p : ℕ → ℕ}
    (closed : ∀ s t : List Bool, s <+: t → t ∈ tree p → s ∈ tree p)
    {s : List Bool} {n m : ℕ} (hnm : n ≤ m) (h : dead p s n = true) :
    dead p s m = true := by
  apply (dead_words ..).mpr
  intro u hu hmem
  apply (dead_words ..).mp h (u.take n) (by simp [hu, Nat.min_eq_left hnm])
  exact closed _ _ ⟨u.drop n, by simp [List.append_assoc]⟩ hmem

theorem root_extendible {p : ℕ → ℕ}
    (closed : ∀ s t : List Bool, s <+: t → t ∈ tree p → s ∈ tree p)
    (inf : (tree p).Infinite) : extendible p [] := by
  intro n hn
  have long : ∃ t ∈ tree p, n ≤ (t : List Bool).length := by
    by_contra! h
    apply inf
    refine (List.finite_toSet ((List.range n).flatMap words)).subset ?_
    intro t ht
    exact List.mem_flatMap.mpr ⟨t.length, List.mem_range.mpr (h t ht), (mem_words ..).mpr rfl⟩
  obtain ⟨t, ht, hlen⟩ := long
  apply (dead_words ..).mp hn (t.take n) (by simp [Nat.min_eq_left hlen])
  have htake := closed _ _ ⟨t.drop n, List.take_append_drop n t⟩ ht
  exact htake

theorem extendible_child {p : ℕ → ℕ}
    (closed : ∀ s t : List Bool, s <+: t → t ∈ tree p → s ∈ tree p)
    {s : List Bool} (hs : extendible p s) :
    extendible p (s ++ [false]) ∨ extendible p (s ++ [true]) := by
  unfold extendible
  by_contra! h
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h
  have h₀ := (dead_words ..).mp (dead_mono closed (le_max_left k l) hk)
  have h₁ := (dead_words ..).mp (dead_mono closed (le_max_right k l) hl)
  apply hs (max k l + 1)
  apply (dead_words ..).mpr
  intro u hu
  cases u with
  | nil => simp at hu
  | cons b u =>
    have hlen : u.length = max k l := by simpa using hu
    cases b
    · simpa [List.append_assoc] using h₀ u hlen
    · simpa [List.append_assoc] using h₁ u hlen

theorem extendible_mem {p : ℕ → ℕ} {s : List Bool} (hs : extendible p s) : s ∈ tree p := by
  by_contra hn
  apply hs 0
  apply (dead_words ..).mpr
  intro u hu
  have : u = [] := List.length_eq_zero_iff.mp hu
  simpa [this, tree] using hn

/-- Compare the encoded rational with one half using natural arithmetic. -/
def roundBit (v : ℕ) : Bool :=
  decide (v.unpair.1 % 2 = 0 ∧ v.unpair.2 + 1 ≤ v.unpair.1)

theorem roundBit_spec (v : ℕ) : roundBit v = true ↔ (1 / 2 : ℚ) ≤ ratOfNat v := by
  by_cases h : v.unpair.1 % 2 = 0
  · rw [rat_even h, le_div_iff₀ (by positivity)]
    simp only [roundBit, decide_eq_true_eq, h, true_and]
    have hn : v.unpair.1 = 2 * (v.unpair.1 / 2) := by omega
    constructor
    · intro hv
      have ha : v.unpair.2 + 1 ≤ 2 * (v.unpair.1 / 2) := by omega
      have hb : (v.unpair.2 : ℚ) + 1 ≤ 2 * (↑(v.unpair.1 / 2) : ℚ) := by
        exact_mod_cast ha
      linarith
    · intro hv
      have ha : (v.unpair.2 : ℚ) + 1 ≤ 2 * (↑(v.unpair.1 / 2) : ℚ) := by linarith
      have hb : v.unpair.2 + 1 ≤ 2 * (v.unpair.1 / 2) := by exact_mod_cast ha
      omega
  · have hh : v.unpair.1 % 2 = 1 := by omega
    have hn := rat_odd_neg hh
    rw [roundBit, decide_eq_true_eq]
    have hneg : ¬ (1 / 2 : ℚ) ≤ ratOfNat v := by linarith
    simp only [h, false_and, hneg]

theorem primEven : PrimrecPred (fun n : ℕ => n % 2 = 0) :=
  Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)

theorem primRoundBit : Primrec roundBit := by
  have ha : Primrec (fun v : ℕ => v.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hd : Primrec (fun v : ℕ => v.unpair.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)
  exact (Primrec.and.comp (primEven.decide.comp ha) (Primrec.nat_le.decide.comp hd ha)).of_eq
    (fun _ => by simp only [roundBit, Bool.decide_and])

theorem dead_iff (p : ℕ → ℕ) (s : List Bool) (n : ℕ) :
    dead p s n = true ↔ Dead p s n := by
  rw [dead_words]
  constructor
  · intro h t ht hlen
    obtain ⟨u, rfl⟩ := ht
    exact h u (by simpa using hlen)
  · intro h u hu
    exact h _ ⟨u, rfl⟩ (by simp [hu])

theorem race_exclusive {p : ℕ → ℕ} (hp : tree p ∈ WKLmv.dom)
    {s : List Bool} {b : Bool} (h : DiesFirst p s b) : ¬ DiesFirst p s (!b) := by
  intro h'
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨n, hn', hm'⟩ := h'
  rcases le_total m n with hmn | hnm
  · apply hm'
    rw [Bool.not_not]
    exact (dead_iff ..).mp (dead_mono hp.1 hmn ((dead_iff ..).mpr hm))
  · exact hn ((dead_iff ..).mp (dead_mono hp.1 hnm ((dead_iff ..).mpr hn')))

/-! ### The precision-two decoder -/

def addressCode (k : ℕ) : ℕ :=
  encode ((encode ([0, 0] : List ℕ)) ::
    List.replicate k (encode ([1, 0] : List ℕ)) ++ [encode ([0, 0] : List ℕ)])

theorem primAddressCode : Primrec addressCode := by
  apply Primrec.encode.comp
  apply Primrec.list_cons.comp (Primrec.const _)
  have hrep (a : ℕ) : Primrec (List.replicate · a) := by
    apply (Primrec.nat_rec₁ ([] : List ℕ)
      (f := fun _ xs => a :: xs) (Primrec.list_cons.comp (Primrec.const a) Primrec.snd).to₂).of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (a :: ·) ih
  exact Primrec.list_append.comp (hrep _) (Primrec.const _)

def index (s : List Bool) : ℕ := Nat.pair 0 (Nat.pair (addressCode (encode s)) (Nat.pair 1 2))

def nextBit (g : ℕ → ℕ) (s : List Bool) : Bool := roundBit (g (2 * index s + 1))

def stem (g : ℕ → ℕ) : ℕ → List Bool :=
  Nat.rec [] (fun _ s => s ++ [nextBit g s])

def path (g : ℕ → ℕ) (n : ℕ) : Bool := nextBit g (stem g n)

def readout (g : ℕ → ℕ) (n : ℕ) : ℕ := bit (path g n)

theorem stem_eq (g : ℕ → ℕ) (n : ℕ) : stem g n = outPrefix (readout g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change stem g n ++ [path g n] = _
    rw [outPrefix, List.ofFn_succ']
    rw [List.concat_eq_append]
    change stem g n ++ [path g n] = outPrefix (readout g) n ++ [decide (readout g n = 1)]
    rw [← ih]
    have hb : decide (readout g n = 1) = path g n := by
      unfold readout bit
      cases path g n <;> rfl
    rw [hb]

theorem effectiveReadout : Effective readout := by
  have hidx : Primrec index := by
    exact Primrec₂.natPair.comp (Primrec.const 0)
      (Primrec₂.natPair.comp (primAddressCode.comp Primrec.encode) (Primrec.const _))
  have hquery : Primrec (fun s => 2 * index s + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hidx)
  have hnext : Effective nextBit :=
    Effective.map primRoundBit (Effective.read.comp (Effective.pure hquery))
  have hstep : Effective (fun q (a : ℕ × (ℕ × List Bool)) => a.2.2 ++ [nextBit q a.2.2]) :=
    Effective.map₂ (f := fun (s : List Bool) b => s ++ [b]) Primrec.list_concat
      (Effective.pure (Primrec.snd.comp Primrec.snd))
      (hnext.comp (Effective.pure (Primrec.snd.comp Primrec.snd)))
  have hs : Effective stem :=
    (Effective.natRec (Effective.pure (Primrec.const ([] : List Bool))) hstep).comp
      (Effective.pure ((Primrec.const 0).pair Primrec.id))
  exact Effective.map primBit (hnext.comp hs)

theorem paired_odd (p r : ℕ → ℕ) (i : ℕ) : pairStream p r (2 * i + 1) = r i := by
  unfold pairStream
  have h₂ : (2 * i + 1) / 2 = i := by omega
  simp [h₂]

theorem readout_rule (p r : ℕ → ℕ) (n : ℕ) :
    readout (pairStream p r) n =
      if (1 / 2 : ℚ) ≤ ratOfNat (r (index (outPrefix (readout (pairStream p r)) n)))
      then 1 else 0 := by
  conv_lhs => unfold readout path nextBit
  rw [stem_eq, paired_odd, bit]
  simp only [roundBit_spec]

theorem readout_path {p r : ℕ → ℕ} (hp : tree p ∈ WKLmv.dom)
    (avoid : ∀ n, ¬ DiesFirst p (stem (pairStream p r) n) (path (pairStream p r) n)) :
    readout (pairStream p r) ∈ WKL.sol p := by
  let g := pairStream p r
  have he (n : ℕ) : extendible p (stem g n) := by
    induction n with
    | zero => exact root_extendible hp.1 hp.2
    | succ n ih =>
      change extendible p (stem g n ++ [path g n])
      intro m hm
      apply avoid n
      refine ⟨m, (dead_iff ..).mp hm, ?_⟩
      intro hd
      have hh : dead p (stem g n ++ [!path g n]) m = true := (dead_iff ..).mpr hd
      have ha := extendible_child hp.1 ih
      cases hb : path g n with
      | false =>
        rw [hb] at hm hh
        exact ha.elim (fun h => h m hm) (fun h => h m hh)
      | true =>
        rw [hb] at hm hh
        exact ha.elim (fun h => h m hh) (fun h => h m hm)
  refine ⟨tree p, path g, rfl, hp, fun _ => rfl, fun n => ?_⟩
  have hs : stem g n = List.ofFn (fun i : Fin n => path g i) := by
    rw [stem_eq]
    change List.ofFn _ = List.ofFn _
    apply congrArg List.ofFn
    funext i
    unfold readout bit
    cases path g i <;> rfl
  rw [← hs]
  exact extendible_mem (he n)

/-! ### The instance encoder -/

/-- Remove the first round, then read the unary address and the branch bit. -/
def rowMoves (c : ℕ) : List ℕ := ((listOf c).map (fun j => nth j 0)).tail

def addressIndex (c : ℕ) : ℕ := (rowMoves c).idxOf 0

def branchMoves (c : ℕ) : List ℕ := (rowMoves c).drop (addressIndex c + 1)

def decodedWord (k : ℕ) : List Bool := (decode k).getD []

def raceAt (p : ℕ → ℕ) (s : List Bool) (b : Bool) (d : ℕ) : Bool :=
  dead p (s ++ [b]) d && !dead p (s ++ [!b]) d

def leafCode : ℕ := 0

def fairCode : ℕ :=
  P4.Representations.Proof.branchCode 1 (Nat.pair 2 1) leafCode
    (3 * encode ([1, 1] : List ℕ))

def rowTree (p : ℕ → ℕ) (c : ℕ) : ℕ :=
  let moves := branchMoves c
  if moves.isEmpty then fairCode
  else if raceAt p (decodedWord (addressIndex c)) (decide (moves.headI = 0))
      (moves.length - 1) then leafCode else fairCode

def payoffCode (i j : ℕ) : ℕ :=
  if (nth j 0 = nth j 1) = (i = 0) then Nat.pair 2 0 else 0

def weightCode (t : ℕ) : ℕ :=
  if t < 2 then Nat.pair 2 7 else if t = 2 then Nat.pair 6 3 else 0

def fixedEntry (m : ℕ) : ℕ :=
  let (tag, a) := m.unpair
  if tag = 2 then payoffCode a.unpair.1 a.unpair.2
  else if tag = 3 then Nat.pair 1 0
  else if tag = 4 then weightCode a.unpair.2
  else if tag = 5 then 3
  else if tag = 6 ∧ a.unpair.2.unpair.1 = 0 ∧ a.unpair.2.unpair.2 ≠ 0 then fairCode
  else leafCode

def encoder (p : ℕ → ℕ) (m : ℕ) : ℕ :=
  if m.unpair.1 = 6 ∧ m.unpair.2.unpair.1 = 0 ∧ m.unpair.2.unpair.2.unpair.1 = 0
  then rowTree p m.unpair.2.unpair.2.unpair.2 else fixedEntry m

abbrev inst (p : ℕ → ℕ) := decodeInstance (encoder p)
abbrev G (p : ℕ → ℕ) := (inst p).G
theorem action_count (p : ℕ → ℕ) (i : (G p).Player) : (G p).nA i = 2 := by
  change encoder p (Nat.pair 1 i) + 2 = 2
  simp [encoder, fixedEntry, leafCode]

abbrev move (p : ℕ → ℕ) (i : (G p).Player) (a : Fin 2) : (G p).Act i :=
  ⟨a.val, by rw [action_count]; exact a.isLt⟩

abbrev player (p : ℕ → ℕ) (i : Fin 2) : (G p).Player :=
  ⟨i.val, i.isLt⟩

abbrev joint (p : ℕ → ℕ) (a b : Fin 2) : (G p).JointAction :=
  fun i => move p i (if (i : ℕ) = 0 then a else b)

abbrev addr (p : ℕ → ℕ) (k : ℕ) : (G p).History :=
  joint p 0 0 :: List.replicate k (joint p 1 0) ++ [joint p 0 0]

theorem code_addr (p : ℕ → ℕ) (k : ℕ) : codeHist (addr p k) = addressCode k := by
  simp only [codeHist, addr, List.map_cons, List.map_append, List.map_replicate, List.map_nil]
  rfl

theorem code_joint (p : ℕ → ℕ) (e : (G p).JointAction) :
    codeJoint e = encode ([e (player p 0), e (player p 1)] : List ℕ) := rfl

theorem nth_code (a b : ℕ) :
    nth (encode ([a, b] : List ℕ)) 0 = a ∧ nth (encode ([a, b] : List ℕ)) 1 = b := by
  simp only [nth, P4.Representations.Proof.list_decode]
  exact ⟨rfl, rfl⟩

theorem rowMoves_code (p : ℕ → ℕ) (h : (G p).History) :
    rowMoves (codeHist h) = (h.map (fun e => (e (player p 0) : ℕ))).tail := by
  simp only [rowMoves, codeHist, P4.Representations.Proof.list_decode, List.map_map,
    Function.comp_def, code_joint, nth_code]

theorem mp (p : ℕ → ℕ) : (G p).IsMatchingPennies (1 / 2) := by
  have hd : (G p).δ = 1 / 2 := by
    change ((encoder p (Nat.pair 3 0)).unpair.1 : ℚ) /
      (((encoder p (Nat.pair 3 0)).unpair.1 : ℚ) +
      ((encoder p (Nat.pair 3 0)).unpair.2 : ℚ) + 1) = _
    norm_num [encoder, fixedEntry, Nat.unpair_pair]
  refine ⟨rfl, action_count p, hd, fun e => ?_⟩
  have he := nth_code (e (player p 0)) (e (player p 1))
  change clamp01 (ratOfNat (encoder p (Nat.pair 2 (Nat.pair 0 (codeJoint e))))) = _ ∧
    clamp01 (ratOfNat (encoder p (Nat.pair 2 (Nat.pair 1 (codeJoint e))))) = _
  rw [code_joint]
  simp only [encoder, fixedEntry, Nat.unpair_pair]
  change clamp01 (ratOfNat (payoffCode 0 (encode ([e (player p 0), e (player p 1)] : List ℕ)))) = _ ∧
    clamp01 (ratOfNat (payoffCode 1 (encode ([e (player p 0), e (player p 1)] : List ℕ)))) = _
  change _ = (if (e (player p 0) : ℕ) = e (player p 1) then 1 else 0) ∧
    _ = (if (e (player p 0) : ℕ) = e (player p 1) then 0 else 1)
  simp only [payoffCode, he.1, he.2]
  by_cases hh : (e (player p 0) : ℕ) = e (player p 1) <;>
    norm_num [hh, ratOfNat, clamp01, Nat.unpair_pair]

theorem weights (p : ℕ → ℕ) (i : (G p).Player) (t : ℕ) :
    (inst p).w i t = if t < 2 then 1 / 8 else if t = 2 then 3 / 4 else 0 := by
  change ratOfNat (encoder p (Nat.pair 4 (Nat.pair i t))) = _
  simp only [encoder, fixedEntry, Nat.unpair_pair]
  change ratOfNat (weightCode t) = _
  unfold weightCode
  split
  · norm_num [ratOfNat, Nat.unpair_pair]
  · split <;> norm_num [ratOfNat, Nat.unpair_pair]

theorem tail (p : ℕ → ℕ) (i : (G p).Player) (n : ℕ) : (inst p).tailMod i n = 3 := by
  change encoder p (Nat.pair 5 (Nat.pair i n)) = _
  simp [encoder, fixedEntry]

theorem likelihood_append {I : Instance} {x : Profile I.G} {i : I.G.Player} (h : I.G.History) (t : ℕ) (e : I.G.JointAction) :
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

theorem tsum_three (f : ℕ → ℝ) (hf : ∀ t, f (t + 3) = 0) :
    ∑' t, f t = f 0 + f 1 + f 2 := by
  rw [tsum_eq_sum (s := Finset.range 3) (fun t ht => ?_)]
  · norm_num [Finset.sum_range_succ]
  · have hle : 3 ≤ t := by simpa using ht
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hle
    rw [hn, Nat.add_comm, hf]

private theorem primNth (j : ℕ) : Primrec (fun c => nth c j) :=
  (Primrec.list_getD 0).comp (Primrec.ofNat (List ℕ)) (Primrec.const j)

private theorem primRowMoves : Primrec rowMoves :=
  Primrec.list_tail.comp (Primrec.list_map (Primrec.ofNat (List ℕ))
    ((primNth 0).comp Primrec.snd).to₂)

private theorem primAddressIndex : Primrec addressIndex :=
  Primrec.list_idxOf.comp (Primrec.const 0) primRowMoves

private theorem primBranchMoves : Primrec branchMoves :=
  Primrec.list_drop.comp (Primrec.succ.comp primAddressIndex) primRowMoves

private theorem effectiveRace : Effective (fun p (a : (List Bool × Bool) × ℕ) =>
    raceAt p a.1.1 a.1.2 a.2) := by
  let child (a : (List Bool × Bool) × ℕ) := (a.1.1 ++ [a.1.2], a.2)
  have hc : Primrec child := by
    exact (Primrec.list_concat.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)).pair Primrec.snd
  let flip (a : (List Bool × Bool) × ℕ) := ((a.1.1, !a.1.2), a.2)
  have hf : Primrec flip := by
    exact ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.not.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd
  exact Effective.map₂ Primrec.and (effectiveDead.comp (Effective.pure hc))
    (Effective.map Primrec.not (effectiveDead.comp (Effective.pure (hc.comp hf))))

private theorem effectiveRowTree : Effective rowTree := by
  have hw : Primrec decodedWord :=
    Primrec.option_getD_default.comp (Primrec.decode (α := List Bool))
  have hhead := Primrec.list_headI.comp primBranchMoves
  have hb : Primrec (fun c => decide ((branchMoves c).headI = 0)) :=
    (Primrec.eq.comp hhead (Primrec.const 0)).decide
  have hlen : Primrec (fun c => (branchMoves c).length - 1) :=
    Primrec.nat_sub.comp (Primrec.list_length.comp primBranchMoves) (Primrec.const 1)
  have hnotEmpty : Primrec (fun c => !(branchMoves c).isEmpty) := by
    apply (Primrec.not.comp (Primrec.eq.comp (Primrec.list_length.comp primBranchMoves)
      (Primrec.const 0)).decide).of_eq
    intro c
    cases branchMoves c <;> rfl
  have hargs := ((hw.comp primAddressIndex).pair hb).pair hlen
  have he := effectiveRace.comp (Effective.pure hargs)
  have hh := Effective.map (Primrec.dom_bool (fun b => if b then leafCode else fairCode))
    (Effective.map₂ Primrec.and (Effective.pure hnotEmpty) he)
  obtain ⟨c, hcf, hc⟩ := hh
  refine ⟨c, hcf, fun p a => ?_⟩
  rw [hc]
  simp [rowTree, Bool.and_eq_true]
  split <;> simp_all

private theorem effectiveEncoder : Effective encoder := by
  have pl : Primrec (fun n : ℕ => n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have pr : Primrec (fun n : ℕ => n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have pp : Primrec₂ payoffCode := by
    apply Primrec.to₂ (f := fun a : ℕ × ℕ => payoffCode a.1 a.2)
    apply (Primrec.ite (Primrec.eq.comp
      (Primrec.eq.comp ((primNth 0).comp Primrec.snd) ((primNth 1).comp Primrec.snd)).decide
      (Primrec.eq.comp Primrec.fst (Primrec.const 0)).decide)
      (Primrec.const (Nat.pair 2 0)) (Primrec.const 0)).of_eq
    intro a
    simp [payoffCode]
  have pw : Primrec weightCode := by
    exact Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 2)) (Primrec.const _)
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const _) (Primrec.const 0))
  have pe : Primrec fixedEntry := by
    unfold fixedEntry
    simp only
    exact Primrec.ite (Primrec.eq.comp pl (Primrec.const 2)) (pp.comp (pl.comp pr) (pr.comp pr))
      (Primrec.ite (Primrec.eq.comp pl (Primrec.const 3)) (Primrec.const _)
        (Primrec.ite (Primrec.eq.comp pl (Primrec.const 4)) (pw.comp (pr.comp pr))
          (Primrec.ite (Primrec.eq.comp pl (Primrec.const 5)) (Primrec.const _)
            (Primrec.ite ((Primrec.eq.comp pl (Primrec.const 6)).and
              ((Primrec.eq.comp (pl.comp (pr.comp pr)) (Primrec.const 0)).and
               (Primrec.eq.comp (pr.comp (pr.comp pr)) (Primrec.const 0)).not))
              (Primrec.const _) (Primrec.const _)))))
  have pc := (Primrec.eq.comp pl (Primrec.const 6)).and
    ((Primrec.eq.comp (pl.comp pr) (Primrec.const 0)).and
      (Primrec.eq.comp (pl.comp (pr.comp pr)) (Primrec.const 0)))
  have chooseEntry : Primrec (fun a : Bool × (ℕ × ℕ) =>
      if a.1 then a.2.1 else a.2.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hh := Effective.map chooseEntry ((Effective.pure pc.decide).pair
    ((effectiveRowTree.comp (Effective.pure (pr.comp (pr.comp pr)))).pair (Effective.pure pe)))
  obtain ⟨c, hcf, hc⟩ := hh
  exact ⟨c, hcf, fun p a => by rw [hc]; simp [encoder]⟩

theorem valid (p : ℕ → ℕ) : (inst p).Valid := by
  have hs (i : (G p).Player) (t : ℕ) :
      3 ≤ t → (inst p).w i t = 0 := by
    intro ht
    rw [weights, ite_eq_right (by omega), ite_eq_right (by omega)]
  have sumRange (i : (G p).Player) :
      ∑ t ∈ Finset.range 3, (((inst p).w i t : ℚ) : ℝ) = 1 := by
    norm_num [Finset.sum_range_succ, weights]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    rw [weights]
    split <;> norm_num
    split <;> norm_num
  · intro i
    rw [← sumRange i]
    exact hasSum_sum_of_ne_finset_zero (fun t ht => by
      rw [hs i t (by simpa using ht)]
      simp)
  · intro i
    norm_num [weights]
  · intro i
    norm_num [weights]
  · intro i
    rw [tsum_three (fun t => (((inst p).w i (t + 2) : ℚ) : ℝ))]
    · norm_num [weights]
    · intro t
      simp [hs i (t + 3 + 2) (by omega)]
  · intro i n
    rw [tail]
    have hz (t : ℕ) : (((inst p).w i (t + 3) : ℚ) : ℝ) = 0 := by
      simp [hs i (t + 3) (by omega)]
    simp [hz]

theorem tree_code_cases (p : ℕ → ℕ) (i : (G p).Player) (n : ℕ) (h : (G p).History) :
    encoder p (Nat.pair 6 (Nat.pair i (Nat.pair n (codeHist h)))) = leafCode ∨
    encoder p (Nat.pair 6 (Nat.pair i (Nat.pair n (codeHist h)))) = fairCode := by
  simp only [encoder, Nat.unpair_pair]
  split
  · simp only [rowTree]
    split
    · exact Or.inr rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
  · simp only [fixedEntry, Nat.unpair_pair, show ¬ (6 : ℕ) = 2 by decide,
      show ¬ (6 : ℕ) = 3 by decide, show ¬ (6 : ℕ) = 4 by decide,
      show ¬ (6 : ℕ) = 5 by decide, ite_false, true_and]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem leaf_tree (p : ℕ → ℕ) (i : (G p).Player) :
    (G p).decodeTree i leafCode = DTree.leaf ((G p).decodeOpp i 0) := rfl

theorem fair_tree_aux (G : Game) (i : G.Player) (c : ℕ)
    (hc : c % 3 = 1)
    (hc' : c / 3 = encode ([Nat.pair 2 1, 0, 3 * encode ([1, 1] : List ℕ)] : List ℕ))
    (hlarge : 2 ≤ c) :
    G.decodeTree i c = DTree.coin (1 / 2) (by norm_num)
      (DTree.leaf (G.decodeOpp i 0))
      (DTree.leaf (G.decodeOpp i (encode ([1, 1] : List ℕ)))) := by
  cases c with
  | zero => omega
  | succ c =>
    cases c with
    | zero => omega
    | succ f =>
      have hq : clamp01 (ratOfNat (Nat.pair 2 1)) = 1 / 2 := by
        norm_num [clamp01, ratOfNat, Nat.unpair_pair]
      have hn (a b c : ℕ) :
          nth (encode ([a, b, c] : List ℕ)) 0 = a ∧
          nth (encode ([a, b, c] : List ℕ)) 1 = b ∧
          nth (encode ([a, b, c] : List ℕ)) 2 = c := by
        simp only [nth, P4.Representations.Proof.list_decode]
        exact ⟨rfl, rfl, rfl⟩
      have hh := hn (Nat.pair 2 1) 0 (3 * encode ([1, 1] : List ℕ))
      simp only [Game.decodeTree, Game.decodeTreeFuel.eq_2, hc, hc',
        show ¬ (1 : ℕ) = 0 by decide, ite_false, ite_true, hh.1, hh.2.1, hh.2.2,
        Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
      simp only [DTree.coin.injEq]
      exact ⟨hq, by trivial, by trivial⟩

theorem fair_tree (p : ℕ → ℕ) (i : (G p).Player) :
    (G p).decodeTree i fairCode =
      DTree.coin (1 / 2) (by norm_num)
        (DTree.leaf ((G p).decodeOpp i 0))
        (DTree.leaf ((G p).decodeOpp i (encode ([1, 1] : List ℕ)))) := by
  apply fair_tree_aux
  · exact P4.Representations.Proof.branch_mod _ _ _ _ (by decide)
  · exact P4.Representations.Proof.branch_div _ _ _ _ (by decide)
  · have hc := (P4.Representations.Proof.branch_child 1 (Nat.pair 2 1) 0
      (3 * encode ([1, 1] : List ℕ))).2
    have hh : 1 ≤ 3 * encode ([1, 1] : List ℕ) := by decide
    change _ < fairCode at hc
    omega

theorem encoder_dom (p : ℕ → ℕ) : encoder p ∈ D00 := by
  have ht (i : (G p).Player) (n : ℕ) (h : (G p).History) :
      ((inst p).tree i n h).Local 0 h ∧ ((inst p).tree i n h).sampleDepth = 0 := by
    change ((G p).decodeTree i (encoder p (Nat.pair 6 (Nat.pair i (Nat.pair n (codeHist h)))))).Local 0 h ∧ _
    rcases tree_code_cases p i n h with hc | hc
    all_goals
      rw [show (inst p).tree i n h =
        (G p).decodeTree i (encoder p (Nat.pair 6 (Nat.pair i (Nat.pair n (codeHist h))))) from rfl, hc]
      first | rw [leaf_tree] | rw [fair_tree]
      simp [DTree.Local, DTree.sampleDepth]
  refine ⟨⟨valid p, mp p, ?_, ?_, ?_, ?_, fun i h => (ht i 0 h).1,
    fun i h => (ht i 0 h).2.le.trans (by decide)⟩, fun i n h => (ht i n h).2⟩
  · intro i
    norm_num [weights]
  · intro i
    norm_num [weights]
  · intro i
    norm_num [weights]
  · intro i t
    rw [weights, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem history_addr (p : ℕ → ℕ) (k : ℕ) :
    (G p).decodeHist (addressCode k) = addr p k := by
  rw [← code_addr p k, Game.decodeHist_codeHist]

theorem query_index (p : ℕ → ℕ) (s : List Bool) :
    queryCode (rowOf (G p)) ((G p).decodeHist (addressCode (encode s))) (actOne (G p)) 2 =
      index s := by
  rw [history_addr]
  unfold queryCode index
  rw [code_addr]
  have hi : (rowOf (G p) : ℕ) = 0 := Nat.zero_mod _
  have ha : (actOne (G p) : ℕ) = 1 := by
    change 1 % (G p).nA _ = _
    rw [action_count]
  rw [hi, ha]

/-! ### Binary matching-pennies calculations -/

abbrev oppBit (p : ℕ → ℕ) (i : (G p).Player) (b : Fin 2) : (G p).OppAction i :=
  fun j => move p j.1 b

theorem player_cases (p : ℕ → ℕ) (i : (G p).Player) :
    i = player p 0 ∨ i = player p 1 := by
  have hi : i.val < 2 := i.isLt
  have hv : i.val = 0 ∨ i.val = 1 := by omega
  exact hv.imp Fin.ext Fin.ext

theorem opp_unique (p : ℕ → ℕ) (i : (G p).Player) (j k : (G p).Opp i) : j = k := by
  apply Subtype.ext
  rcases player_cases p j.1 with h | h <;> rcases player_cases p k.1 with h' | h'
  · exact h.trans h'.symm
  · rcases player_cases p i with hi | hi
    · exact (j.2 (h.trans hi.symm)).elim
    · exact (k.2 (h'.trans hi.symm)).elim
  · rcases player_cases p i with hi | hi
    · exact (k.2 (h'.trans hi.symm)).elim
    · exact (j.2 (h.trans hi.symm)).elim
  · exact h.trans h'.symm

def otherPlayer (p : ℕ → ℕ) (i : (G p).Player) : (G p).Opp i :=
  if hi : i.val = 0 then ⟨player p 1, fun h => by
    have hc : (1 : ℕ) = i.val := congrArg Fin.val h
    omega⟩
  else ⟨player p 0, fun h => hi (congrArg Fin.val h.symm)⟩

def oppEquiv (p : ℕ → ℕ) (i : (G p).Player) : Fin 2 ≃ (G p).OppAction i where
  toFun := oppBit p i
  invFun := fun b => ⟨(b (otherPlayer p i)).val, by
    exact lt_of_lt_of_eq (b (otherPlayer p i)).isLt (action_count p _)⟩
  left_inv := fun _ => rfl
  right_inv := fun b => by
    funext j
    apply Fin.ext
    exact congrArg (fun t => (b t).val) (opp_unique p i _ _)

theorem opp_sum (p : ℕ → ℕ) (i : (G p).Player) (f : (G p).OppAction i → ℝ) :
    ∑ b, f b = f (oppBit p i 0) + f (oppBit p i 1) := by
  rw [← Fintype.sum_equiv (oppEquiv p i) (fun b => f (oppBit p i b)) f (fun _ => rfl),
    Fin.sum_univ_two]

theorem act_sum (p : ℕ → ℕ) (i : (G p).Player) (f : (G p).Act i → ℝ) :
    ∑ a, f a = f (move p i 0) + f (move p i 1) := by
  rw [← Fintype.sum_equiv (finCongr (action_count p i).symm)
    (fun a => f (move p i a)) f (fun _ => rfl), Fin.sum_univ_two]

theorem opp_noise (p : ℕ → ℕ) (x : Profile (G p)) (i : (G p).Player)
    (h : (G p).History) (b : (G p).OppAction i) :
    (inst p).kernel x i 1 h b = 1 / 2 := by
  change (Fintype.card ((G p).OppAction i) : ℝ)⁻¹ = _
  rw [← Fintype.card_congr (oppEquiv p i)]
  norm_num

theorem opp_peer (p : ℕ → ℕ) (x : Profile (G p)) (i : (G p).Player)
    (h : (G p).History) (b : Fin 2) :
    (inst p).kernel x i 0 h (oppBit p i b) =
      (x (otherPlayer p i).1).prob h (move p (otherPlayer p i).1 b) := by
  change (∏ j : (G p).Opp i, (x j.1).prob h (move p j.1 b)) = _
  have hu : (Finset.univ : Finset ((G p).Opp i)) = {otherPlayer p i} := by
    ext j
    simp [opp_unique p i j (otherPlayer p i)]
  rw [hu, Finset.prod_singleton]

theorem opp_decode_zero (p : ℕ → ℕ) (i : (G p).Player) :
    (G p).decodeOpp i 0 = oppBit p i 0 := by
  funext j
  apply Fin.ext
  change nth 0 j.1 % _ = 0
  have hz : nth 0 j.1 = 0 := by
    change nth (encode ([] : List ℕ)) j.1 = 0
    simp only [nth, P4.Representations.Proof.list_decode]
    cases j.1.val <;> rfl
  rw [hz, Nat.zero_mod]

theorem opp_decode_one (p : ℕ → ℕ) (i : (G p).Player) :
    (G p).decodeOpp i (encode ([1, 1] : List ℕ)) = oppBit p i 1 := by
  funext j
  apply Fin.ext
  change nth (encode ([1, 1] : List ℕ)) j.1 % (G p).nA j.1 = 1
  rw [action_count]
  rcases player_cases p j.1 with hj | hj
  · rw [hj]
    exact congrArg (· % 2) (nth_code 1 1).1
  · rw [hj]
    exact congrArg (· % 2) (nth_code 1 1).2

theorem fair_eval (p : ℕ → ℕ) (x : Profile (G p)) (i : (G p).Player) (b : (G p).OppAction i) :
    ((G p).decodeTree i fairCode).eval x b = 1 / 2 := by
  rw [fair_tree, opp_decode_zero, opp_decode_one]
  obtain ⟨a, rfl⟩ := (oppEquiv p i).surjective b
  have hn : oppBit p i 0 ≠ oppBit p i 1 := (oppEquiv p i).injective.ne (by decide)
  fin_cases a <;> change _ = _ <;> norm_num [DTree.eval, show (oppEquiv p i) 0 = oppBit p i 0 from rfl,
    show (oppEquiv p i) 1 = oppBit p i 1 from rfl, hn, Ne.symm hn]

theorem raceAt_iff (p : ℕ → ℕ) (s : List Bool) (b : Bool) (d : ℕ) :
    raceAt p s b d = true ↔ Dead p (s ++ [b]) d ∧ ¬ Dead p (s ++ [!b]) d := by
  rw [raceAt, Bool.and_eq_true, dead_iff]
  cases h : dead p (s ++ [!b]) d <;> simp [← dead_iff, h]

theorem join_row (p : ℕ → ℕ) (a b : Fin 2) :
    (G p).join (player p 0) (move p (player p 0) a) (oppBit p (player p 0) b) =
      joint p a b := by
  funext j
  rcases player_cases p j with hj | hj
  · subst j
    rfl
  · subst j
    rw [Game.join, dite_eq_right (by intro h; exact Nat.one_ne_zero (congrArg Fin.val h))]
    rfl

theorem join_col (p : ℕ → ℕ) (a b : Fin 2) :
    (G p).join (player p 1) (move p (player p 1) a) (oppBit p (player p 1) b) =
      joint p b a := by
  funext j
  rcases player_cases p j with hj | hj
  · subst j
    rw [Game.join, dite_eq_right (by intro h; exact Nat.zero_ne_one (congrArg Fin.val h))]
    rfl
  · subst j
    rfl

theorem post_terms (p : ℕ → ℕ) (x : Profile (G p)) (i : (G p).Player) (h : (G p).History) :
    (inst p).posterior x i h 0 + (inst p).posterior x i h 1 +
      (inst p).posterior x i h 2 = 1 ∧
    ∀ b, (inst p).pred x i h b =
      (inst p).posterior x i h 0 * (inst p).kernel x i 0 h b +
      (inst p).posterior x i h 1 * (inst p).kernel x i 1 h b +
      (inst p).posterior x i h 2 * (inst p).kernel x i 2 h b := by
  have hz (t : ℕ) : (inst p).posterior x i h (t + 3) = 0 := by
    have hw : (inst p).w i (t + 3) = 0 := (encoder_dom p).1.w_rest i t
    simp [Instance.posterior, hw]
  constructor
  · rw [← tsum_three _ hz]
    exact (P4.BayesSpine.main_result.2.2.2.1 (inst p) (valid p) x i h).2.1.tsum_eq
  · intro b
    apply tsum_three
    intro t
    simp [hz]

theorem root_posterior (p : ℕ → ℕ) (x : Profile (G p)) (i : (G p).Player) (t : ℕ) :
    (inst p).posterior x i [] t = ((inst p).w i t : ℝ) := by
  have hl (t : ℕ) : (inst p).lik x i t [] = 1 := by simp [Instance.lik]
  have hz : (inst p).Z x i [] = 1 := by
    simpa [Instance.Z, hl] using ((valid p).w_sum i).tsum_eq
  simp [Instance.posterior, hl, hz]

theorem col_root_tree (p : ℕ → ℕ) :
    (inst p).tree (player p 1) 0 [] = DTree.leaf (oppBit p (player p 1) 0) := by
  change (G p).decodeTree (player p 1)
    (encoder p (Nat.pair 6 (Nat.pair 1 (Nat.pair 0 0)))) = _
  have hc : encoder p (Nat.pair 6 (Nat.pair 1 (Nat.pair 0 0))) = leafCode := by
    simp [encoder, fixedEntry, Nat.unpair_pair]
  rw [hc, leaf_tree, opp_decode_zero]

theorem col_root_zero (p : ℕ → ℕ) (x : Profile (G p)) (hx : x ∈ (inst p).Sol 0) :
    (x (player p 1)).prob [] (move p (player p 1) 0) = 0 := by
  let i := player p 1
  let a0 := move p i 0
  let a1 := move p i 1
  let b0 := oppBit p i 0
  let b1 := oppBit p i 1
  let P := (inst p).pred x i []
  have hP : 13 / 16 ≤ P b0 := by
    change 13 / 16 ≤ (inst p).pred x i [] b0
    rw [(post_terms p x i []).2, root_posterior, root_posterior, root_posterior, opp_noise]
    have hk : (inst p).kernel x i 2 [] b0 = 1 := by
      change ((inst p).tree i 0 []).eval x b0 = _
      rw [col_root_tree]
      simp [DTree.eval, i, b0]
    rw [hk]
    norm_num [weights]
    have hn := (P4.BayesSpine.main_result.2.2.1 (inst p) x i 0 []).1 b0
    linarith
  have hsum : P b0 + P b1 = 1 := by
    rw [← opp_sum p i P]
    exact (P4.BayesSpine.main_result.2.2.2.1 (inst p) (valid p) x i []).2.2.2
  have hrs (a b : Fin 2) : (G p).u i ((G p).join i (move p i a) (oppBit p i b)) =
      if b.val = a.val then 0 else 1 := by
    change (G p).u (player p 1) ((G p).join (player p 1) _ _) = _
    rw [join_col]
    obtain ⟨_, _, _, hu⟩ := mp p
    exact (hu (joint p b a)).2
  have r1 : P4.Bellman.stageR (inst p) x i [] a1 = P b0 := by
    unfold P4.Bellman.stageR
    rw [opp_sum]
    change P b0 * ((G p).u i ((G p).join i a1 b0) : ℝ) +
      P b1 * ((G p).u i ((G p).join i a1 b1) : ℝ) = _
    rw [hrs 1 0, hrs 1 1]
    norm_num
  have r0 : P4.Bellman.stageR (inst p) x i [] a0 = P b1 := by
    unfold P4.Bellman.stageR
    rw [opp_sum]
    change P b0 * ((G p).u i ((G p).join i a0 b0) : ℝ) +
      P b1 * ((G p).u i ((G p).join i a0 b1) : ℝ) = _
    rw [hrs 0 0, hrs 0 1]
    norm_num
  have hne : a1 ≠ a0 := by intro h; exact Nat.one_ne_zero (congrArg Fin.val h)
  have hforce := P4.Bellman.main_result.2.2.2.2.1
    (inst p) (valid p) (1 / 2) (mp p) 0 (by norm_num) x hx i [] a1 a0 hne
  rw [r1, r0] at hforce
  have hc : 0 < (1 - ((1 / 2 : ℚ) : ℝ)) * (P b0 - P b1) - ((1 / 2 : ℚ) : ℝ) / 2 := by
    push_cast
    linarith
  exact le_antisymm (nonpos_of_mul_nonpos_left (by simpa using hforce) hc)
    ((x i).nonneg [] a0)

/-! ### Address histories and the forced actions -/

theorem idx_address (k : ℕ) (l : List ℕ) :
    (List.replicate k 1 ++ 0 :: l).idxOf 0 = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa [List.replicate_succ, List.idxOf_cons_ne, show (1 : ℕ) ≠ 0 by decide] using
      (congrArg Nat.succ ih)

theorem drop_address (k : ℕ) (l : List ℕ) :
    (List.replicate k 1 ++ 0 :: l).drop (k + 1) = l := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ, List.cons_append, List.drop_succ_cons] using ih

theorem rowMoves_addr (p : ℕ → ℕ) (k : ℕ) (l : (G p).History) :
    rowMoves (codeHist (addr p k ++ l)) =
      List.replicate k 1 ++ 0 :: l.map (fun e => (e (player p 0) : ℕ)) := by
  rw [rowMoves_code]
  simp only [addr, List.cons_append, List.map_cons, List.map_append, List.map_replicate, List.map_nil,
    List.tail_cons, List.append_assoc]
  rfl

theorem rowTree_addr (p : ℕ → ℕ) (s : List Bool) :
    rowTree p (codeHist (addr p (encode s))) = fairCode := by
  have he := rowMoves_addr p (encode s) []
  rw [List.append_nil, List.map_nil] at he
  simp only [rowTree, branchMoves, addressIndex, he, idx_address, drop_address]
  rfl

theorem rowTree_branch (p : ℕ → ℕ) (s : List Bool) (a b : Fin 2) (l : (G p).History) :
    rowTree p (codeHist (addr p (encode s) ++ joint p a b :: l)) =
      if raceAt p s (decide (a.val = 0)) l.length then leafCode else fairCode := by
  simp only [rowTree, branchMoves, addressIndex, rowMoves_addr, idx_address, drop_address,
    List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.headI_cons,
    List.length_cons, List.length_map, Nat.add_sub_cancel, decodedWord, encodek, Option.getD_some]
  rfl

theorem row_tree (p : ℕ → ℕ) (h : (G p).History) :
    (inst p).tree (player p 0) 0 h = (G p).decodeTree (player p 0) (rowTree p (codeHist h)) := by
  change (G p).decodeTree (player p 0) (encoder p (Nat.pair 6 (Nat.pair 0 (Nat.pair 0 (codeHist h))))) = _
  simp [encoder, Nat.unpair_pair]

theorem peer_zero (p : ℕ → ℕ) (x : Profile (G p)) (hx : x ∈ (inst p).Sol 0)
    (l : (G p).History) :
    (inst p).posterior x (player p 0) (joint p 0 0 :: l) 0 = 0 := by
  have hl (l : (G p).History) : (inst p).lik x (player p 0) 0 (joint p 0 0 :: l) = 0 := by
    induction l using List.reverseRecOn with
    | nil =>
      change (inst p).lik x (player p 0) 0 ([] ++ [joint p 0 0]) = 0
      rw [likelihood_append]
      have he : (G p).opp (player p 0) (joint p 0 0) = oppBit p (player p 0) 0 := by
        funext j
        rcases player_cases p j.1 with h | h
        · exact (j.2 h).elim
        · change move p j.1 (if j.1.val = 0 then 0 else 0) = move p j.1 0
          split <;> rfl
      rw [he, opp_peer]
      have hother : (otherPlayer p (player p 0)).1 = player p 1 := rfl
      have hzero : (x (otherPlayer p (player p 0)).1).prob []
          (move p (otherPlayer p (player p 0)).1 0) = 0 := col_root_zero p x hx
      rw [hzero, mul_zero]
    | append_singleton l a ih =>
      change (inst p).lik x (player p 0) 0 ((joint p 0 0 :: l) ++ [a]) = _
      rw [likelihood_append, ih, zero_mul]
  simp [Instance.posterior, hl]

theorem row_uniform (p : ℕ → ℕ) (x : Profile (G p)) (hx : x ∈ (inst p).Sol 0)
    (l : (G p).History) (ht : rowTree p (codeHist (joint p 0 0 :: l)) = fairCode)
    (b : (G p).OppAction (player p 0)) :
    (inst p).pred x (player p 0) (joint p 0 0 :: l) b = 1 / 2 := by
  let h := joint p 0 0 :: l
  let i := player p 0
  have he := post_terms p x i h
  have hz : (inst p).posterior x i h 0 = 0 := peer_zero p x hx l
  have hk : (inst p).kernel x i 2 h b = 1 / 2 := by
    change ((inst p).tree i 0 h).eval x b = _
    rw [row_tree, ht, fair_eval]
  change (inst p).pred x i h b = _
  rw [he.2, hz, opp_noise, hk]
  linarith [he.1]

noncomputable abbrev value (p : ℕ → ℕ) (x : Profile (G p)) (h : (G p).History) :=
  ((inst p).Vstar x (player p 0) h).toReal

noncomputable abbrev actionValue (p : ℕ → ℕ) (x : Profile (G p))
    (h : (G p).History) (a : Fin 2) :=
  (inst p).Qstar x (player p 0) h (move p (player p 0) a)

theorem value_bounds (p : ℕ → ℕ) (x : Profile (G p)) (h : (G p).History) :
    1 / 2 ≤ value p x h ∧ value p x h ≤ 1 := by
  have hb := P4.Bellman.main_result.2.2.2.1 (inst p) (valid p) (1 / 2)
    (mp p) x (player p 0) h
  exact ⟨EReal.toReal_le_toReal hb.1 (EReal.coe_ne_bot _) (ne_top_of_le_ne_top (EReal.coe_ne_top _) hb.2),
    EReal.toReal_le_toReal hb.2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hb.1) (EReal.coe_ne_top _)⟩

theorem val_max (p : ℕ → ℕ) (x : Profile (G p)) (h : (G p).History) :
    value p x h = max (actionValue p x h 0) (actionValue p x h 1) := by
  have he := P4.Bellman.main_result.2.1 (inst p) (valid p) x (player p 0) h
  have hb : ∀ a : (G p).Act (player p 0),
      a = move p (player p 0) 0 ∨ a = move p (player p 0) 1 := by
    intro a
    have ha := lt_of_lt_of_eq a.isLt (action_count p _)
    have hv : a.val = 0 ∨ a.val = 1 := by omega
    exact hv.imp Fin.ext Fin.ext
  have hs : (⨆ a, (inst p).Qstar x (player p 0) h a) =
      max (actionValue p x h 0) (actionValue p x h 1) := by
    apply le_antisymm
    · apply ciSup_le
      intro a
      rcases hb a with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · apply max_le
      · exact le_ciSup (Finite.bddAbove_range ((inst p).Qstar x (player p 0) h)) (move p (player p 0) 0)
      · exact le_ciSup (Finite.bddAbove_range ((inst p).Qstar x (player p 0) h)) (move p (player p 0) 1)
  exact (congrArg EReal.toReal he).trans (by rw [EReal.toReal_coe, hs])

theorem action_formula (p : ℕ → ℕ) (x : Profile (G p)) (h : (G p).History) (a : Fin 2) :
    actionValue p x h a =
      ∑ b : Fin 2, (inst p).pred x (player p 0) h (oppBit p (player p 0) b) *
        ((if a = b then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * value p x (h ++ [joint p a b])) := by
  unfold actionValue Instance.Qstar
  rw [← Fintype.sum_equiv (oppEquiv p (player p 0)) _ _ (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro b _
  change (inst p).pred x (player p 0) h (oppBit p (player p 0) b) *
    ((1 - ((G p).δ : ℝ)) * ((G p).u (player p 0)
      ((G p).join (player p 0) (move p (player p 0) a) (oppBit p (player p 0) b)) : ℝ) +
    ((G p).δ : ℝ) * value p x (h ++ [(G p).join (player p 0) (move p (player p 0) a)
      (oppBit p (player p 0) b)])) = _
  rw [join_row]
  obtain ⟨_, _, hd, hu⟩ := mp p
  have hp : (G p).u (player p 0) (joint p a b) = if a = b then 1 else 0 := by
    have he := (hu (joint p a b)).1
    change (G p).u (player p 0) (joint p a b) = (if a.val = b.val then 1 else 0) at he
    simpa only [Fin.val_inj] using he
  rw [hd, hp]
  split <;> push_cast <;> ring

theorem uniform_action (p : ℕ → ℕ) (x : Profile (G p)) (h : (G p).History)
    (hu : ∀ b, (inst p).pred x (player p 0) h b = 1 / 2) (a : Fin 2) :
    actionValue p x h a = 1 / 4 + (value p x (h ++ [joint p a 0]) +
      value p x (h ++ [joint p a 1])) / 4 := by
  rw [action_formula, Fin.sum_univ_two, hu, hu]
  fin_cases a <;> norm_num <;> ring

theorem uniform_value (p : ℕ → ℕ) (x : Profile (G p)) (h : (G p).History)
    (hu : ∀ g, h <+: g → ∀ b, (inst p).pred x (player p 0) g b = 1 / 2) :
    value p x h = 1 / 2 := by
  have upper (n : ℕ) : ∀ g, h <+: g → value p x g ≤ 1 / 2 + (1 / 2 : ℝ)^n := by
    induction n with
    | zero =>
      intro g _
      simpa using (value_bounds p x g).2.trans (show (1 : ℝ) ≤ 1 / 2 + 1 by norm_num)
    | succ n ih =>
      intro g hg
      rw [val_max, max_le_iff]
      constructor <;> rw [uniform_action p x g (hu g hg), pow_succ]
      all_goals
        have hchild (a b : Fin 2) := ih (g ++ [joint p a b]) (hg.trans ⟨_, rfl⟩)
        first | linarith [hchild 0 0, hchild 0 1] | linarith [hchild 1 0, hchild 1 1]
  have hlim : Filter.Tendsto (fun n : ℕ => 1 / 2 + (1 / 2 : ℝ)^n) Filter.atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num))
  exact le_antisymm (ge_of_tendsto' hlim (fun n => upper n h (List.prefix_refl _)))
    (value_bounds p x h).1

theorem fair_likelihood_step (p : ℕ → ℕ) (x : Profile (G p)) (h : (G p).History)
    (e : (G p).JointAction) (hl : 0 < (inst p).lik x (player p 0) 2 h)
    (hf : rowTree p (codeHist h) = fairCode) :
    0 < (inst p).lik x (player p 0) 2 (h ++ [e]) := by
  rw [likelihood_append]
  apply mul_pos hl
  change 0 < ((inst p).tree (player p 0) 0 h).eval x _
  rw [row_tree, hf, fair_eval]
  norm_num

theorem pre_fair (p : ℕ → ℕ) (n : ℕ) :
    rowTree p (codeHist (joint p 0 0 :: List.replicate n (joint p 1 0))) = fairCode := by
  have he : rowMoves (codeHist (joint p 0 0 :: List.replicate n (joint p 1 0))) =
      List.replicate n 1 := by
    rw [rowMoves_code]
    simp only [List.map_cons, List.tail_cons, List.map_replicate]
    rfl
  have hi (k : ℕ) : (List.replicate k (1 : ℕ)).idxOf 0 = k := by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.idxOf_cons_ne _ (by decide), ih]
  have hd : (List.replicate n (1 : ℕ)).drop (n + 1) = [] :=
    List.drop_eq_nil_of_le (by simp)
  simp only [rowTree, branchMoves, addressIndex, he, hi, hd]
  rfl

theorem likelihood_addr (p : ℕ → ℕ) (x : Profile (G p)) (s : List Bool) :
    0 < (inst p).lik x (player p 0) 2 (addr p (encode s)) := by
  have hroot : rowTree p (codeHist ([] : (G p).History)) = fairCode := by
    have hh : rowMoves (codeHist ([] : (G p).History)) = [] := rowMoves_code p []
    simp only [rowTree, branchMoves, addressIndex, hh]
    rfl
  have hp (n : ℕ) :
      0 < (inst p).lik x (player p 0) 2 (joint p 0 0 :: List.replicate n (joint p 1 0)) := by
    induction n with
    | zero =>
      have hz : 0 < (inst p).lik x (player p 0) 2 [] := by simp [Instance.lik]
      exact fair_likelihood_step p x [] (joint p 0 0) hz hroot
    | succ n ih =>
      rw [List.replicate_succ']
      exact fair_likelihood_step p x (joint p 0 0 :: List.replicate n (joint p 1 0))
        (joint p 1 0) ih (pre_fair p n)
  exact fair_likelihood_step p x (joint p 0 0 :: List.replicate (encode s) (joint p 1 0))
    (joint p 0 0) (hp (encode s)) (pre_fair p (encode s))

theorem biased_value (p : ℕ → ℕ) (x : Profile (G p)) (hx : x ∈ (inst p).Sol 0)
    (l : (G p).History) (ht : rowTree p (codeHist (joint p 0 0 :: l)) = leafCode)
    (hl : 0 < (inst p).lik x (player p 0) 2 (joint p 0 0 :: l)) :
    1 / 2 < value p x (joint p 0 0 :: l) := by
  let h := joint p 0 0 :: l
  let i := player p 0
  let P := (inst p).pred x i h
  let b0 := oppBit p i 0
  let b1 := oppBit p i 1
  have hz : (inst p).posterior x i h 0 = 0 := peer_zero p x hx l
  have hp := post_terms p x i h
  have he : 0 < (inst p).Z x i h := by
    have hh := P4.BayesSpine.main_result.1 (inst p) (valid p) x i h
    have hc : Fintype.card ((G p).OppAction i) = 2 := by
      rw [← Fintype.card_congr (oppEquiv p i), Fintype.card_fin]
    rw [hc] at hh
    exact lt_of_lt_of_le (by positivity) hh
  have hp2 : 0 < (inst p).posterior x i h 2 := by
    unfold Instance.posterior
    rw [show (inst p).w i 2 = 3 / 4 from (encoder_dom p).1.w2 i]
    exact div_pos (mul_pos (by norm_num) hl) he
  have hk : (inst p).kernel x i 2 h b0 = 1 := by
    change ((inst p).tree i 0 h).eval x b0 = _
    rw [row_tree, ht, leaf_tree, opp_decode_zero]
    simp [DTree.eval, b0, i]
  have hb : 1 / 2 < P b0 := by
    change _ < (inst p).pred x i h b0
    rw [hp.2, hz, opp_noise, hk]
    linarith [hp.1]
  have hsum : P b0 + P b1 = 1 := by
    rw [← opp_sum p i P]
    exact (P4.BayesSpine.main_result.2.2.2.1 (inst p) (valid p) x i h).2.2.2
  have hnon (b) := (P4.BayesSpine.main_result.2.2.2.1 (inst p) (valid p) x i h).2.2.1 b
  have hq : (1 / 2 : ℝ) < actionValue p x h 0 := by
    have h₀ := mul_le_mul_of_nonneg_left (value_bounds p x (h ++ [joint p 0 0])).1 (hnon b0)
    have h₁ := mul_le_mul_of_nonneg_left (value_bounds p x (h ++ [joint p 0 1])).1 (hnon b1)
    rw [action_formula, Fin.sum_univ_two]
    change (1 / 2 : ℝ) < P b0 * (1 / 2 + 1 / 2 * value p x (h ++ [joint p 0 0])) +
      P b1 * (0 + 1 / 2 * value p x (h ++ [joint p 0 1]))
    linarith
  exact hq.trans_le (by rw [val_max]; exact le_max_left _ _)

theorem branch_uniform (p : ℕ → ℕ) (x : Profile (G p)) (hx : x ∈ (inst p).Sol 0)
    (s : List Bool) (a b : Fin 2) (l : (G p).History)
    (hn : raceAt p s (decide (a.val = 0)) l.length ≠ true) :
    ∀ c, (inst p).pred x (player p 0) (addr p (encode s) ++ joint p a b :: l) c = 1 / 2 := by
  have ht := rowTree_branch p s a b l
  rw [ite_eq_right hn] at ht
  exact row_uniform p x hx _ ht

theorem branch_advantage (p : ℕ → ℕ) (x : Profile (G p)) (hx : x ∈ (inst p).Sol 0)
    (s : List Bool) (a b : Fin 2) (d : ℕ)
    (ht : raceAt p s (decide (a.val = 0)) d = true)
    (hn : ∀ t < d, raceAt p s (decide (a.val = 0)) t ≠ true) :
    (1 / 2 : ℝ) < value p x (addr p (encode s) ++ [joint p a b]) := by
  let base := addr p (encode s) ++ [joint p a b]
  have hf : ∀ l : (G p).History, l.length ≤ d → 0 < (inst p).lik x (player p 0) 2 (base ++ l) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      rw [List.append_nil]
      exact fair_likelihood_step p x _ _ (likelihood_addr p x s) (rowTree_addr p s)
    | append_singleton l e ih =>
      intro hlen
      have hh : l.length < d := by simp at hlen; omega
      rw [← List.append_assoc]
      apply fair_likelihood_step p x _ _ (ih hh.le)
      change rowTree p (codeHist ((addr p (encode s) ++ [joint p a b]) ++ l)) = _
      rw [List.append_assoc, List.singleton_append, rowTree_branch, ite_eq_right (hn _ hh)]
  have hs : ∀ m : ℕ, ∀ l : (G p).History, l.length + m = d →
      (1 / 2 : ℝ) < value p x (base ++ l) := by
    intro m
    induction m with
    | zero =>
      intro l hl
      have hl' : l.length = d := by simpa using hl
      have hh : rowTree p (codeHist (base ++ l)) = leafCode := by
        change rowTree p (codeHist ((addr p (encode s) ++ [joint p a b]) ++ l)) = _
        rw [List.append_assoc, List.singleton_append, rowTree_branch, hl', ite_eq_left ht]
      exact biased_value p x hx _ hh (hf l hl'.le)
    | succ m ih =>
      intro l hl
      have hlt : l.length < d := by omega
      have hu : ∀ c, (inst p).pred x (player p 0) (base ++ l) c = 1 / 2 := by
        change ∀ c, (inst p).pred x (player p 0) ((addr p (encode s) ++ [joint p a b]) ++ l) c = _
        rw [List.append_assoc, List.singleton_append]
        exact branch_uniform p x hx s a b l (hn _ hlt)
      have hi (c : Fin 2) : (1 / 2 : ℝ) < value p x ((base ++ l) ++ [joint p 0 c]) := by
        rw [List.append_assoc]
        apply ih
        simp
        omega
      rw [val_max]
      apply lt_of_lt_of_le _ (le_max_left _ _)
      rw [uniform_action p x (base ++ l) hu]
      linarith [hi 0, hi 1]
  simpa only [List.append_nil] using hs d [] (by simp)

theorem branch_baseline (p : ℕ → ℕ) (x : Profile (G p)) (hx : x ∈ (inst p).Sol 0)
    (s : List Bool) (a b : Fin 2)
    (hn : ∀ t, raceAt p s (decide (a.val = 0)) t ≠ true) :
    value p x (addr p (encode s) ++ [joint p a b]) = 1 / 2 := by
  apply uniform_value
  intro g hg
  obtain ⟨l, rfl⟩ := hg
  rw [List.append_assoc, List.singleton_append]
  exact branch_uniform p x hx s a b l (hn _)

theorem favorable_move (p : ℕ → ℕ) (x : Profile (G p)) (hx : x ∈ (inst p).Sol 0)
    (s : List Bool) (a a' : Fin 2) (hne : a ≠ a')
    (hbetter : actionValue p x (addr p (encode s)) a' < actionValue p x (addr p (encode s)) a) :
    (x (player p 0)).prob (addr p (encode s)) (move p (player p 0) a') = 0 := by
  let h := addr p (encode s)
  let i := player p 0
  have hg := P4.Bellman.main_result.2.2.1 (inst p) (valid p) x i h (move p i a)
  have he := hg.trans (hx i h)
  have he' : (∑ u, (x i).prob h u *
      ((inst p).Qstar x i h (move p i a) - (inst p).Qstar x i h u)) ≤ (0 : ℝ) :=
    EReal.coe_le_coe_iff.mp he
  rw [act_sum] at he'
  let w (a : Fin 2) := (x i).prob h (move p i a)
  let q (a : Fin 2) := actionValue p x h a
  change w 0 * (q a - q 0) + w 1 * (q a - q 1) ≤ 0 at he'
  have hh : w a' * (q a - q a') ≤ 0 := by
    fin_cases a <;> fin_cases a'
    · exact (hne rfl).elim
    · change w 1 * (q 0 - q 1) ≤ 0
      change w 0 * (q 0 - q 0) + w 1 * (q 0 - q 1) ≤ 0 at he'
      simpa only [sub_self, mul_zero, zero_add] using he'
    · change w 0 * (q 1 - q 0) ≤ 0
      change w 0 * (q 1 - q 0) + w 1 * (q 1 - q 1) ≤ 0 at he'
      simpa only [sub_self, mul_zero, add_zero] using he'
    · exact (hne rfl).elim
  exact le_antisymm (nonpos_of_mul_nonpos_left hh (sub_pos.mpr hbetter)) ((x i).nonneg _ _)

def VertexProperty : Prop :=
  ∀ p : ℕ → ℕ, tree p ∈ WKLmv.dom → ∀ x ∈ (inst p).Sol 0, ∀ s : List Bool,
    (DiesFirst p s true → (x (rowOf (G p))).prob
      ((G p).decodeHist (addressCode (encode s))) (actOne (G p)) = 0) ∧
    (DiesFirst p s false → (x (rowOf (G p))).prob
      ((G p).decodeHist (addressCode (encode s))) (actOne (G p)) = 1)

theorem winning_action (p : ℕ → ℕ) (hp : tree p ∈ WKLmv.dom)
    (x : Profile (G p)) (hx : x ∈ (inst p).Sol 0) (s : List Bool) (a a' : Fin 2)
    (hne : a ≠ a') (hflip : decide (a'.val = 0) = !decide (a.val = 0))
    (hr : DiesFirst p s (decide (a.val = 0))) :
    (x (player p 0)).prob (addr p (encode s)) (move p (player p 0) a') = 0 := by
  let c := decide (a.val = 0)
  have he : ∃ d, raceAt p s c d = true := by
    obtain ⟨d, hd⟩ := hr
    exact ⟨d, (raceAt_iff p s c d).mpr hd⟩
  let d := Nat.find he
  have hd : raceAt p s c d = true := Nat.find_spec he
  have hmin : ∀ t < d, raceAt p s c t ≠ true := fun _ ht => Nat.find_min he ht
  have hn : ∀ t, raceAt p s (decide (a'.val = 0)) t ≠ true := by
    intro t ht
    apply race_exclusive hp hr
    rw [hflip] at ht
    exact ⟨t, (raceAt_iff ..).mp ht⟩
  have hb (b : Fin 2) := branch_advantage p x hx s a b d hd hmin
  have hl (b : Fin 2) := branch_baseline p x hx s a' b hn
  have hu : ∀ b, (inst p).pred x (player p 0) (addr p (encode s)) b = 1 / 2 :=
    row_uniform p x hx _ (rowTree_addr p s)
  apply favorable_move p x hx s a a' hne
  rw [uniform_action p x _ hu, uniform_action p x _ hu, hl 0, hl 1]
  linarith [hb 0, hb 1]

theorem vertex : VertexProperty := by
  intro p hp x hx s
  rw [history_addr]
  have ha : (actOne (G p) : (G p).Act (player p 0)) = move p (player p 0) 1 := by
    apply Fin.ext
    change 1 % (G p).nA (player p 0) = 1
    rw [action_count]
  have hprob (h : (G p).History) :
      (x (rowOf (G p))).prob h (actOne (G p)) =
        (x (player p 0)).prob h (move p (player p 0) 1) :=
    congrArg ((x (player p 0)).prob h) ha
  rw [hprob]
  refine ⟨?_, ?_⟩
  · intro hd
    exact winning_action p hp x hx s 0 1 (by decide) (by decide) hd
  · intro hd
    have hzero := winning_action p hp x hx s 1 0 (by decide) (by decide) hd
    have hs := (x (player p 0)).sum_one (addr p (encode s))
    rw [act_sum, hzero, zero_add] at hs
    exact hs

/-! ### The reductions on names -/

theorem named_path (vertex : VertexProperty) {p r : ℕ → ℕ}
    (hp : tree p ∈ WKLmv.dom) (hr : r ∈ (SolProblem D00 0).sol (encoder p)) :
    readout (pairStream p r) ∈ WKL.sol p := by
  obtain ⟨x, hx, hname⟩ := hr
  apply readout_path hp
  intro n hn
  let s := stem (pairStream p r) n
  let b := path (pairStream p r) n
  have ha := hname (rowOf (G p)) ((G p).decodeHist (addressCode (encode s))) (actOne (G p)) 2
  rw [query_index] at ha
  have hb : b = roundBit (r (index s)) := by
    change roundBit (pairStream p r (2 * index s + 1)) = _
    rw [paired_odd]
  have hv := vertex p hp x hx s
  change DiesFirst p s b at hn
  cases hbit : b with
  | false =>
    rw [hbit] at hn
    rw [hv.2 hn, abs_le] at ha
    have hge : (1 / 2 : ℚ) ≤ ratOfNat (r (index s)) := by
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      linarith [ha.1]
    rw [(roundBit_spec _).mpr hge] at hb
    exact Bool.false_ne_true (hbit.symm.trans hb)
  | true =>
    rw [hbit] at hn
    rw [hv.1 hn, abs_le] at ha
    have hge := (roundBit_spec _).mp (hb.symm.trans hbit)
    have hge' := (Rat.cast_le (K := ℝ)).mpr hge
    push_cast at hge'
    linarith [ha.2]

theorem sample_free_of_vertex (vertex : VertexProperty) : ZeroSampleFreeStatement := by
  obtain ⟨H, _, hH⟩ := effectiveEncoder.realizes
  obtain ⟨K, _, hK⟩ := effectiveReadout.realizes
  have hpdom {p : ℕ → ℕ} (hp : p ∈ WKL.dom) : tree p ∈ WKLmv.dom := by
    obtain ⟨T, ht, hd⟩ := hp
    change T = tree p at ht
    simpa only [ht] using hd
  refine ⟨H, K, addressCode, ?_, ?_⟩
  · intro p hp
    have hdom := encoder_dom p
    have total := P4.Existence.main_result.2.2.1 D00
      (fun p hp => (show (decodeInstance p).InD 0 (1 / 2) from hp.1).valid) 0 (by norm_num)
    exact ⟨encoder p, hH p, hdom, total _ hdom, fun r hr =>
      ⟨readout (pairStream p r), hK _, named_path vertex (hpdom hp) hr⟩⟩
  · intro p hp p' hp'
    have hEq := hp'.unique (hH p)
    subst p'
    refine ⟨vertex p (hpdom hp), ?_⟩
    intro r _ q hq n
    have hEq := hq.unique (hK (pairStream p r))
    subst q
    rw [query_index]
    exact readout_rule p r n

theorem enlarge {A B : Set (ℕ → ℕ)} (hAB : A ⊆ B)
    {H K : OCode} (h : ReducesVia H K WKL (SolProblem A 0)) :
    ReducesVia H K WKL (SolProblem B 0) := by
  intro p hp
  obtain ⟨p', hname, hdom, hnonempty, hdecode⟩ := h p hp
  exact ⟨p', hname, hAB hdom, hnonempty, hdecode⟩

theorem assemble (h : ZeroSampleFreeStatement) : ZeroStatement := by
  obtain ⟨H, K, hk, hr, hc⟩ := h
  have h0 : D00 ⊆ D 0 := fun _ hp => hp.1
  have h1 : D00 ⊆ D 1 := fun _ hp => D_zero_subset_D_one (h0 hp)
  exact ⟨⟨H, K, hk, hr, hc⟩, ⟨H, K, enlarge h0 hr⟩, ⟨H, K, enlarge h1 hr⟩⟩

end Proof

theorem main_result : ZeroStatement :=
  Proof.assemble (Proof.sample_free_of_vertex Proof.vertex)

end P4.ExactCells
