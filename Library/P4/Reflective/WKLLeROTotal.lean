import Library.P4.Targets
import Library.P4.Model.OracleCodes
import Library.P4.Model.WeihrauchPreorder
import Library.P4.Reflective.ROTotalTotality
import Library.P4.Model.Representations


namespace P4.WKLLeROTotal

/-!
# WKLLeROTotal — WKL reduces to RO-total, already in the fan-in ≤ 8 fragment

`WKLLeROTotal8Statement` (R.11) and `WKLLeROTotalStatement` (R.9) are the frozen targets of
`Library/P4/Targets.lean`, unchanged.  `≤W` is `P4.WeihrauchReducible`: two explicit oracle codes,
one call, the queried instance must have a solution, and **every** name of **every** consistent
table must decode to a path.
-/

open P4

/-- R.11 ∧ R.9, each exactly as frozen in `P4.Targets`. -/
def ROLowerStatement : Prop := WKLLeROTotal8Statement ∧ WKLLeROTotalStatement

namespace Proof

open Encodable
open P4.Representations.Proof (branchCode decode_branch_two rat_even rat_odd_neg)

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem primBit : Primrec bit :=
  Primrec.dom_bool bit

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

theorem dead_spec (p : ℕ → ℕ) (s : List Bool) (n : ℕ) :
    dead p s n = true ↔ ∀ u : List Bool, u.length = n → p (encode (s ++ u)) ≠ 1 := by
  simp only [dead, allBelow_spec, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_words u n).mpr hu)
    simpa [List.getD_eq_getElem, hi] using h i hi
  · intro h i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ ((mem_words _ _).mp (List.getElem_mem hi))

def tree (p : ℕ → ℕ) : Set (List Bool) := {s | p (encode s) = 1}

def extendible (p : ℕ → ℕ) (s : List Bool) : Prop := ∀ n, dead p s n ≠ true

theorem dead_mono {p : ℕ → ℕ}
    (closed : ∀ s t : List Bool, s <+: t → t ∈ tree p → s ∈ tree p)
    {s : List Bool} {n m : ℕ} (hnm : n ≤ m) (h : dead p s n = true) :
    dead p s m = true := by
  apply (dead_spec ..).mpr
  intro u hu hmem
  apply (dead_spec ..).mp h (u.take n) (by simp [hu, Nat.min_eq_left hnm])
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
  apply (dead_spec ..).mp hn (t.take n) (by simp [Nat.min_eq_left hlen])
  have htake := closed _ _ ⟨t.drop n, List.take_append_drop n t⟩ ht
  exact htake

theorem dead_children {p : ℕ → ℕ}
    (closed : ∀ s t : List Bool, s <+: t → t ∈ tree p → s ∈ tree p)
    {s : List Bool} {a b : ℕ}
    (hfalse : dead p (s ++ [false]) a = true) (htrue : dead p (s ++ [true]) b = true) :
    dead p s (max a b + 1) = true := by
  have h₀ := (dead_spec ..).mp (dead_mono closed (le_max_left a b) hfalse)
  have h₁ := (dead_spec ..).mp (dead_mono closed (le_max_right a b) htrue)
  apply (dead_spec ..).mpr
  intro u hu
  cases u with
  | nil => simp at hu
  | cons c u =>
    have hlen : u.length = max a b := by simpa using hu
    cases c
    · simpa [List.append_assoc] using h₀ u hlen
    · simpa [List.append_assoc] using h₁ u hlen

theorem extendible_child {p : ℕ → ℕ}
    (closed : ∀ s t : List Bool, s <+: t → t ∈ tree p → s ∈ tree p)
    {s : List Bool} (hs : extendible p s) :
    extendible p (s ++ [false]) ∨ extendible p (s ++ [true]) := by
  unfold extendible
  by_contra! h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  exact hs _ (dead_children closed ha hb)

theorem dead_zero {p : ℕ → ℕ} {s : List Bool} : dead p s 0 = true ↔ s ∉ tree p := by
  rw [dead_spec]
  exact ⟨fun h => by simpa [tree] using h [] rfl, fun h u hu => by
    simpa [tree, List.length_eq_zero_iff.mp hu] using h⟩

theorem extendible_mem {p : ℕ → ℕ} {s : List Bool} (hs : extendible p s) : s ∈ tree p := by
  by_contra hn
  exact hs 0 (dead_zero.mpr hn)

def missesWitness (d e : Bool) : Bool := !(d && !e)

def eventCheck (p : ℕ → ℕ) (b : Bool) (a : List Bool × ℕ) : Bool :=
  missesWitness (dead p (a.1 ++ [!b]) a.2) (dead p (a.1 ++ [b]) a.2)

/-- By stage `n`, some level rules out the opposite child while retaining child `b`. -/
def event (p : ℕ → ℕ) (s : List Bool) (b : Bool) (n : ℕ) : Bool :=
  !allBelow (fun i => eventCheck p b (s, i)) (n + 1)

theorem event_spec {p : ℕ → ℕ} {s : List Bool} {b : Bool} {n : ℕ} :
    event p s b n = true ↔
      ∃ i ≤ n, dead p (s ++ [!b]) i = true ∧ dead p (s ++ [b]) i ≠ true := by
  rw [event, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (allBelow _ _ = true) ↔ _
  rw [allBelow_spec]
  simp only [not_forall, Nat.lt_succ_iff, eventCheck, missesWitness, Bool.not_eq_true']
  simp only [Bool.eq_false_iff, not_not, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h⟩⟩

theorem event_mono {p : ℕ → ℕ} {s : List Bool} {b : Bool} {n m : ℕ} (h : n ≤ m)
    (he : event p s b n = true) : event p s b m = true := by
  obtain ⟨i, hi, hd⟩ := event_spec.mp he
  exact event_spec.mpr ⟨i, hi.trans h, hd⟩

theorem event_excl {p : ℕ → ℕ}
    (closed : ∀ s t : List Bool, s <+: t → t ∈ tree p → s ∈ tree p)
    {s : List Bool} {b : Bool} {n m : ℕ}
    (h : event p s b n = true) (h' : event p s (!b) m = true) : False := by
  obtain ⟨i, _, hi, hni⟩ := event_spec.mp h
  obtain ⟨j, _, hj, hnj⟩ := event_spec.mp h'
  rw [Bool.not_not] at hj
  exact (le_total i j).elim (fun hij => hnj (dead_mono closed hij hi))
    (fun hji => hni (dead_mono closed hji hj))

/-- One sample copies the value at the next stage of the same word. -/
def copyCode (k t : ℕ) : ℕ := branchCode 2 (Nat.pair k (t + 1)) 0 3

def circuitCode (p : ℕ → ℕ) (k t : ℕ) : ℕ :=
  match decode (α := List Bool) k with
  | none => 0
  | some s =>
    if event p s false t then 0 else if event p s true t then 3 else copyCode k t

def encoder (p : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then circuitCode p (n / 2).unpair.1 (n / 2).unpair.2 else Nat.pair 2 1

@[simp] theorem decode_zero : BCircuit.decode 0 = .leaf false := rfl
@[simp] theorem decode_three : BCircuit.decode 3 = .leaf true := rfl

@[simp] theorem decode_copy (k t : ℕ) :
    BCircuit.decode (copyCode k t) = .sample (Nat.pair k (t + 1)) (.leaf false) (.leaf true) := by
  simp [copyCode, decode_branch_two]

theorem roCircuit_encoder (p : ℕ → ℕ) (k t : ℕ) :
    roCircuit (encoder p) (Nat.pair k t) = BCircuit.decode (circuitCode p k t) := by
  simp [roCircuit, encoder]

theorem half_threshold (p : ℕ → ℕ) (n : ℕ) :
    roThreshold (encoder p) n = 1 / 2 := by
  have h₀ : (2 * n + 1) % 2 = 1 := by omega
  rw [roThreshold, encoder]
  simp [h₀, ratOfNat, clamp01]
  norm_num

theorem encoder_dom (p : ℕ → ℕ) : encoder p ∈ ROTotal8.dom := by
  refine ⟨Set.mem_univ _, ?_⟩
  intro n
  rw [← Nat.pair_unpair n, roCircuit_encoder]
  unfold circuitCode
  split
  · simp [BCircuit.sampleDepth]
  · split
    · simp [BCircuit.sampleDepth]
    · split <;> simp [BCircuit.sampleDepth]

theorem copy_acc (q : ℕ → ℝ) (k t : ℕ) :
    (BCircuit.sample (Nat.pair k (t + 1)) (.leaf false) (.leaf true)).acc q =
      q (Nat.pair k (t + 1)) := by
  simp [BCircuit.acc]

theorem force {p : ℕ → ℕ} {q : ℕ → ℝ}
    (closed : ∀ s t : List Bool, s <+: t → t ∈ tree p → s ∈ tree p)
    (hq : ROConsistent (encoder p) q) {s : List Bool} {b : Bool} {m : ℕ}
    (he : event p s b m = true) :
    ∀ t ≤ m, q (Nat.pair (encode s) t) = if b then 1 else 0 := by
  have rule (t : ℕ) :
      ((1 / 2 : ℝ) < (BCircuit.decode (circuitCode p (encode s) t)).acc q →
        q (Nat.pair (encode s) t) = 1) ∧
      ((BCircuit.decode (circuitCode p (encode s) t)).acc q < (1 / 2 : ℝ) →
        q (Nat.pair (encode s) t) = 0) := by
    simpa [half_threshold, roCircuit_encoder] using hq.2 (Nat.pair (encode s) t)
  have oneStep (t : ℕ)
      (next : event p s b t ≠ true → q (Nat.pair (encode s) (t + 1)) = if b then 1 else 0) :
      q (Nat.pair (encode s) t) = if b then 1 else 0 := by
    have opposite : event p s (!b) t = false := by
      cases h : event p s (!b) t
      · rfl
      · exact (event_excl closed he h).elim
    by_cases h : event p s b t = true
    · cases b with
      | false =>
        apply (rule t).2
        norm_num [circuitCode, encodek, h, BCircuit.acc]
      | true =>
        apply (rule t).1
        have hop : event p s false t = false := opposite
        norm_num [circuitCode, encodek, h, hop, BCircuit.acc]
    · have hself : event p s b t = false := Bool.eq_false_iff.mpr h
      cases b with
      | false =>
        apply (rule t).2
        have hop : event p s true t = false := opposite
        norm_num [circuitCode, encodek, hself, hop, copy_acc, next h]
      | true =>
        apply (rule t).1
        have hop : event p s false t = false := opposite
        norm_num [circuitCode, encodek, hself, hop, copy_acc, next h]
  intro t ht
  exact Nat.decreasingInduction (motive := fun t _ =>
    q (Nat.pair (encode s) t) = if b then 1 else 0)
    (fun t _ ih => oneStep t (fun _ => ih)) (oneStep m (fun h => (h he).elim)) ht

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

def sampleIndex (s : List Bool) : ℕ := Nat.pair (Nat.pair (encode s) 0) 2

def nextBit (r : ℕ → ℕ) (s : List Bool) : Bool := roundBit (r (sampleIndex s))

theorem nextBit_forced {r : ℕ → ℕ} {q : ℕ → ℝ} (hr : NamesTable r q)
    {s : List Bool} {b : Bool} (h : q (Nat.pair (encode s) 0) = if b then 1 else 0) :
    nextBit r s = b := by
  have herr := hr (Nat.pair (encode s) 0) 2
  rw [h] at herr
  have hspec := roundBit_spec (r (sampleIndex s))
  change |((ratOfNat (r (sampleIndex s)) : ℚ) : ℝ) - (if b then 1 else 0)| ≤
    (1 / 2 : ℝ) ^ 2 at herr
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  cases b with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have hhalf : (1 / 2 : ℝ) ≤ ((ratOfNat (r (sampleIndex s)) : ℚ) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hspec.mp ht)
    norm_num at hu
    linarith
  | true =>
    apply hspec.mpr
    have hhalf : (1 / 2 : ℝ) ≤ ((ratOfNat (r (sampleIndex s)) : ℚ) : ℝ) := by
      norm_num at hl
      linarith
    apply (Rat.cast_le (K := ℝ)).mp
    simpa using hhalf

def stem (r : ℕ → ℕ) : ℕ → List Bool :=
  Nat.rec [] (fun _ s => s ++ [nextBit r s])

def path (r : ℕ → ℕ) (n : ℕ) : Bool := nextBit r (stem r n)

theorem stem_eq (r : ℕ → ℕ) (n : ℕ) :
    stem r n = List.ofFn (fun i : Fin n => path r i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change stem r n ++ [path r n] = _
    rw [List.ofFn_succ']
    change stem r n ++ [path r n] = (List.ofFn (fun i : Fin n => path r i)).concat (path r n)
    rw [← ih, List.concat_eq_append]

theorem path_sol {p r : ℕ → ℕ} {q : ℕ → ℝ}
    (hdom : tree p ∈ WKLmv.dom) (hq : ROConsistent (encoder p) q) (hr : NamesTable r q) :
    (fun n => bit (path r n)) ∈ WKL.sol p := by
  have extend (n : ℕ) : extendible p (stem r n) := by
    induction n with
    | zero => exact root_extendible hdom.1 hdom.2
    | succ n ih =>
      let s := stem r n
      let b := nextBit r s
      change extendible p (s ++ [b])
      intro m hm
      have other : extendible p (s ++ [!b]) := by
        have hc := extendible_child hdom.1 ih
        cases hb : b
        · exact hc.resolve_left (fun h => h m (hb ▸ hm))
        · exact hc.resolve_right (fun h => h m (hb ▸ hm))
      have he : event p s (!b) m = true := by
        apply event_spec.mpr
        exact ⟨m, le_rfl, by simpa using hm, other m⟩
      have hb := nextBit_forced hr (force hdom.1 hq he 0 (Nat.zero_le _))
      change b = !b at hb
      cases hb' : b <;> simp [hb'] at hb
  refine ⟨tree p, path r, rfl, hdom, fun _ => rfl, fun n => ?_⟩
  rw [← stem_eq]
  exact extendible_mem (extend n)

/-- Run a stream operation on a finite list using zero for missing entries. -/
def OnLists {α β : Type} [Primcodable α] [Primcodable β]
    (f : (ℕ → ℕ) → α → β) : Prop :=
  Primrec (fun a : List ℕ × α => f (fun i => a.1.getD i 0) a.2)

namespace OnLists

theorem pure {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Primrec f) : OnLists (fun _ => f) := hf.comp Primrec.snd

theorem read : OnLists (fun g (i : ℕ) => g i) := Primrec.list_getD 0

theorem comp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : (ℕ → ℕ) → β → γ} {h : (ℕ → ℕ) → α → β}
    (hf : OnLists f) (hh : OnLists h) : OnLists (fun g a => f g (h g a)) :=
  Primrec.comp hf (Primrec.fst.pair hh)

theorem map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {h : (ℕ → ℕ) → α → β}
    (hf : Primrec f) (hh : OnLists h) : OnLists (fun g a => f (h g a)) :=
  Primrec.comp hf hh

theorem map₂ {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
    {f : β → γ → δ} {h : (ℕ → ℕ) → α → β} {j : (ℕ → ℕ) → α → γ}
    (hf : Primrec₂ f) (hh : OnLists h) (hj : OnLists j) :
    OnLists (fun g a => f (h g a) (j g a)) := Primrec₂.comp hf hh hj

theorem natRec {α β : Type} [Primcodable α] [Primcodable β]
    {base : (ℕ → ℕ) → α → β} {step : (ℕ → ℕ) → α × (ℕ × β) → β}
    (hb : OnLists base) (hs : OnLists step) :
    OnLists (fun g (a : α × ℕ) =>
      Nat.rec (motive := fun _ => β) (base g a.1) (fun n v => step g (a.1, n, v)) a.2) := by
  exact Primrec.nat_rec' (Primrec.snd.comp Primrec.snd)
    (Primrec.comp hb (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
    (Primrec.comp hs
      ((Primrec.fst.comp Primrec.fst).pair (((Primrec.fst.comp Primrec.snd).comp Primrec.fst).pair
        Primrec.snd))).to₂

end OnLists

theorem OnLists.choose {α β : Type} [Primcodable α] [Primcodable β]
    {test : (ℕ → ℕ) → α → Bool} {yes no : (ℕ → ℕ) → α → β}
    (ht : OnLists test) (hy : OnLists yes) (hn : OnLists no) :
    OnLists (fun p a => if test p a then yes p a else no p a) :=
  (Primrec.cond ht hy hn).of_eq (fun a => by
    let stream := fun i => a.1.getD i 0
    change (bif test stream a.2 then yes stream a.2 else no stream a.2) =
      (if test stream a.2 then yes stream a.2 else no stream a.2)
    cases test stream a.2 <;> rfl)

theorem onListsAll {α : Type} [Primcodable α]
    {f : (ℕ → ℕ) → α × ℕ → Bool} (hf : OnLists f) :
    OnLists (fun g (a : α × ℕ) => allBelow (fun i => f g (a.1, i)) a.2) := by
  apply OnLists.natRec (base := fun _ (_ : α) => true) (step := fun g a =>
    a.2.2 && f g (a.1, a.2.1))
  · exact OnLists.pure (Primrec.const true)
  · exact OnLists.map₂ Primrec.and
      (OnLists.pure (Primrec.snd.comp Primrec.snd))
      (hf.comp (OnLists.pure (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))))

theorem onListsDead : OnLists (fun p (a : List Bool × ℕ) => dead p a.1 a.2) := by
  have query : Primrec (fun a : (List Bool × List (List Bool)) × ℕ =>
      encode (a.1.1 ++ a.1.2.getD a.2 [])) :=
    Primrec.encode.comp (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
      ((Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have test : Primrec (fun x : ℕ => !(decide (x = 1))) :=
    Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
  exact (onListsAll (OnLists.map test (OnLists.read.comp (OnLists.pure query)))).comp
    (OnLists.pure ((Primrec.fst.pair (primWords.comp Primrec.snd)).pair
      (Primrec.list_length.comp (primWords.comp Primrec.snd))))

theorem onListsChild (c : Bool) :
    OnLists (fun p (a : List Bool × ℕ) => dead p (a.1 ++ [c]) a.2) := by
  have shift : Primrec (fun a : List Bool × ℕ => (a.1 ++ [c], a.2)) :=
    (Primrec.list_concat.comp Primrec.fst (Primrec.const c)).pair Primrec.snd
  exact OnLists.comp onListsDead (OnLists.pure shift)

theorem onListsEventCheck (b : Bool) : OnLists (fun p => eventCheck p b) := by
  have check : Primrec₂ missesWitness :=
    (Primrec.not.comp (Primrec.and.comp Primrec.fst (Primrec.not.comp Primrec.snd))).to₂
  exact OnLists.map₂ (f := missesWitness) check (onListsChild (!b)) (onListsChild b)

theorem onListsEvent (b : Bool) : OnLists (fun p (a : List Bool × ℕ) => event p a.1 b a.2) := by
  let shift (a : List ℕ × (List Bool × ℕ)) : List ℕ × (List Bool × ℕ) :=
    (a.1, a.2.1, a.2.2 + 1)
  have hshift : Primrec shift :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
  let scan (a : List ℕ × (List Bool × ℕ)) : Bool :=
    allBelow (fun i => eventCheck (fun j => a.1.getD j 0) b (a.2.1, i)) a.2.2
  have hscan : Primrec scan := onListsAll (onListsEventCheck b)
  change Primrec (fun a : List ℕ × (List Bool × ℕ) =>
    !(allBelow (fun i => eventCheck (fun j => a.1.getD j 0) b (a.2.1, i)) (a.2.2 + 1)))
  exact Primrec.not.comp (hscan.comp hshift)

def decodedWord (k : ℕ) : List Bool := (decode k).getD []

theorem primDecodedWord : Primrec decodedWord :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

theorem primCopyCode : Primrec₂ copyCode := by
  have hn := Primrec₂.natPair.comp Primrec.fst (Primrec.succ.comp Primrec.snd)
  have hl : Primrec (fun a : ℕ × ℕ => [Nat.pair a.1 (a.2 + 1), 0, 3]) :=
    Primrec.list_cons.comp hn (Primrec.const [0, 3])
  exact (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.encode.comp hl)) (Primrec.const 2)).to₂

theorem onListsDecodedEvent (b : Bool) :
    OnLists (fun p (a : ℕ × ℕ) => event p (decodedWord a.1) b a.2) := by
  let arg (a : List ℕ × (ℕ × ℕ)) : List ℕ × (List Bool × ℕ) :=
    (a.1, decodedWord a.2.1, a.2.2)
  have harg : Primrec arg :=
    Primrec.fst.pair ((primDecodedWord.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd))
  let run (a : List ℕ × (List Bool × ℕ)) : Bool :=
    event (fun j => a.1.getD j 0) a.2.1 b a.2.2
  have hrun : Primrec run := onListsEvent b
  change Primrec (fun a => run (arg a))
  exact hrun.comp harg

theorem onListsCircuit :
    OnLists (fun p (a : ℕ × ℕ) => circuitCode p a.1 a.2) := by
  let select (b : Bool) (x y : ℕ) : ℕ := bif b then x else y
  have constZero : Primrec₂ (fun b x => select b x 0) :=
    (Primrec.cond Primrec.fst Primrec.snd (Primrec.const 0)).to₂
  have constThree : Primrec₂ (fun b y => select b 3 y) :=
    (Primrec.cond Primrec.fst (Primrec.const 3) Primrec.snd).to₂
  have constZero' : Primrec₂ (fun b y => select b 0 y) :=
    (Primrec.cond Primrec.fst (Primrec.const 0) Primrec.snd).to₂
  have valid : Primrec (fun a : ℕ × ℕ => (decode (α := List Bool) a.1).isSome) :=
    Primrec.option_isSome.comp ((Primrec.decode (α := List Bool)).comp Primrec.fst)
  have copy : Primrec (fun a : ℕ × ℕ => copyCode a.1 a.2) := primCopyCode
  have high := OnLists.map₂ constThree (onListsDecodedEvent true) (OnLists.pure copy)
  have low := OnLists.map₂ constZero' (onListsDecodedEvent false) high
  have pick := OnLists.map₂ constZero (OnLists.pure valid) low
  unfold OnLists at pick ⊢
  refine pick.of_eq ?_
  rintro ⟨l, k, t⟩
  cases h : decode (α := List Bool) k <;> simp [h, circuitCode, decodedWord, select]

theorem primHalf : Primrec (fun n : ℕ => n / 2) :=
  Primrec.nat_div.comp Primrec.id (Primrec.const 2)

theorem primEven : PrimrecPred (fun n : ℕ => n % 2 = 0) :=
  Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)

theorem onListsEncoder : OnLists encoder := by
  have h := OnLists.map₂ (Primrec.cond Primrec.fst Primrec.snd (Primrec.const (Nat.pair 2 1))).to₂
    (OnLists.pure primEven.decide)
    (onListsCircuit.comp (OnLists.pure (Primrec.unpair.comp primHalf)))
  unfold OnLists at h ⊢
  exact h.of_eq (fun _ => by simp [encoder])

theorem primRoundBit : Primrec roundBit := by
  have ha : Primrec (fun v : ℕ => v.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hd : Primrec (fun v : ℕ => v.unpair.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)
  exact (Primrec.and.comp (primEven.decide.comp ha) (Primrec.nat_le.decide.comp hd ha)).of_eq
    (fun _ => by simp only [roundBit, Bool.decide_and])

theorem primSampleIndex : Primrec sampleIndex :=
  Primrec₂.natPair.comp (Primrec₂.natPair.comp Primrec.encode (Primrec.const 0)) (Primrec.const 2)

def oddPart (g : ℕ → ℕ) (i : ℕ) : ℕ := g (2 * i + 1)

def decoder (g : ℕ → ℕ) (n : ℕ) : ℕ := bit (path (oddPart g) n)

theorem onListsDecoder : OnLists decoder := by
  have hnext : OnLists (fun g s => nextBit (oddPart g) s) :=
    OnLists.map primRoundBit
      (OnLists.read.comp (OnLists.pure (Primrec.succ.comp
        (Primrec.nat_mul.comp (Primrec.const 2) primSampleIndex))))
  have hstep : OnLists (fun g (a : ℕ × (ℕ × List Bool)) =>
      a.2.2 ++ [nextBit (oddPart g) a.2.2]) :=
    OnLists.map₂ (f := fun (s : List Bool) (b : Bool) => s ++ [b]) Primrec.list_concat
      (OnLists.pure (Primrec.snd.comp Primrec.snd))
      (hnext.comp (OnLists.pure (Primrec.snd.comp Primrec.snd)))
  have hs : OnLists (fun g n => stem (oddPart g) n) :=
    (OnLists.natRec (OnLists.pure (Primrec.const ([] : List Bool))) hstep).comp
      (OnLists.pure ((Primrec.const 0).pair Primrec.id))
  exact OnLists.map primBit (hnext.comp hs)

/-- A strict upper bound on the codes of all binary words of length at most `n`. -/
def wordBound : ℕ → ℕ := Nat.rec 1 (fun _ x => Nat.pair 1 x + 1)

theorem primWordBound : Primrec wordBound :=
  Primrec.nat_rec₁ 1
    (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.snd)).to₂

theorem encode_lt_wordBound {s : List Bool} {n : ℕ} (h : s.length ≤ n) :
    encode s < wordBound n := by
  induction n generalizing s with
  | zero =>
    have : s = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst s
    decide
  | succ n ih =>
    cases s with
    | nil => simp [wordBound]
    | cons b s =>
      have hs : s.length ≤ n := by simpa using h
      rw [Encodable.encode_list_cons]
      change (Nat.pair (encode b) (encode s)).succ < (Nat.pair 1 (wordBound n)).succ
      apply Nat.succ_lt_succ
      refine (Nat.pair_lt_pair_right _ (ih hs)).trans_le ?_
      cases b
      · exact (Nat.pair_lt_pair_left _ (by decide : encode false < 1)).le
      · exact le_rfl

def encodeBound (n : ℕ) : ℕ :=
  wordBound ((decodedWord (n / 2).unpair.1).length + 1 + (n / 2).unpair.2)

theorem primEncodeBound : Primrec encodeBound :=
  primWordBound.comp (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.list_length.comp
      (primDecodedWord.comp ((Primrec.fst.comp Primrec.unpair).comp primHalf))))
    ((Primrec.snd.comp Primrec.unpair).comp primHalf))

theorem dead_agree {p p' : ℕ → ℕ} {s : List Bool} {i B : ℕ}
    (hlen : s.length + i ≤ B) (h : ∀ j < wordBound B, p j = p' j) :
    dead p s i = dead p' s i := by
  apply Bool.eq_iff_iff.mpr
  rw [dead_spec, dead_spec]
  have equal (u : List Bool) (hu : u.length = i) : p (encode (s ++ u)) = p' (encode (s ++ u)) :=
    h _ (encode_lt_wordBound (by simpa [hu] using hlen))
  exact ⟨fun hp u hu => equal u hu ▸ hp u hu, fun hp u hu => (equal u hu).symm ▸ hp u hu⟩

theorem event_agree {p p' : ℕ → ℕ} {s : List Bool} {b : Bool} {t : ℕ}
    (h : ∀ j < wordBound (s.length + 1 + t), p j = p' j) :
    event p s b t = event p' s b t := by
  apply Bool.eq_iff_iff.mpr
  rw [event_spec, event_spec]
  have eq (c : Bool) (i : ℕ) (hi : i ≤ t) :
      dead p (s ++ [c]) i = dead p' (s ++ [c]) i :=
    dead_agree (by simpa using Nat.add_le_add_left hi (s.length + 1)) h
  constructor <;> rintro ⟨i, hi, hd, hn⟩
  · exact ⟨i, hi, eq (!b) i hi ▸ hd, eq b i hi ▸ hn⟩
  · exact ⟨i, hi, (eq (!b) i hi).symm ▸ hd, (eq b i hi).symm ▸ hn⟩

theorem encoder_agree {p p' : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < encodeBound n, p j = p' j) : encoder p n = encoder p' n := by
  unfold encoder
  split
  · unfold circuitCode
    cases hd : decode (α := List Bool) (n / 2).unpair.1 with
    | none => rfl
    | some s =>
      have h' : ∀ j < wordBound (s.length + 1 + (n / 2).unpair.2), p j = p' j := by
        simpa [encodeBound, decodedWord, hd] using h
      simp only [event_agree (b := false) h', event_agree (b := true) h']
  · rfl

def decodeBound (n : ℕ) : ℕ :=
  2 * Nat.pair (Nat.pair (wordBound n) 0) 2 + 1

theorem primDecodeBound : Primrec decodeBound :=
  Primrec.nat_double_succ.comp (Primrec₂.natPair.comp
    (Primrec₂.natPair.comp primWordBound (Primrec.const 0)) (Primrec.const 2))

theorem sampleIndex_lt_decodeBound {s : List Bool} {n : ℕ} (h : s.length ≤ n) :
    2 * sampleIndex s + 1 < decodeBound n := by
  have hh := Nat.pair_lt_pair_left 2 (Nat.pair_lt_pair_left 0 (encode_lt_wordBound h))
  unfold sampleIndex decodeBound
  omega

@[simp] theorem stem_length (r : ℕ → ℕ) (n : ℕ) : (stem r n).length = n := by
  rw [stem_eq, List.length_ofFn]

theorem decoder_agree {g g' : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < decodeBound n, g j = g' j) : decoder g n = decoder g' n := by
  have next {s : List Bool} (hs : s.length ≤ n) :
      nextBit (oddPart g) s = nextBit (oddPart g') s := by
    unfold nextBit oddPart
    rw [h _ (sampleIndex_lt_decodeBound hs)]
  have same (i : ℕ) (hi : i ≤ n) : stem (oddPart g) i = stem (oddPart g') i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change stem (oddPart g) i ++ [nextBit (oddPart g) (stem (oddPart g) i)] =
        stem (oddPart g') i ++ [nextBit (oddPart g') (stem (oddPart g') i)]
      rw [next (by simpa using Nat.le_of_succ_le hi), ih (Nat.le_of_succ_le hi)]
  unfold decoder path
  rw [next (by simp), same n le_rfl]

open P4.OracleCodes (prefixOf)

theorem realizes_of_bound {f : (ℕ → ℕ) → ℕ → ℕ} {bound : ℕ → ℕ}
    (hf : OnLists f) (hb : Primrec bound)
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

theorem reductions : ROLowerStatement := by
  obtain ⟨H, hH⟩ := realizes_of_bound onListsEncoder primEncodeBound encoder_agree
  obtain ⟨K, hK⟩ := realizes_of_bound onListsDecoder primDecodeBound decoder_agree
  have post (p : ℕ → ℕ) (hp : tree p ∈ WKLmv.dom) (r : ℕ → ℕ)
      (hr : r ∈ ROTotal.sol (encoder p)) :
      ∃ v, Realizes K (pairStream p r) v ∧ v ∈ WKL.sol p := by
    obtain ⟨q, hq, hn⟩ := hr
    refine ⟨decoder (pairStream p r), hK _, ?_⟩
    have hodd : oddPart (pairStream p r) = r := by
      funext i
      unfold oddPart pairStream
      rw [show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
      rfl
    change (fun n => bit (path (oddPart (pairStream p r)) n)) ∈ WKL.sol p
    rw [hodd]
    exact path_sol hp hq hn
  have red8 : ReducesVia H K WKL ROTotal8 := by
    rintro p ⟨T, hT, hp⟩
    change T = tree p at hT
    subst T
    exact ⟨encoder p, hH p, encoder_dom p,
      P4.ROTotalTotality.main_result.1 _ (Set.mem_univ _), post p hp⟩
  refine ⟨⟨H, K, red8⟩, ⟨H, K, ?_⟩⟩
  intro p hp
  obtain ⟨s, hs, hd, hn, hk⟩ := red8 p hp
  exact ⟨s, hs, hd.1, hn, hk⟩

end Proof

theorem main_result : ROLowerStatement := Proof.reductions

end P4.WKLLeROTotal
