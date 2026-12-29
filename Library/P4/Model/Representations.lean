import Library.P4.Targets


namespace P4.Representations

/-!
# Representations — adequacy of the representations and translation of the alternate ones

Two frozen targets of `Library/P4/Targets.lean`, unchanged — every instance has a name under the
total decoder `decodeInstance`, every profile has a name under the query representation, names of
profiles and of tables determine their points (`SRepresentationStatement`, first sentence of S.14);
`D_0 ⊆ D_1 ⊆ MAIN` (`SDomainInclusionStatement`, S.13) — together with the second sentence of
S.14:

> for every alternate representation used anywhere in the program (strict versus non-strict
> 2^(−n) precision, typed versus clamped game names, circuits versus decision trees), give oracle
> codes translating names both ways.

The frozen definitions contain one representation of each kind (non-strict precision, clamped
names, decision trees).  The three alternates are the readings that `phase0/SCOPE.md` (A1, A2, A19)
sets aside as computably inter-translatable; they are defined here, and for each pair the
translations are explicit `OCode`s, chosen
before the name, mapping every name of a point to a name of **the same** point.
-/

open P4

/-! ## Alternate representation 1: strict precision (SCOPE.md A1) -/

/-- The query representation of profiles with **strict** precision: every query `(i,h,a,n)`
returns a rational at distance `< 2^{-n}` from `x_i(a | h)` (the frozen `NamesProfile` has `≤`). -/
def NamesProfileStrict (G : Game) (q : ℕ → ℕ) (x : Profile G) : Prop :=
  ∀ (i : G.Player) (h : G.History) (a : G.Act i) (n : ℕ),
    |((ratOfNat (q (queryCode i h a n)) : ℚ) : ℝ) - (x i).prob h a| < (1 / 2 : ℝ) ^ n

/-- Cauchy names of real tables with **strict** precision (the frozen `NamesTable` has `≤`). -/
def NamesTableStrict (r : ℕ → ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ n m : ℕ, |((ratOfNat (r (Nat.pair n m)) : ℚ) : ℝ) - q n| < (1 / 2 : ℝ) ^ m

/-- Strict and non-strict precision are computably inter-translatable, for profiles and for
tables: one pair of oracle codes each, the same for every game, mapping every name of a point to a
name of **the same** point. -/
def StrictPrecisionStatement : Prop :=
  (∃ H K : OCode,
    (∀ (G : Game) (q : ℕ → ℕ) (x : Profile G), NamesProfile G q x →
      ∃ q', Realizes H q q' ∧ NamesProfileStrict G q' x) ∧
    (∀ (G : Game) (q : ℕ → ℕ) (x : Profile G), NamesProfileStrict G q x →
      ∃ q', Realizes K q q' ∧ NamesProfile G q' x)) ∧
  (∃ H K : OCode,
    (∀ (r : ℕ → ℕ) (q : ℕ → ℝ), NamesTable r q →
      ∃ r', Realizes H r r' ∧ NamesTableStrict r' q) ∧
    (∀ (r : ℕ → ℕ) (q : ℕ → ℝ), NamesTableStrict r q →
      ∃ r', Realizes K r r' ∧ NamesTable r' q))

/-! ## Alternate representation 2: typed instance names (SCOPE.md A2) -/

/-- **Typed** names of instances: the entries are read literally, without offsets and without
clamping.  Entry `⟨0,0⟩` is `k`, entry `⟨1,j⟩` is `nA j`, entry `⟨2,⟨i, code a⟩⟩` is a code of the
reward `u i a`, entry `⟨3,0⟩` is a code of `δ`; the entries with tags `4, 5, 6` are as in
`decodeInstance`.  A stream is a typed name only if its entries are well-typed (`k ≥ 2`, action
counts `≥ 2`, rewards in `[0,1]`, `0 ≤ δ < 1`): unlike `decodeInstance`, this representation is
partial. -/
def NamesInstanceTyped (p : ℕ → ℕ) (I : Instance) : Prop :=
  p (Nat.pair 0 0) = I.G.k ∧
  (∀ j : I.G.Player, p (Nat.pair 1 j) = I.G.nA j) ∧
  (∀ (i : I.G.Player) (a : I.G.JointAction),
    ratOfNat (p (Nat.pair 2 (Nat.pair i (codeJoint a)))) = I.G.u i a) ∧
  ratOfNat (p (Nat.pair 3 0)) = I.G.δ ∧
  (∀ (i : I.G.Player) (t : ℕ), ratOfNat (p (Nat.pair 4 (Nat.pair i t))) = I.w i t) ∧
  (∀ (i : I.G.Player) (n : ℕ), p (Nat.pair 5 (Nat.pair i n)) = I.tailMod i n) ∧
  (∀ (i : I.G.Player) (n : ℕ) (h : I.G.History),
    I.G.decodeTree i (p (Nat.pair 6 (Nat.pair i (Nat.pair n (codeHist h))))) = I.tree i n h)

/-- Typed and clamped instance names are computably inter-translatable: one oracle code maps every
typed name of an instance to a `decodeInstance` name of the same instance, and one oracle code
maps every stream to a typed name of the instance it names under `decodeInstance`.  Every instance
has a typed name (so the first translation is not about an empty class). -/
def TypedNamesStatement : Prop :=
  (∀ I : Instance, ∃ p, NamesInstanceTyped p I) ∧
  ∃ H K : OCode,
    (∀ (p : ℕ → ℕ) (I : Instance), NamesInstanceTyped p I →
      ∃ p', Realizes H p p' ∧ decodeInstance p' = I) ∧
    (∀ p : ℕ → ℕ, ∃ p', Realizes K p p' ∧ NamesInstanceTyped p' (decodeInstance p))

/-! ## Alternate representation 3: sample circuits with sharing (SCOPE.md A19) -/

/-- A node of a binary rational sample circuit with sharing.  A circuit is a list of nodes; `lo`
and `hi` are positions of **earlier** nodes of the list, which may be referenced by any number of
later nodes (sharing).  `leaf b` outputs `b`; `coin r _ lo hi` tosses a rational coin and continues
in node `hi` with probability `r`, in `lo` otherwise; `sample m lo hi` draws a fresh
`Bernoulli(q m)` sample and continues in `hi` on `1`, in `lo` on `0`. -/
inductive SNode where
  | leaf (b : Bool) : SNode
  | coin (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) (lo hi : ℕ) : SNode
  | sample (m lo hi : ℕ) : SNode

/-- The decision tree of a node, given the trees `ts` of the earlier nodes.  A reference that is
not to an earlier node is read as `leaf false`. -/
def SNode.toTree (ts : List BCircuit) : SNode → BCircuit
  | .leaf b => BCircuit.leaf b
  | .coin r hr lo hi =>
      BCircuit.coin r hr (ts.getD lo (BCircuit.leaf false)) (ts.getD hi (BCircuit.leaf false))
  | .sample m lo hi =>
      BCircuit.sample m (ts.getD lo (BCircuit.leaf false)) (ts.getD hi (BCircuit.leaf false))

/-- The decision trees of all nodes of a circuit, in order. -/
def SNode.unfoldAll (C : List SNode) : List BCircuit :=
  C.foldl (fun ts nd => ts ++ [nd.toTree ts]) []

/-- The unfolding of a circuit with sharing: the decision tree of its last node (`leaf false` for
the empty circuit).  Each shared node is copied once per reference. -/
def SNode.unfold (C : List SNode) : BCircuit :=
  (SNode.unfoldAll C).getLastD (BCircuit.leaf false)

/-- Acceptance probability of a node, given the acceptance probabilities `vs` of the earlier
nodes (a reference that is not to an earlier node counts `0`). -/
def SNode.accStep (q : ℕ → ℝ) (vs : List ℝ) : SNode → ℝ
  | .leaf b => if b then 1 else 0
  | .coin r _ lo hi => (1 - (r : ℝ)) * vs.getD lo 0 + (r : ℝ) * vs.getD hi 0
  | .sample m lo hi => (1 - q m) * vs.getD lo 0 + q m * vs.getD hi 0

/-- `Pr[C(q) = 1]` for a circuit with sharing, computed node by node without unfolding. -/
def SNode.acc (q : ℕ → ℝ) (C : List SNode) : ℝ :=
  (C.foldl (fun vs nd => vs ++ [nd.accStep q vs]) []).getLastD 0

/-- Total decoder of nodes: tag `c % 3`, arguments from `c / 3` (`leaf`: bit `(c/3) % 2`;
`coin`: the list `[r, lo, hi]`, `r` clamped into `[0,1]`; `sample`: the list `[m, lo, hi]`). -/
def SNode.decode (c : ℕ) : SNode :=
  if c % 3 = 0 then SNode.leaf (decide ((c / 3) % 2 = 1))
  else if c % 3 = 1 then
    SNode.coin (clamp01 (ratOfNat (nth (c / 3) 0))) (clamp01_mem _) (nth (c / 3) 1) (nth (c / 3) 2)
  else SNode.sample (nth (c / 3) 0) (nth (c / 3) 1) (nth (c / 3) 2)

/-- Total decoder of circuits with sharing: the list of nodes coded by `c`. -/
def SNode.decodeCircuit (c : ℕ) : List SNode := (listOf c).map SNode.decode

/-- Circuits with sharing and decision trees are computably inter-translatable as RO-total input
names.  Every circuit with sharing has a code; its acceptance probability is that of its unfolding;
one oracle code maps every stream of circuit codes and thresholds to a stream of tree codes naming,
entry by entry, **the unfolding itself** with the same threshold entry, and one oracle code maps
every RO-total input stream to a stream of circuit codes whose unfoldings are, entry by entry, the
given trees.  Since the trees are equal, acceptance probabilities and the number of samples per
execution (`BCircuit.sampleDepth`, hence the fan-in ≤ 8 fragment) are preserved both ways. -/
def CircuitTranslationStatement : Prop :=
  (∀ C : List SNode, ∃ c, SNode.decodeCircuit c = C) ∧
  (∀ (C : List SNode) (q : ℕ → ℝ), SNode.acc q C = (SNode.unfold C).acc q) ∧
  ∃ H K : OCode,
    (∀ s : ℕ → ℕ, ∃ s', Realizes H s s' ∧ ∀ n, s' (2 * n + 1) = s (2 * n + 1) ∧
      roCircuit s' n = SNode.unfold (SNode.decodeCircuit (s (2 * n)))) ∧
    (∀ s : ℕ → ℕ, ∃ s', Realizes K s s' ∧ ∀ n, s' (2 * n + 1) = s (2 * n + 1) ∧
      SNode.unfold (SNode.decodeCircuit (s' (2 * n))) = roCircuit s n)

/-- S.14 (the frozen `SRepresentationStatement` and the three translation clauses of the row) ∧
S.13 (exactly as frozen in `P4.Targets`). -/
def ReprStatement : Prop :=
  SRepresentationStatement ∧ SDomainInclusionStatement ∧
  StrictPrecisionStatement ∧ TypedNamesStatement ∧ CircuitTranslationStatement

namespace Proof
def embed : Nat.Partrec.Code → OCode
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair f g => .pair (embed f) (embed g)
  | .comp f g => .comp (embed f) (embed g)
  | .prec f g => .prec (embed f) (embed g)
  | .rfind' f => .rfind' (embed f)

theorem eval_embed (g : ℕ → ℕ) (c : Nat.Partrec.Code) :
    (embed c).eval g = c.eval := by
  induction c <;> simp only [embed, OCode.eval, Nat.Partrec.Code.eval, *] <;> rfl

theorem totalCode {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ c : OCode, ∀ g n, c.eval g n = Part.some (f n) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf.to_comp.partrec)
  exact ⟨embed c, fun g n => by rw [eval_embed, hc]; rfl⟩

theorem eval_pair (g : ℕ → ℕ) (f h : OCode) (n : ℕ) :
    (OCode.pair f h).eval g n =
      (f.eval g n).bind (fun a => (h.eval g n).map (Nat.pair a)) := by
  simp [OCode.eval, Seq.seq, ← Part.bind_some_eq_map, Part.bind_assoc, Part.bind_some]

theorem entryCode {f : ℕ → ℕ → ℕ} {k : ℕ → ℕ} (hf : Primrec₂ f) (hk : Primrec k) :
    ∃ c : OCode, ∀ p, Realizes c p (fun n => f n (p (k n))) := by
  obtain ⟨F, hF⟩ := totalCode (Primrec₂.unpaired.mpr hf)
  obtain ⟨K, hK⟩ := totalCode hk
  let idCode : OCode := .pair .left .right
  have hid (p : ℕ → ℕ) (n : ℕ) : idCode.eval p n = Part.some n := by
    rw [show idCode = .pair .left .right by rfl, eval_pair]
    change (Part.some n.unpair.1).bind (fun a =>
      (Part.some n.unpair.2).map (Nat.pair a)) = Part.some n
    rw [Part.bind_some, Part.map_some, Nat.pair_unpair]
  refine ⟨.comp F (.pair idCode (.comp .oracle K)), fun p n => ?_⟩
  have hread : (OCode.comp .oracle K).eval p n = Part.some (p (k n)) := by
    simp [OCode.eval, hK, Part.bind_some]
  change f n (p (k n)) ∈ ((OCode.pair idCode (.comp .oracle K)).eval p n).bind (fun v => F.eval p v)
  rw [eval_pair, hid, hread, Part.bind_some, Part.map_some, Part.bind_some, hF]
  simp [Nat.unpaired]

theorem primLeft : Primrec (fun n : ℕ => n.unpair.1) :=
  Primrec.fst.comp Primrec.unpair

theorem primRight : Primrec (fun n : ℕ => n.unpair.2) :=
  Primrec.snd.comp Primrec.unpair

def bump (g : ℕ → ℕ) (n : ℕ) : ℕ := Nat.pair n.unpair.1 (g n.unpair.2)

theorem primBump {g : ℕ → ℕ} (hg : Primrec g) : Primrec (bump g) :=
  Primrec₂.natPair.comp primLeft (hg.comp primRight)

theorem precisionDrop (n : ℕ) : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n := by
  rw [pow_succ]
  have h : 0 < (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem strictPrecision : StrictPrecisionStatement := by
  obtain ⟨H, hH⟩ := entryCode (f := fun _ v => v)
    Primrec₂.right (primBump (primBump (primBump Primrec.succ)))
  obtain ⟨J, hJ⟩ := entryCode (f := fun _ v => v) Primrec₂.right (primBump Primrec.succ)
  constructor
  · refine ⟨H, .oracle, ?_, ?_⟩
    · intro G q x hx
      refine ⟨_, hH q, ?_⟩
      intro i h a n
      simpa only [queryCode, bump, Nat.unpair_pair] using
        (hx i h a (n + 1)).trans_lt (precisionDrop n)
    · exact fun G q x hx => ⟨q, realizes_oracle q, fun i h a n => (hx i h a n).le⟩
  · refine ⟨J, .oracle, ?_, ?_⟩
    · intro r q hq
      refine ⟨_, hJ r, ?_⟩
      intro n m
      simpa only [bump, Nat.unpair_pair] using (hq n (m + 1)).trans_lt (precisionDrop m)
    · exact fun r q hq => ⟨r, realizes_oracle r, fun n m => (hq n m).le⟩

theorem ratSurj (r : ℚ) : ∃ c, ratOfNat c = r := by
  have hd : (r.den - 1 : ℕ) + 1 = r.den := by have := r.den_pos; omega
  have hden := congrArg (fun n : ℕ => (n : ℚ)) hd
  simp only [Nat.cast_add, Nat.cast_one] at hden
  by_cases hn : 0 ≤ r.num
  · refine ⟨Nat.pair (2 * r.num.natAbs) (r.den - 1), ?_⟩
    have hz : ((r.num.natAbs : ℕ) : ℤ) = r.num := Int.natAbs_of_nonneg hn
    simp only [ratOfNat, Nat.unpair_pair, show 2 * r.num.natAbs % 2 = 0 by omega,
      ite_true, show 2 * r.num.natAbs / 2 = r.num.natAbs by omega]
    rw [hden]
    exact_mod_cast (show (r.num.natAbs : ℚ) / (r.den : ℚ) = r by
      rw [← Int.cast_natCast, hz, Rat.num_div_den])
  · have hp : 0 < r.num.natAbs := by omega
    refine ⟨Nat.pair (2 * r.num.natAbs - 1) (r.den - 1), ?_⟩
    have hz : -((r.num.natAbs : ℕ) : ℤ) = r.num := by omega
    simp only [ratOfNat, Nat.unpair_pair, show (2 * r.num.natAbs - 1) % 2 ≠ 0 by omega,
      ite_false, show (2 * r.num.natAbs - 1 + 1) / 2 = r.num.natAbs by omega]
    rw [hden, ← Int.cast_natCast, ← Int.cast_neg, hz,
      Rat.num_div_den]

noncomputable def encRat (r : ℚ) : ℕ := (ratSurj r).choose

@[simp] theorem rat_enc (r : ℚ) : ratOfNat (encRat r) = r := (ratSurj r).choose_spec

theorem clamp_eq {r : ℚ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : clamp01 r = r := by
  simp [clamp01, min_eq_right h₁, max_eq_right h₀]

@[simp] theorem player_val (G : Game) (i : G.Player) : G.decodePlayer i = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

@[simp] theorem act_val (G : Game) (i : G.Player) (a : G.Act i) : G.decodeAct i a = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem approxExists (x : ℝ) (n : ℕ) :
    ∃ c : ℕ, |(ratOfNat c : ℝ) - x| ≤ (1 / 2 : ℝ)^n := by
  have hp : 0 < (1 / 2 : ℝ)^n := by positivity
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (show x - (1 / 2 : ℝ)^n < x + (1 / 2 : ℝ)^n by linarith)
  refine ⟨encRat r, ?_⟩
  rw [rat_enc, abs_le]
  constructor <;> linarith

theorem profileSurj (G : Game) : (profileRep G).Surjective := by
  intro x
  let coord (i : G.Player) (h : G.History) (a : ℕ) := (x i).prob h (G.decodeAct i a)
  let read (k : ℕ) :=
    let i := G.decodePlayer k.unpair.1
    let h := G.decodeHist k.unpair.2.unpair.1
    (approxExists (coord i h k.unpair.2.unpair.2.unpair.1) k.unpair.2.unpair.2.unpair.2).choose
  refine ⟨read, ?_⟩
  change NamesProfile G read x
  intro i h a n
  have he : read (queryCode i h a n) = (approxExists ((x i).prob h a) n).choose := by
    simp only [read, queryCode, Nat.unpair_pair, player_val, Game.decodeHist_codeHist]
    simp only [coord, act_val]
  rw [he]
  exact (approxExists ((x i).prob h a) n).choose_spec

theorem approxUnique {x y : ℝ} {a : ℕ → ℝ}
    (hx : ∀ n, |a n - x| ≤ (1 / 2 : ℝ)^n)
    (hy : ∀ n, |a n - y| ≤ (1 / 2 : ℝ)^n) : x = y := by
  by_contra h
  have hp : 0 < |x - y| / 2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp (show (1 / 2 : ℝ) < 1 by norm_num)
  have ht := abs_sub_le x (a n) y
  rw [abs_sub_comm x (a n)] at ht
  linarith [hx n, hy n]

theorem profileUnique (G : Game) : (profileRep G).SingleValued := by
  intro q x y hx hy
  change NamesProfile G q x at hx
  change NamesProfile G q y at hy
  funext i
  have hprob : (x i).prob = (y i).prob := by
    funext h a
    exact approxUnique (hx i h a) (hy i h a)
  generalize x i = u at *
  generalize y i = v at *
  cases u
  cases v
  cases hprob
  rfl

theorem tableUnique : tableRep.SingleValued := by
  intro r x y hx hy
  change NamesTable r x at hx
  change NamesTable r y at hy
  funext n
  exact approxUnique (hx n) (hy n)

abbrev listCode (l : List ℕ) : ℕ := Encodable.encode l

@[simp] theorem list_decode (l : List ℕ) : listOf (listCode l) = l :=
  Denumerable.ofNat_encode l

@[simp] theorem nth_encode (l : List ℕ) (n : ℕ) : nth (listCode l) n = l.getD n 0 := by
  simp [nth]

theorem mem_lt_code {a : ℕ} {l : List ℕ} (h : a ∈ l) : a < listCode l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    change a < Nat.pair b (listCode l) + 1
    rcases List.mem_cons.mp h with rfl | ha
    · exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
    · exact (ih ha).trans (Nat.lt_succ_of_le (Nat.right_le_pair _ _))

theorem nth_lt_of_pos {c : ℕ} (hc : 0 < c) (n : ℕ) : nth c n < c := by
  unfold nth
  cases h : (listOf c)[n]? with
  | none => simpa [List.getD, h] using hc
  | some a =>
    simp only [List.getD, h, Option.getD_some]
    have hm : a ∈ listOf c := List.mem_of_getElem? h
    simpa [listOf, Denumerable.encode_ofNat] using mem_lt_code hm

theorem nth_div_lt {c : ℕ} (hc : 0 < c) (n : ℕ) : nth (c / 3) n < c := by
  by_cases h : 0 < c / 3
  · exact (nth_lt_of_pos h n).trans (by omega)
  · have hh : c / 3 = 0 := by omega
    rw [hh]
    have hz : listOf 0 = [] := by
      exact list_decode []
    simpa [nth, hz] using hc

def triple (a b c : ℕ) : ℕ := listCode [a,b,c]

def branchCode (tag a b c : ℕ) : ℕ := 3 * triple a b c + tag

theorem branch_mod (t a b c : ℕ) (h : t < 3) : branchCode t a b c % 3 = t := by
  unfold branchCode
  omega

theorem branch_div (t a b c : ℕ) (h : t < 3) : branchCode t a b c / 3 = triple a b c := by
  unfold branchCode
  omega

@[simp] theorem triple_nth0 (a b c : ℕ) : nth (triple a b c) 0 = a := by
  rw [triple, nth_encode]
  rfl

@[simp] theorem triple_nth1 (a b c : ℕ) : nth (triple a b c) 1 = b := by
  rw [triple, nth_encode]
  rfl

@[simp] theorem triple_nth2 (a b c : ℕ) : nth (triple a b c) 2 = c := by
  rw [triple, nth_encode]
  rfl

theorem branch_child (t a b c : ℕ) : b < branchCode t a b c ∧ c < branchCode t a b c := by
  have hb : b < triple a b c := mem_lt_code (by simp)
  have hc : c < triple a b c := mem_lt_code (by simp)
  unfold branchCode
  omega

noncomputable def encOpp {G : Game} {i : G.Player} (b : G.OppAction i) : ℕ :=
  listCode (List.ofFn fun j : G.Player => if h : j ≠ i then (b ⟨j, h⟩ : ℕ) else 0)

@[simp] theorem decode_encOpp {G : Game} {i : G.Player} (b : G.OppAction i) :
    G.decodeOpp i (encOpp b) = b := by
  funext j
  have hj : (j.1 : ℕ) < G.k := j.1.isLt
  simp [Game.decodeOpp, encOpp, List.getD, hj, j.2]

noncomputable def encTree {G : Game} {i : G.Player} : DTree G i → ℕ
  | .leaf b => 3 * encOpp b
  | .coin r _ lo hi => branchCode 1 (encRat r) (encTree lo) (encTree hi)
  | .sample j h kids => branchCode 2 j (codeHist h) (listCode (List.ofFn fun a => encTree (kids a)))

theorem decode_encTree_fuel {G : Game} {i : G.Player} (T : DTree G i) :
    ∀ f, encTree T ≤ f → G.decodeTreeFuel i f (encTree T) = T := by
  induction T with
  | leaf b =>
    intro f hf
    cases f with
    | zero =>
      have hz : 3 * encOpp b = 0 := by simpa [encTree] using hf
      have hb : encOpp b = 0 := by omega
      simp only [encTree, hz, Game.decodeTreeFuel]
      simpa only [hb] using congrArg DTree.leaf (decode_encOpp b)
    | succ f =>
      simp [encTree, Game.decodeTreeFuel]
  | coin r hr lo hi ihlo ihhi =>
    intro f hf
    have hc := branch_child 1 (encRat r) (encTree lo) (encTree hi)
    simp only [encTree] at hf ⊢
    cases f with
    | zero => omega
    | succ f =>
      simp [Game.decodeTreeFuel, branch_mod _ _ _ _ (by decide : 1 < 3),
        branch_div _ _ _ _ (by decide : 1 < 3), clamp_eq hr.1 hr.2,
        ihlo f (by omega), ihhi f (by omega)]
  | sample j h kids ih =>
    intro f hf
    let l := List.ofFn fun a => encTree (kids a)
    have hc := branch_child 2 (j : ℕ) (codeHist h) (listCode l)
    change branchCode 2 (j : ℕ) (codeHist h) (listCode l) ≤ f at hf
    cases f with
    | zero => omega
    | succ f =>
      change G.decodeTreeFuel i (f + 1) (branchCode 2 j (codeHist h) (listCode l)) = _
      simp only [Game.decodeTreeFuel, branch_mod _ _ _ _ (by decide : 2 < 3),
        show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ite_false]
      let mk (j' : G.Player) : DTree G i :=
        .sample j' h (fun a => G.decodeTreeFuel i f (nth (listCode l) a))
      rw [branch_div _ _ _ _ (by decide : 2 < 3), triple_nth1, triple_nth2,
        Game.decodeHist_codeHist]
      change mk (G.decodePlayer (nth (triple j (codeHist h) (listCode l)) 0)) = _
      rw [triple_nth0, player_val]
      apply congrArg (DTree.sample j h)
      funext a
      have ha : a.val < G.nA j := a.isLt
      have hn : nth (listCode l) a = encTree (kids a) := by
        rw [nth_encode]
        simp [l, List.getD, ha]
      rw [hn]
      apply ih
      have hm : encTree (kids a) ∈ l := List.mem_ofFn.mpr ⟨a, rfl⟩
      have := mem_lt_code hm
      omega

@[simp] theorem decode_encTree {G : Game} {i : G.Player} (T : DTree G i) :
    G.decodeTree i (encTree T) = T := decode_encTree_fuel T _ le_rfl

noncomputable def treeEntry (I : Instance) (i : I.G.Player) (n : ℕ) (h : I.G.History) : ℕ :=
  encTree (I.tree i n h)

noncomputable def typedName (I : Instance) (m : ℕ) : ℕ :=
  let v := m.unpair.2
  let i := I.G.decodePlayer v.unpair.1
  match m.unpair.1 with
  | 0 => I.G.k
  | 1 => I.G.nA (I.G.decodePlayer v)
  | 2 => encRat (I.G.u i (I.G.decodeJoint v.unpair.2))
  | 3 => encRat I.G.δ
  | 4 => encRat (I.w i v.unpair.2)
  | 5 => I.tailMod i v.unpair.2
  | 6 => treeEntry I i v.unpair.2.unpair.1 (I.G.decodeHist v.unpair.2.unpair.2)
  | _ => 0

theorem typedName_ok (I : Instance) : NamesInstanceTyped (typedName I) I := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try intros) <;> simp only [typedName, Nat.unpair_pair, player_val, rat_enc,
      Game.decodeJoint_codeJoint, Game.decodeHist_codeHist]
  exact decode_encTree _

def clampCode (v : ℕ) : ℕ :=
  if v.unpair.1 % 2 = 1 then Nat.pair 0 0
  else if v.unpair.2 + 1 < v.unpair.1 / 2 then Nat.pair 2 0
  else v

def shrinkDiscount (v : ℕ) : ℕ :=
  Nat.pair (v.unpair.1 / 2) (v.unpair.2 - v.unpair.1 / 2)

def expandDiscount (v : ℕ) : ℕ :=
  Nat.pair (2 * v.unpair.1) (v.unpair.1 + v.unpair.2)

def discount (v : ℕ) : ℚ :=
  (v.unpair.1 : ℚ) / ((v.unpair.1 : ℚ) + (v.unpair.2 : ℚ) + 1)

theorem rat_even {v : ℕ} (h : v.unpair.1 % 2 = 0) :
    ratOfNat v = (↑(v.unpair.1 / 2) : ℚ) / ((v.unpair.2 : ℚ) + 1) := by
  simp [ratOfNat, h]

theorem rat_odd_neg {v : ℕ} (h : v.unpair.1 % 2 = 1) : ratOfNat v < 0 := by
  have hn : (v.unpair.1 + 1) / 2 > 0 := by omega
  rw [ratOfNat, ite_eq_right (by omega)]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hn)) (by positivity)

theorem clampCode_ok (v : ℕ) : ratOfNat (clampCode v) = clamp01 (ratOfNat v) := by
  by_cases h : v.unpair.1 % 2 = 1
  · have hn := rat_odd_neg h
    rw [clampCode, ite_eq_left h, clamp01, min_eq_right (by linarith : ratOfNat v ≤ 1),
      max_eq_left hn.le]
    norm_num [ratOfNat, Nat.unpair_pair]
  · have he : v.unpair.1 % 2 = 0 := by omega
    by_cases hv : v.unpair.2 + 1 < v.unpair.1 / 2
    · have hq : 1 ≤ ratOfNat v := by
        rw [rat_even he, le_div_iff₀ (by positivity), one_mul]
        exact_mod_cast hv.le
      rw [clampCode, ite_eq_right h, ite_eq_left hv, clamp01, min_eq_left hq, max_eq_right zero_le_one]
      norm_num [ratOfNat, Nat.unpair_pair]
    · have h₀ : 0 ≤ ratOfNat v := by rw [rat_even he]; positivity
      have h₁ : ratOfNat v ≤ 1 := by
        rw [rat_even he, div_le_iff₀ (by positivity), one_mul]
        exact_mod_cast (show v.unpair.1 / 2 ≤ v.unpair.2 + 1 by omega)
      simp [clampCode, h, hv, clamp_eq h₀ h₁]

theorem shrinkDiscount_ok (v : ℕ) (h₀ : 0 ≤ ratOfNat v) (h₁ : ratOfNat v < 1) :
    discount (shrinkDiscount v) = ratOfNat v := by
  have he : v.unpair.1 % 2 = 0 := by
    by_contra h
    exact (not_lt_of_ge h₀) (rat_odd_neg (by omega))
  rw [rat_even he] at h₁ ⊢
  have hn : v.unpair.1 / 2 ≤ v.unpair.2 := by
    rw [div_lt_one (by positivity)] at h₁
    have hc : v.unpair.1 / 2 < v.unpair.2 + 1 := by exact_mod_cast h₁
    omega
  have hh : v.unpair.1 / 2 + (v.unpair.2 - v.unpair.1 / 2) = v.unpair.2 := by omega
  simp only [discount, shrinkDiscount, Nat.unpair_pair, ← Nat.cast_add, hh]

theorem expandDiscount_ok (v : ℕ) : ratOfNat (expandDiscount v) = discount v := by
  simp [expandDiscount, discount, ratOfNat, Nat.unpair_pair,
    show (2 * v.unpair.1) % 2 = 0 by omega, show (2 * v.unpair.1) / 2 = v.unpair.1 by omega]

def toClamped (m v : ℕ) : ℕ :=
  if m.unpair.1 < 2 then v - 2 else if m.unpair.1 = 3 then shrinkDiscount v else v

def toTyped (m v : ℕ) : ℕ :=
  if m.unpair.1 < 2 then v + 2 else if m.unpair.1 = 2 then clampCode v
  else if m.unpair.1 = 3 then expandDiscount v else v

theorem primClampCode : Primrec clampCode := by
  let half := Primrec.nat_div.comp primLeft (Primrec.const 2)
  exact Primrec.ite (Primrec.eq.comp
    (Primrec.nat_mod.comp primLeft (Primrec.const 2)) (Primrec.const 1))
    (Primrec.const (Nat.pair 0 0))
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp primRight) half)
      (Primrec.const (Nat.pair 2 0)) Primrec.id)

theorem primShrinkDiscount : Primrec shrinkDiscount :=
  let half := Primrec.nat_div.comp primLeft (Primrec.const 2)
  Primrec₂.natPair.comp half (Primrec.nat_sub.comp primRight half)

theorem primExpandDiscount : Primrec expandDiscount :=
  Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) primLeft)
    (Primrec.nat_add.comp primLeft primRight)

theorem primToClamped : Primrec₂ toClamped := by
  apply Primrec₂.mk
  let tag := primLeft.comp (Primrec.fst (α := ℕ) (β := ℕ))
  exact Primrec.ite (Primrec.nat_lt.comp tag (Primrec.const 2))
    (Primrec.nat_sub.comp Primrec.snd (Primrec.const 2))
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 3))
      (primShrinkDiscount.comp Primrec.snd) Primrec.snd)

theorem primToTyped : Primrec₂ toTyped := by
  apply Primrec₂.mk
  let tag := primLeft.comp (Primrec.fst (α := ℕ) (β := ℕ))
  exact Primrec.ite (Primrec.nat_lt.comp tag (Primrec.const 2))
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 2))
      (primClampCode.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp tag (Primrec.const 3))
        (primExpandDiscount.comp Primrec.snd) Primrec.snd))

theorem decode_toClamped {p : ℕ → ℕ} {I : Instance} (hp : NamesInstanceTyped p I) :
    decodeInstance (fun m => toClamped m (p m)) = I := by
  let s := fun m => toClamped m (p m)
  obtain ⟨hk, ha, hu, hd, hw, hm, ht⟩ := hp
  have ek : (gameOf s).k = I.G.k := by
    change s (Nat.pair 0 0) + 2 = _
    have hb := I.G.two_le_k
    simp [s, toClamped, Nat.unpair_pair, hk]
    omega
  have ea (j : Fin I.G.k) : s (Nat.pair 1 j) + 2 = I.G.nA j := by
    have hb := I.G.two_le_nA j
    simp [s, toClamped, Nat.unpair_pair, ha]
    omega
  have eu (i : I.G.Player) (a : I.G.JointAction) :
      clamp01 (ratOfNat (s (Nat.pair 2 (Nat.pair i (codeJoint a))))) = I.G.u i a := by
    simp [s, toClamped, Nat.unpair_pair, hu, clamp_eq (I.G.u_nonneg i a) (I.G.u_le_one i a)]
  have ed : (gameOf s).δ = I.G.δ := by
    change discount (s (Nat.pair 3 0)) = _
    simpa [s, toClamped, Nat.unpair_pair, hd] using
      shrinkDiscount_ok (p (Nat.pair 3 0)) (hd.symm ▸ I.G.δ_nonneg) (hd.symm ▸ I.G.δ_lt_one)
  have eg : gameOf s = I.G := by
    generalize hI : I.G = G at ek ea eu ed ⊢
    obtain ⟨k, hk, acts, ha, u, hu₀, hu₁, δ, hδ₀, hδ₁⟩ := G
    change s (Nat.pair 0 0) + 2 = k at ek
    subst k
    have eActs : (fun j : Fin (s (Nat.pair 0 0) + 2) => s (Nat.pair 1 j) + 2) = acts :=
      funext ea
    subst acts
    have eU : (gameOf s).u = u := funext (fun i => funext (eu i))
    subst u
    change discount (s (Nat.pair 3 0)) = δ at ed
    subst δ
    rfl
  have ew (i : I.G.Player) (t : ℕ) : ratOfNat (s (Nat.pair 4 (Nat.pair i t))) = I.w i t := by
    simpa [s, toClamped, Nat.unpair_pair] using hw i t
  have em (i : I.G.Player) (n : ℕ) : s (Nat.pair 5 (Nat.pair i n)) = I.tailMod i n := by
    simpa [s, toClamped, Nat.unpair_pair] using hm i n
  have et (i : I.G.Player) (n : ℕ) (h : I.G.History) :
      I.G.decodeTree i (s (Nat.pair 6 (Nat.pair i (Nat.pair n (codeHist h))))) = I.tree i n h := by
    simpa [s, toClamped, Nat.unpair_pair] using ht i n h
  change decodeInstance s = I
  clear hk ha hu hd hw hm ht ek ea eu ed
  cases I with
  | mk G w tm tr =>
    change gameOf s = G at eg
    subst G
    have eW : (decodeInstance s).w = w := funext (fun i => funext (ew i))
    have eM : (decodeInstance s).tailMod = tm := funext (fun i => funext (em i))
    have eT : (decodeInstance s).tree = tr := funext (fun i => funext (fun n => funext (et i n)))
    subst w
    subst tm
    subst tr
    rfl

theorem toTyped_ok (p : ℕ → ℕ) : NamesInstanceTyped (fun m => toTyped m (p m)) (decodeInstance p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intros) <;>
    simp [toTyped, Nat.unpair_pair, decodeInstance, gameOf, clampCode_ok, expandDiscount_ok, discount]

theorem typedNames : TypedNamesStatement := by
  obtain ⟨H, hH⟩ := entryCode primToClamped Primrec.id
  obtain ⟨K, hK⟩ := entryCode primToTyped Primrec.id
  exact ⟨fun I => ⟨typedName I, typedName_ok I⟩, H, K,
    fun p I hp => ⟨_, hH p, decode_toClamped hp⟩, fun p => ⟨_, hK p, toTyped_ok p⟩⟩

@[simp] theorem binary_zero : BCircuit.decode 0 = BCircuit.leaf false := rfl

theorem binary_fuel (c : ℕ) : ∀ f, c ≤ f → BCircuit.decodeFuel f c = BCircuit.decode c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro f hf
    rcases c with _ | c
    · cases f <;> simp [BCircuit.decodeFuel]
    · cases f with
      | zero => omega
      | succ f =>
        have hlo := nth_div_lt (Nat.succ_pos c) 1
        have hhi := nth_div_lt (Nat.succ_pos c) 2
        unfold BCircuit.decode
        rw [BCircuit.decodeFuel.eq_2, BCircuit.decodeFuel.eq_2]
        rw [ih _ hlo _ (by omega), ih _ hhi _ (by omega),
          ih _ hlo _ (by omega), ih _ hhi _ (by omega)]

theorem binary_pos {c : ℕ} (hc : 0 < c) :
    BCircuit.decode c =
      if c % 3 = 0 then BCircuit.leaf (decide ((c / 3) % 2 = 1))
      else if c % 3 = 1 then
        BCircuit.coin (clamp01 (ratOfNat (nth (c / 3) 0))) (clamp01_mem _)
          (BCircuit.decode (nth (c / 3) 1)) (BCircuit.decode (nth (c / 3) 2))
      else BCircuit.sample (nth (c / 3) 0)
          (BCircuit.decode (nth (c / 3) 1)) (BCircuit.decode (nth (c / 3) 2)) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  have hlo := nth_div_lt (Nat.succ_pos f) 1
  have hhi := nth_div_lt (Nat.succ_pos f) 2
  conv_lhs => unfold BCircuit.decode
  rw [BCircuit.decodeFuel.eq_2]
  have e₁ := binary_fuel _ f (Nat.le_of_lt_succ hlo)
  have e₂ := binary_fuel _ f (Nat.le_of_lt_succ hhi)
  rw [e₁, e₂]

theorem binary_leaf (b : ℕ) : BCircuit.decode (3 * b) = BCircuit.leaf (decide (b % 2 = 1)) := by
  by_cases hb : b = 0
  · subst b
    rfl
  · rw [binary_pos (by omega)]
    simp [show 3 * b % 3 = 0 by omega, show 3 * b / 3 = b by omega]

theorem decode_branch_one (a b c : ℕ) :
    BCircuit.decode (branchCode 1 a b c) =
      .coin (clamp01 (ratOfNat a)) (clamp01_mem _) (BCircuit.decode b) (BCircuit.decode c) := by
  rw [binary_pos (by unfold branchCode; omega)]
  simp [branch_mod _ _ _ _ (by decide : 1 < 3), branch_div _ _ _ _ (by decide : 1 < 3)]

theorem decode_branch_two (a b c : ℕ) :
    BCircuit.decode (branchCode 2 a b c) =
      .sample a (BCircuit.decode b) (BCircuit.decode c) := by
  rw [binary_pos (by unfold branchCode; omega)]
  simp [branch_mod _ _ _ _ (by decide : 2 < 3), branch_div _ _ _ _ (by decide : 2 < 3)]

noncomputable def encNode : SNode → ℕ
  | .leaf b => if b then 3 else 0
  | .coin r _ lo hi => branchCode 1 (encRat r) lo hi
  | .sample m lo hi => branchCode 2 m lo hi

@[simp] theorem decode_encNode (nd : SNode) : SNode.decode (encNode nd) = nd := by
  cases nd with
  | leaf b => cases b <;> rfl
  | coin r hr lo hi =>
    simp [encNode, SNode.decode, branch_mod _ _ _ _ (by decide : 1 < 3),
      branch_div _ _ _ _ (by decide : 1 < 3), clamp_eq hr.1 hr.2]
  | sample m lo hi =>
    simp [encNode, SNode.decode, branch_mod _ _ _ _ (by decide : 2 < 3),
      branch_div _ _ _ _ (by decide : 2 < 3)]

theorem circuitSurj (C : List SNode) : ∃ c, SNode.decodeCircuit c = C := by
  refine ⟨listCode (C.map encNode), ?_⟩
  simp [SNode.decodeCircuit, List.map_map, Function.comp_def]

theorem acc_step (q : ℕ → ℝ) (ts : List BCircuit) (nd : SNode) :
    nd.accStep q (ts.map (BCircuit.acc q)) = (nd.toTree ts).acc q := by
  have hd (n : ℕ) :
      (ts.map (BCircuit.acc q)).getD n 0 = (ts.getD n (BCircuit.leaf false)).acc q :=
    List.getD_map ts (.leaf false) (BCircuit.acc q)
  cases nd <;> simp only [SNode.accStep, SNode.toTree, BCircuit.acc, hd]

theorem acc_fold (q : ℕ → ℝ) (C : List SNode) (ts : List BCircuit) :
    C.foldl (fun vs nd => vs ++ [nd.accStep q vs]) (ts.map (BCircuit.acc q)) =
      (C.foldl (fun ls nd => ls ++ [nd.toTree ls]) ts).map (BCircuit.acc q) := by
  induction C generalizing ts with
  | nil => rfl
  | cons nd C ih =>
    simp only [List.foldl_cons, acc_step]
    simpa only [List.map_append, List.map_cons, List.map_nil] using ih (ts ++ [nd.toTree ts])

theorem circuitAcc (C : List SNode) (q : ℕ → ℝ) :
    SNode.acc q C = (SNode.unfold C).acc q := by
  unfold SNode.acc SNode.unfold SNode.unfoldAll
  have hf := acc_fold q C []
  simp only [List.map_nil] at hf
  rw [hf]
  exact List.getLastD_map (f := BCircuit.acc q) (a := BCircuit.leaf false)

def nodeTreeCode (cs : List ℕ) (d : ℕ) : ℕ :=
  if d % 3 = 0 then 3 * ((d / 3) % 2)
  else branchCode (d % 3) (nth (d / 3) 0)
    (cs.getD (nth (d / 3) 1) 0) (cs.getD (nth (d / 3) 2) 0)

theorem primNodeTree : Primrec₂ nodeTreeCode := by
  apply Primrec₂.mk
  have htriple : Primrec (fun p : ℕ × ℕ × ℕ => triple p.1 p.2.1 p.2.2) := by
    unfold triple listCode
    exact Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))
  have hnth {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) (j : ℕ) :
      Primrec (fun x => nth (f x) j) :=
    (Primrec.list_getD 0).comp ((Primrec.ofNat (List ℕ)).comp hf) (Primrec.const j)
  have hdiv : Primrec (fun p : List ℕ × ℕ => p.2 / 3) :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 3)
  have ha := hnth hdiv 0
  have hb : Primrec (fun p : List ℕ × ℕ => p.1.getD (nth (p.2 / 3) 1) 0) :=
    (Primrec.list_getD 0).comp Primrec.fst (hnth hdiv 1)
  have hc : Primrec (fun p : List ℕ × ℕ => p.1.getD (nth (p.2 / 3) 2) 0) :=
    (Primrec.list_getD 0).comp Primrec.fst (hnth hdiv 2)
  have ht := htriple.comp (ha.pair (hb.pair hc))
  unfold nodeTreeCode branchCode
  apply Primrec.ite
  · exact Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 3)) (Primrec.const 0)
  · exact Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_mod.comp hdiv (Primrec.const 2))
  · exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) ht)
      (Primrec.nat_mod.comp Primrec.snd (Primrec.const 3))

theorem decode_nodeTree (cs : List ℕ) (d : ℕ) :
    BCircuit.decode (nodeTreeCode cs d) = (SNode.decode d).toTree (cs.map BCircuit.decode) := by
  have hd (n : ℕ) :
      (cs.map BCircuit.decode).getD n (BCircuit.leaf false) = BCircuit.decode (cs.getD n 0) :=
    List.getD_map cs 0 BCircuit.decode
  by_cases h₀ : d % 3 = 0
  · simp [nodeTreeCode, SNode.decode, h₀, binary_leaf, SNode.toTree]
  · by_cases h₁ : d % 3 = 1
    · simp only [nodeTreeCode, SNode.decode, h₁, Nat.one_ne_zero, ite_false, ite_true, decode_branch_one,
        SNode.toTree, hd]
    · have h₂ : d % 3 = 2 := by omega
      simp only [nodeTreeCode, SNode.decode, h₀, h₁, ite_false, SNode.toTree, hd]
      rw [h₂, decode_branch_two]

def treeCode (c : ℕ) : ℕ :=
  ((listOf c).foldl (fun cs nd => cs ++ [nodeTreeCode cs nd]) []).getLastD 0

theorem primTreeCode : Primrec treeCode := by
  have hfold : Primrec (fun c : ℕ => (listOf c).foldl
      (fun cs nd => cs ++ [nodeTreeCode cs nd]) []) :=
    Primrec.list_foldl (Primrec.ofNat (List ℕ)) (Primrec.const [])
      ((Primrec.list_concat.comp Primrec.fst (Primrec₂.uncurry.mpr primNodeTree)).comp₂
        (Primrec₂.right (α := ℕ)))
  apply (Primrec.list_getD 0).comp hfold
      (Primrec.pred.comp (Primrec.list_length.comp hfold)) |>.of_eq
  intro c
  unfold treeCode
  generalize (listOf c).foldl (fun cs nd => cs ++ [nodeTreeCode cs nd]) [] = cs
  cases cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a =>
    have hlen : (l ++ [a]).length.pred = l.length := by simp
    rw [hlen, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getLastD_concat]; rfl

theorem tree_fold (l cs : List ℕ) :
    (l.foldl (fun ls nd => ls ++ [nodeTreeCode ls nd]) cs).map BCircuit.decode =
      (l.map SNode.decode).foldl (fun ts nd => ts ++ [nd.toTree ts]) (cs.map BCircuit.decode) := by
  induction l generalizing cs with
  | nil => rfl
  | cons d l ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    simp [decode_nodeTree]

theorem treeCode_ok (c : ℕ) :
    BCircuit.decode (treeCode c) = SNode.unfold (SNode.decodeCircuit c) := by
  unfold treeCode SNode.unfold SNode.unfoldAll SNode.decodeCircuit
  have hf := tree_fold (listOf c) []
  simp only [List.map_nil] at hf
  rw [← hf]
  exact (List.getLastD_map (f := BCircuit.decode) (a := 0)).symm

theorem range_child (n d : ℕ) (h : d < n) :
    ((List.range n).map BCircuit.decode).getD d (.leaf false) = BCircuit.decode d := by
  rw [← binary_zero, List.getD_map]
  congr 1
  rw [List.getD_eq_getElem _ _ (by simpa)]
  simp

theorem unfold_range_step (n : ℕ) :
    (SNode.decode n).toTree ((List.range n).map BCircuit.decode) = BCircuit.decode n := by
  by_cases hn : n = 0
  · subst n
    rfl
  rw [binary_pos (Nat.pos_of_ne_zero hn)]
  have hlo := range_child n _ (nth_div_lt (Nat.pos_of_ne_zero hn) 1)
  have hhi := range_child n _ (nth_div_lt (Nat.pos_of_ne_zero hn) 2)
  unfold SNode.decode
  split_ifs <;> simp only [SNode.toTree, hlo, hhi]

theorem unfold_range (n : ℕ) :
    SNode.unfoldAll ((List.range n).map SNode.decode) = (List.range n).map BCircuit.decode := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have hs (C : List SNode) (nd : SNode) :
        SNode.unfoldAll (C ++ [nd]) = SNode.unfoldAll C ++ [nd.toTree (SNode.unfoldAll C)] := by
      simp [SNode.unfoldAll]
    rw [hs, ih, unfold_range_step]

-- Each code is its node index, so smaller child codes refer to earlier nodes.
def sharedCode (c : ℕ) : ℕ := listCode (List.range (c + 1))

theorem sharedCode_ok (c : ℕ) :
    SNode.unfold (SNode.decodeCircuit (sharedCode c)) = BCircuit.decode c := by
  simp only [sharedCode, SNode.decodeCircuit, list_decode, SNode.unfold, unfold_range]
  simp [List.range_succ]

def evenEntry (f : ℕ → ℕ) (m v : ℕ) : ℕ := if m % 2 = 0 then f v else v

theorem evenEntry_prim {f : ℕ → ℕ} (hf : Primrec f) : Primrec₂ (evenEntry f) := by
  apply Primrec₂.mk
  unfold evenEntry
  apply Primrec.ite
  · exact Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0)
  · exact hf.comp Primrec.snd
  · exact Primrec.snd

theorem circuitTranslate : CircuitTranslationStatement := by
  have hs : Primrec sharedCode := Primrec.encode.comp (Primrec.list_range.comp Primrec.succ)
  obtain ⟨H, hH⟩ := entryCode (evenEntry_prim primTreeCode) Primrec.id
  obtain ⟨K, hK⟩ := entryCode (evenEntry_prim hs) Primrec.id
  refine ⟨circuitSurj, circuitAcc, H, K, ?_, ?_⟩
  · intro s
    refine ⟨_, hH s, fun n => ⟨?_, ?_⟩⟩
    · simp [evenEntry]
    · simpa [roCircuit, evenEntry, show 2 * n % 2 = 0 by omega] using treeCode_ok (s (2 * n))
  · intro s
    refine ⟨_, hK s, fun n => ⟨?_, ?_⟩⟩
    · simp [evenEntry]
    · simpa [roCircuit, evenEntry, show 2 * n % 2 = 0 by omega] using sharedCode_ok (s (2 * n))

theorem representation : SRepresentationStatement := by
  refine ⟨?_, fun G => ⟨profileSurj G, profileUnique G⟩, tableUnique⟩
  intro I
  exact ⟨_, decode_toClamped (typedName_ok I)⟩

end Proof

theorem main_result : ReprStatement :=
  ⟨Proof.representation, ⟨D_zero_subset_D_one, Dδ_subset_MAIN 1 (1 / 2)⟩,
    Proof.strictPrecision, Proof.typedNames, Proof.circuitTranslate⟩

end P4.Representations
