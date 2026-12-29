import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value
import Library.P4.Model.OracleCodes
import Library.P4.Model.WeihrauchPreorder
import Library.P4.Reflective.ROTotalTotality
import Library.P4.Reflective.WKLLeROTotal
import Library.P4.Model.Representations
import Library.P4.Model.Bellman
import Library.P4.Upper.Existence


namespace P4.MainHardness

/-!
# MainHardness — WKL-hardness of MAIN, with one encoder for every tolerance

`CalibrationLeMainStatement` and `CalibrationLeMainUniformStatement` are the frozen targets of
`Library/P4/Targets.lean`, unchanged.  `NonlocalRelayStatement` is the sharper form that the proof
actually gives: one pair of oracle codes `(H, K)` reduces WKL to `Sol_ε` for **every** rational
`ε ∈ [0, 1/128]` at once, and the encoder only outputs instances of the slice `DNL 7` — valid
matching pennies with `δ = 1/2`, weights `(1/8, 1/8, 3/4)`, one tree type per player and at most
`7` policy samples per branch.  `DNL 8` is `D_1` with the LOCAL-1 clause deleted and nothing else
changed, so the statement isolates locality as the only hypothesis separating H.9 from H.1.
-/

open P4

/-- The slice `D_L` of `P4.Instance.InD` with the locality clause deleted and the sample cap made a
parameter: valid matching pennies with `δ = 1/2`, weights `(1/8, 1/8, 3/4, 0, 0, …)`, and at most
`c` policy samples on every branch of every type-0 tree. -/
structure InDNL (I : Instance) (c : ℕ) : Prop where
  valid : I.Valid
  mp : I.G.IsMatchingPennies (1 / 2)
  w0 : ∀ i, I.w i 0 = 1 / 8
  w1 : ∀ i, I.w i 1 = 1 / 8
  w2 : ∀ i, I.w i 2 = 3 / 4
  w_rest : ∀ i t, I.w i (t + 3) = 0
  cap : ∀ i h, (I.tree i 0 h).sampleDepth ≤ c

/-- The set of names of instances of the non-local slice with sample cap `c`. -/
def DNL (c : ℕ) : Set (ℕ → ℕ) := {p | InDNL (decodeInstance p) c}

/-- One encoder `H` and one decoder `K` reduce WKL to `Sol_ε` on `DNL 7` for every rational
tolerance `0 ≤ ε ≤ 1/128` simultaneously (ST.3). -/
def NonlocalRelayStatement : Prop :=
  ∃ H K : OCode, ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → ReducesVia H K WKL (SolProblem (DNL 7) ε)

/-- ST.3 ∧ H.9 (pointwise) ∧ H.9 (tolerance-uniform). -/
def HMainStatement : Prop :=
  NonlocalRelayStatement ∧ CalibrationLeMainStatement ∧ CalibrationLeMainUniformStatement

namespace Proof

open Encodable
open P4.Representations.Proof (branchCode encTree encOpp decode_encTree_fuel rat_even rat_odd_neg)

/-! ## Finite witnesses for extendibility -/

export P4.WKLLeROTotal.Proof (bit primBit allBelow allBelow_spec words mem_words primWords
  dead dead_spec tree extendible dead_mono root_extendible dead_children extendible_child
  dead_zero extendible_mem missesWitness eventCheck event event_spec event_excl roundBit
  roundBit_spec OnLists onListsAll onListsDead onListsChild onListsEventCheck onListsEvent
  decodedWord primDecodedWord primEven primRoundBit wordBound primWordBound encode_lt_wordBound
  dead_agree event_agree realizes_of_bound oddPart)

/-! ## Oracle computations on finite prefixes -/

namespace OnLists

export P4.WKLLeROTotal.Proof.OnLists (pure read comp map map₂ natRec choose)

end OnLists

open P4.OracleCodes (prefixOf)

/-! ## Encoded matching pennies and the relay histories -/

/-- Raw history coordinates for joint moves `(0,0)` and `(1,0)`. -/
def moveCode (b : Bool) : ℕ := encode [bit b, 0]

theorem moveCode_ne : moveCode false ≠ moveCode true := by decide

def run (k : ℕ) : List ℕ := List.replicate k (moveCode true) ++ [moveCode false]

def relayCode (k s : ℕ) : ℕ := encode (run k ++ run s)

def isOne (n : ℕ) : Bool := decide (n = moveCode true)

def rest (l : List ℕ) : List ℕ := l.dropWhile isOne |>.drop 1

def readRun (l : List ℕ) : ℕ := (l.takeWhile isOne).length

def readRelay (l : List ℕ) : ℕ × ℕ := (readRun l, readRun (rest l))

def isRelay (l : List ℕ) : Bool :=
  decide (l = run (readRelay l).1 ++ run (readRelay l).2)

@[simp] theorem readRun_append (k : ℕ) (l : List ℕ) : readRun (run k ++ l) = k := by
  induction k with
  | zero => simp [readRun, run, isOne, moveCode_ne]
  | succ k ih =>
    simpa [run, List.replicate_succ, readRun, List.takeWhile, isOne] using (congrArg Nat.succ ih)

@[simp] theorem rest_append (k : ℕ) (l : List ℕ) : rest (run k ++ l) = l := by
  induction k with
  | zero => simp [rest, run, isOne, moveCode_ne]
  | succ k ih => simpa [run, List.replicate_succ, rest, List.dropWhile, isOne] using ih

@[simp] theorem readRelay_run (k s : ℕ) : readRelay (run k ++ run s) = (k, s) := by
  change (readRun (run k ++ run s), readRun (rest (run k ++ run s))) = _
  rw [readRun_append, rest_append]
  congr 1
  simpa only [List.append_nil] using readRun_append s ([] : List ℕ)

@[simp] theorem isRelay_run (k s : ℕ) : isRelay (run k ++ run s) = true := by
  simp [isRelay]

theorem run_prefix {k j : ℕ} {l m : List ℕ} (h : run k ++ l <+: run j ++ m) :
    k = j ∧ l <+: m := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simpa [run] using h
    | succ j =>
      have hn := (List.cons_prefix_cons.mp (by simpa [run, List.replicate_succ] using h :
        moveCode false :: l <+: moveCode true :: (run j ++ m))).1
      exact (moveCode_ne hn).elim
  | succ k ih =>
    cases j with
    | zero =>
      have hn := (List.cons_prefix_cons.mp (by simpa [run, List.replicate_succ] using h :
        moveCode true :: (run k ++ l) <+: moveCode false :: m)).1
      exact (moveCode_ne hn.symm).elim
    | succ j =>
      have h' : run k ++ l <+: run j ++ m := by
        simpa [run, List.replicate_succ] using h
      obtain ⟨rfl, hp⟩ := ih h'
      exact ⟨rfl, hp⟩

theorem relay_not_prefix {l : List ℕ} {k s : ℕ} (hp : l <+: run k ++ run s)
    (hl : l.length < (run k ++ run s).length) : isRelay l = false := by
  apply Bool.eq_false_iff.mpr
  intro hr
  have he := of_decide_eq_true hr
  change l = run (readRelay l).1 ++ run (readRelay l).2 at he
  obtain ⟨hk, hs⟩ := run_prefix (he ▸ hp)
  have ht := (run_prefix (l := []) (m := []) (by simpa using hs)).1
  rw [he, hk, ht] at hl
  exact (lt_irrefl _ hl)

/-- A finite seven-sample tree, built by retaining the number of ones seen so far. -/
def leafCode (b : Bool) : ℕ := 3 * encode [0, bit b]

def majorityCode (g : ℕ) : ℕ → ℕ → ℕ
  | 0, count => leafCode (decide (4 ≤ count))
  | n + 1, count => branchCode 2 0 g (encode [majorityCode g n count, majorityCode g n (count + 1)])

def relayArgs (l : List ℕ) : List Bool × ℕ :=
  (decodedWord (readRelay l).1, (readRelay l).2)

def relayEvent (b : Bool) (p : ℕ → ℕ) (l : List ℕ) : Bool :=
  event p (relayArgs l).1 b (relayArgs l).2

def relayNextArgs (l : List ℕ) : ℕ × ℕ :=
  (relayCode (readRelay l).1 ((readRelay l).2 + 1), 0)

def relayNext (l : List ℕ) : ℕ :=
  majorityCode (relayNextArgs l).1 7 (relayNextArgs l).2

def relayEntry (p : ℕ → ℕ) (l : List ℕ) : ℕ :=
  if isRelay l then
    if relayEvent true p l then leafCode true
    else if relayEvent false p l then 0
    else relayNext l
  else 0

def payoffCode (i a : ℕ) : ℕ :=
  if decide (nth a 0 = nth a 1) = decide (i = 0) then Nat.pair 2 0 else 0

def weightCode : ℕ → ℕ
  | 0 | 1 => Nat.pair 2 7
  | 2 => Nat.pair 6 3
  | _ => 0

def encoder (p : ℕ → ℕ) (n : ℕ) : ℕ :=
  let (field, arg) := n.unpair
  match field with
  | 2 => payoffCode arg.unpair.1 arg.unpair.2
  | 3 => Nat.pair 1 0
  | 4 => weightCode arg.unpair.2
  | 5 => 3
  | 6 =>
    if arg.unpair.1 = 0 ∧ arg.unpair.2.unpair.1 = 0 then
      relayEntry p (listOf arg.unpair.2.unpair.2)
    else 0
  | _ => 0

abbrev buildGame (q : ℕ → ℕ) (k : ℕ) (nA : Fin (k + 2) → ℕ) : Game where
  k := k + 2
  two_le_k := by omega
  nA := fun j => nA j + 2
  two_le_nA := fun _ => by omega
  u := fun i a => clamp01 (ratOfNat (q (Nat.pair 2 (Nat.pair i (codeJoint a)))))
  u_nonneg := fun _ _ => (clamp01_mem _).1
  u_le_one := fun _ _ => (clamp01_mem _).2
  δ := (gameOf q).δ
  δ_nonneg := (gameOf q).δ_nonneg
  δ_lt_one := (gameOf q).δ_lt_one

theorem gameOf_encoder (p : ℕ → ℕ) :
    gameOf (encoder p) = buildGame (encoder p) 0 (fun _ => 0) := by
  change buildGame (encoder p) 0 (fun j => encoder p (Nat.pair 1 j)) = _
  congr 1
  funext j
  simp [encoder]

abbrev buildInstance (q : ℕ → ℕ) (G : Game) : Instance where
  G := G
  w := fun i t => ratOfNat (q (Nat.pair 4 (Nat.pair i t)))
  tailMod := fun i n => q (Nat.pair 5 (Nat.pair i n))
  tree := fun i n h => G.decodeTree i (q (Nat.pair 6 (Nat.pair i (Nat.pair n (codeHist h)))))

abbrev encoded (p : ℕ → ℕ) := buildInstance (encoder p) (buildGame (encoder p) 0 (fun _ => 0))

theorem decode_encoder (p : ℕ → ℕ) : decodeInstance (encoder p) = encoded p :=
  congrArg (buildInstance (encoder p)) (gameOf_encoder p)

/-- The type of actions in the encoded game is independent of the oracle. -/
def move (b : Bool) : (j : Fin 2) → Fin 2 :=
  fun j => if j = 0 then ⟨bit b, by cases b <;> decide⟩ else 0

theorem codeJoint_move (b : Bool) : codeJoint (move b) = moveCode b := by
  cases b <;> decide

def relay (k s : ℕ) : List ((j : Fin 2) → Fin 2) :=
  (List.replicate k (move true) ++ [move false]) ++
    (List.replicate s (move true) ++ [move false])

theorem relay_moves (k s : ℕ) : (relay k s).map codeJoint = run k ++ run s := by
  simp [relay, run, codeJoint_move]

@[simp] theorem codeHist_relay (k s : ℕ) : codeHist (relay k s) = relayCode k s :=
  congrArg encode (relay_moves k s)

def action (b : Bool) : Fin 2 := ⟨bit b, by cases b <;> decide⟩

def opponent (b : Bool) : ({j : Fin 2 // j ≠ 0} → Fin 2) := fun _ => action b

def majority (p : ℕ → ℕ) (g : (encoded p).G.History) :
    ℕ → ℕ → DTree (encoded p).G (0 : Fin 2)
  | 0, count => .leaf (opponent (decide (4 ≤ count)))
  | n + 1, count => .sample (0 : Fin 2) g fun a => majority p g n (count + a.val)

theorem encOpp_opponent (p : ℕ → ℕ) (b : Bool) :
    encOpp (G := (encoded p).G) (i := (0 : Fin 2)) (opponent b) = encode [0, bit b] := by
  cases b <;> rfl


theorem encTree_majority (p : ℕ → ℕ) (g : (encoded p).G.History) (n count : ℕ) :
    encTree (majority p g n count) = majorityCode (codeHist g) n count := by
  induction n generalizing count with
  | zero => simp [majority, majorityCode, encTree, encOpp_opponent, leafCode]
  | succ n ih =>
    simp [majority, majorityCode, encTree, ih, List.ofFn_succ]

theorem decode_majority (p : ℕ → ℕ) (k s n count : ℕ) :
    (encoded p).G.decodeTree (0 : Fin 2) (majorityCode (relayCode k s) n count) =
      majority p (relay k s) n count := by
  rw [← codeHist_relay, ← encTree_majority p]
  exact decode_encTree_fuel _ _ le_rfl

theorem decode_leaf (p : ℕ → ℕ) (b : Bool) :
    (encoded p).G.decodeTree (0 : Fin 2) (leafCode b) = .leaf (opponent b) := by
  have he : encTree (DTree.leaf (G := (encoded p).G) (i := (0 : Fin 2)) (opponent b)) = leafCode b := by
    simp [encTree, encOpp_opponent, leafCode]
  rw [← he]
  exact decode_encTree_fuel _ _ le_rfl

theorem decode_leaf_zero (p : ℕ → ℕ) :
    (encoded p).G.decodeTree (0 : Fin 2) 0 = .leaf (opponent false) := by
  apply congrArg DTree.leaf
  funext j
  apply Fin.ext
  simp [Game.decodeOpp, Game.decodeAct, nth, listOf, opponent, action, bit]

theorem tree_row (p : ℕ → ℕ) (h : (encoded p).G.History) :
    (encoded p).tree (0 : Fin 2) 0 h =
      (encoded p).G.decodeTree (0 : Fin 2) (relayEntry p (h.map codeJoint)) := by
  change (encoded p).G.decodeTree (0 : Fin 2)
    (encoder p (Nat.pair 6 (Nat.pair 0 (Nat.pair 0 (codeHist h))))) = _
  simp [encoder, codeHist]

theorem decodedWord_encode (s : List Bool) : decodedWord (encode s) = s := by
  simp [decodedWord]

theorem tree_relay (p : ℕ → ℕ) (w : List Bool) (s : ℕ) :
    (encoded p).tree (0 : Fin 2) 0 (relay (encode w) s) =
      if event p w true s then .leaf (opponent true)
      else if event p w false s then .leaf (opponent false)
      else majority p (relay (encode w) (s + 1)) 7 0 := by
  rw [tree_row, relay_moves]
  simp only [relayEntry, relayEvent, relayArgs, relayNext, relayNextArgs, isRelay_run, ite_true,
    readRelay_run, decodedWord_encode]
  split <;> try split
  · exact decode_leaf p true
  · exact decode_leaf_zero p
  · exact decode_majority p _ _ _ _

theorem majority_depth (p : ℕ → ℕ) (g : (encoded p).G.History) (n count : ℕ) :
    (majority p g n count).sampleDepth = n := by
  induction n generalizing count with
  | zero => rfl
  | succ n ih =>
    simp only [majority, DTree.sampleDepth, ih]
    rw [Finset.sup_const Finset.univ_nonempty, Nat.add_comm]

theorem instance_cap (p : ℕ → ℕ) (i : (encoded p).G.Player) (h : (encoded p).G.History) :
    ((encoded p).tree i 0 h).sampleDepth ≤ 7 := by
  by_cases hi : i = (0 : Fin 2)
  · subst i
    rw [tree_row]
    unfold relayEntry
    split
    · split
      · rw [decode_leaf]
        exact Nat.zero_le _
      · split
        · rw [decode_leaf_zero]
          exact Nat.zero_le _
        · unfold relayNext relayNextArgs
          rw [decode_majority, majority_depth]
    · rw [decode_leaf_zero]
      exact Nat.zero_le _
  · have hin : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    change ((encoded p).G.decodeTree i
      (encoder p (Nat.pair 6 (Nat.pair i (Nat.pair 0 (codeHist h)))))).sampleDepth ≤ 7
    simp [encoder, hin, Game.decodeTree, Game.decodeTreeFuel, DTree.sampleDepth]

theorem weight (p : ℕ → ℕ) (i : (encoded p).G.Player) (t : ℕ) :
    (encoded p).w i t = ratOfNat (weightCode t) := by
  change ratOfNat (encoder p (Nat.pair 4 (Nat.pair i t))) = _
  simp [encoder]

theorem weight_zero (p : ℕ → ℕ) (i : (encoded p).G.Player) :
    (encoded p).w i 0 = 1 / 8 := by rw [weight]; norm_num [weightCode, ratOfNat]

theorem weight_one (p : ℕ → ℕ) (i : (encoded p).G.Player) :
    (encoded p).w i 1 = 1 / 8 := by rw [weight]; norm_num [weightCode, ratOfNat]

theorem weight_two (p : ℕ → ℕ) (i : (encoded p).G.Player) :
    (encoded p).w i 2 = 3 / 4 := by rw [weight]; norm_num [weightCode, ratOfNat]

theorem weight_rest (p : ℕ → ℕ) (i : (encoded p).G.Player) (t : ℕ) :
    (encoded p).w i (t + 3) = 0 := by rw [weight]; norm_num [weightCode, ratOfNat, Nat.unpair_zero]

theorem instance_valid (p : ℕ → ℕ) : (encoded p).Valid := by
  constructor
  · intro i t
    rcases t with _ | _ | _ | t
    · rw [weight_zero]; norm_num
    · rw [weight_one]; norm_num
    · rw [weight_two]; norm_num
    · change 0 ≤ (encoded p).w i (t + 3)
      rw [weight_rest]
  · intro i
    have hs : HasSum (fun t => ((encoded p).w i t : ℝ))
        (∑ t ∈ Finset.range 3, ((encoded p).w i t : ℝ)) :=
      hasSum_sum_of_ne_finset_zero (by
        intro t ht
        have h : 3 ≤ t := by simpa using ht
        obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_comm, weight_rest]
        norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
    change HasSum (fun t => ((encoded p).w i t : ℝ))
      (((encoded p).w i 0 : ℝ) + ((encoded p).w i 1 : ℝ) + ((encoded p).w i 2 : ℝ)) at hs
    rw [weight_zero p i, weight_one p i, weight_two p i] at hs
    convert hs using 1
    norm_num
  · intro i
    rw [weight_zero]
    norm_num
  · intro i
    rw [weight_one]
    norm_num
  · intro i
    have hs : HasSum (fun t => ((encoded p).w i (t + 2) : ℝ))
        (∑ t ∈ ({0} : Finset ℕ), ((encoded p).w i (t + 2) : ℝ)) :=
      hasSum_sum_of_ne_finset_zero (by
        intro t ht
        cases t with
        | zero => simp at ht
        | succ t =>
          change ((encoded p).w i (t + 3) : ℝ) = 0
          rw [weight_rest]
          norm_num)
    rw [hs.tsum_eq]
    simp only [Finset.sum_singleton, zero_add]
    change (1 / 16 : ℝ) ≤ ((encoded p).w i 2 : ℝ)
    rw [weight_two p i]
    norm_num
  · intro i n
    have ht : (encoded p).tailMod i n = 3 := by
      change encoder p (Nat.pair 5 (Nat.pair i n)) = _
      simp [encoder]
    rw [ht]
    have hz : (fun t => ((encoded p).w i (t + 3) : ℝ)) = fun _ => 0 := by
      funext t
      rw [weight_rest p i t]
      norm_num
    rw [hz, tsum_zero]
    positivity

theorem payoff (p : ℕ → ℕ) (i : (encoded p).G.Player) (a : (encoded p).G.JointAction) :
    (encoded p).G.u i a =
      if decide ((a (0 : Fin 2) : ℕ) = (a (1 : Fin 2) : ℕ)) = decide (i = (0 : Fin 2)) then 1 else 0 := by
  have h0 : nth (codeJoint a) 0 = (a (0 : Fin 2) : ℕ) := by
    rw [codeJoint, P4.Representations.Proof.nth_encode]
    simp [List.getD, List.ofFn_succ]
  have h1 : nth (codeJoint a) 1 = (a (1 : Fin 2) : ℕ) := by
    rw [codeJoint, P4.Representations.Proof.nth_encode]
    simp [List.getD, List.ofFn_succ]
  change clamp01 (ratOfNat (encoder p (Nat.pair 2 (Nat.pair i (codeJoint a))))) = _
  simp only [encoder, Nat.unpair_pair, payoffCode, h0, h1, Fin.val_eq_zero_iff]
  split <;> norm_num [ratOfNat, Nat.unpair_zero, clamp01]

theorem instance_mp (p : ℕ → ℕ) : (encoded p).G.IsMatchingPennies (1 / 2) := by
  refine ⟨rfl, fun _ => rfl, ?_, fun a => ?_⟩
  · change (gameOf (encoder p)).δ = _
    simp [gameOf, encoder]
    norm_num
  · change (encoded p).G.u (0 : Fin 2) a = _ ∧ (encoded p).G.u (1 : Fin 2) a = _
    rw [payoff, payoff]
    by_cases h : (a (0 : Fin 2) : ℕ) = (a (1 : Fin 2) : ℕ) <;> simp [h]

theorem encoder_dom (p : ℕ → ℕ) : encoder p ∈ DNL 7 := by
  change InDNL (decodeInstance (encoder p)) 7
  rw [decode_encoder]
  exact ⟨instance_valid p, instance_mp p, weight_zero p, weight_one p, weight_two p,
    weight_rest p, instance_cap p⟩

theorem subset_main (c : ℕ) : DNL c ⊆ MAIN := fun _ h => h.valid

/-! ## Majority amplification and backward propagation -/

theorem prob_complement {p : ℕ → ℕ} (x : Profile (encoded p).G) (g : (encoded p).G.History) :
    (x (0 : Fin 2)).prob g (0 : Fin 2) + (x (0 : Fin 2)).prob g (1 : Fin 2) = 1 := by
  have hs : ∑ a : Fin 2, (x (0 : Fin 2)).prob g a = 1 := (x (0 : Fin 2)).sum_one g
  simpa only [Fin.sum_univ_two] using hs

theorem opponent_eq (b c : Bool) : opponent b = opponent c ↔ b = c := by
  constructor
  · intro h
    have e := congrFun h ⟨1, by decide⟩
    cases b <;> cases c <;> simp_all [opponent, action, bit]
  · rintro rfl
    rfl

theorem leaf_eval (p : ℕ → ℕ) (x : Profile (encoded p).G) (b c : Bool) :
    (DTree.leaf (G := (encoded p).G) (i := (0 : Fin 2)) (opponent c)).eval x (opponent b) =
      if b = c then 1 else 0 := by
  classical
  rw [DTree.eval]
  by_cases h : b = c
  · rw [ite_eq_left ((opponent_eq b c).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun e => h ((opponent_eq b c).mp e)), ite_eq_right h]

def majorityMass (b : Bool) (r : ℝ) : ℕ → ℕ → ℝ
  | 0, count => if b = decide (4 ≤ count) then 1 else 0
  | n + 1, count => (1 - r) * majorityMass b r n count + r * majorityMass b r n (count + 1)

theorem majority_eval (p : ℕ → ℕ) (x : Profile (encoded p).G)
    (g : (encoded p).G.History) (b : Bool) (n count : ℕ) :
    (majority p g n count).eval x (opponent b) =
      majorityMass b ((x (0 : Fin 2)).prob g (1 : Fin 2)) n count := by
  induction n generalizing count with
  | zero => exact leaf_eval p x b _
  | succ n ih =>
    have h : (x (0 : Fin 2)).prob g (0 : Fin 2) = 1 - (x (0 : Fin 2)).prob g (1 : Fin 2) := by
      linarith [prob_complement x g]
    change (∑ a : Fin 2, (x (0 : Fin 2)).prob g a *
      (majority p g n (count + a.val)).eval x (opponent b)) = _
    rw [Fin.sum_univ_two]
    simp [majorityMass, ih, h]

def failure (u : ℝ) : ℝ :=
  35 * u ^ 4 * (1 - u)^3 + 21 * u^5 * (1 - u)^2 + 7 * u^6 * (1 - u) + u^7

theorem majorityMass_true (r : ℝ) : majorityMass true r 7 0 = 1 - failure (1 - r) := by
  norm_num [majorityMass, failure]; ring

theorem majorityMass_false (r : ℝ) : majorityMass false r 7 0 = 1 - failure r := by
  norm_num [majorityMass, failure]; ring

theorem majority_bound (u : ℝ) (hu : 0 ≤ u) (h : u ≤ 1 / 10) :
    (1505 : ℝ) / 1536 ≤ 1 - failure u := by
  have hv : 0 ≤ 1 - u := by linarith
  have hw : 1 - u ≤ 1 := by linarith
  have h4 : u ^ 4 * (1 - u)^3 ≤ (1 / 10 : ℝ)^4 * 1^3 := by gcongr
  have h5 : u ^ 5 * (1 - u)^2 ≤ (1 / 10 : ℝ)^5 * 1^2 := by gcongr
  have h6 : u ^ 6 * (1 - u) ≤ (1 / 10 : ℝ)^6 * 1 := by gcongr
  have h7 : u ^ 7 ≤ (1 / 10 : ℝ)^7 := by gcongr
  norm_num at h4 h5 h6 h7
  unfold failure
  linarith

theorem majority_high (p : ℕ → ℕ) (x : Profile (encoded p).G)
    (g : (encoded p).G.History) (b : Bool)
    (h : (x (0 : Fin 2)).prob g (action (!b)) ≤ 1 / 10) :
    (1505 : ℝ) / 1536 ≤ (majority p g 7 0).eval x (opponent b) := by
  rw [majority_eval]
  cases b with
  | false =>
    rw [majorityMass_false]
    exact majority_bound _ ((x (0 : Fin 2)).nonneg g (1 : Fin 2)) h
  | true =>
    rw [majorityMass_true]
    have hc := prob_complement x g
    have h' : (x (0 : Fin 2)).prob g (0 : Fin 2) ≤ 1 / 10 := h
    have hn := (x (0 : Fin 2)).nonneg g (0 : Fin 2)
    exact majority_bound _ (by linarith) (by linarith)

theorem relay_length (k s : ℕ) : 2 ≤ (relay k s).length := by
  simp [relay]
  omega

theorem relay_lik (p : ℕ → ℕ) (x : Profile (encoded p).G) (k s : ℕ) :
    (encoded p).lik x (0 : Fin 2) 2 (relay k s) = 1 := by
  classical
  unfold Instance.lik
  apply Finset.prod_eq_one
  intro t _
  have hp : isRelay (((relay k s).take t.val).map codeJoint) = false := by
    apply relay_not_prefix (k := k) (s := s)
    · rw [List.map_take, relay_moves]
      exact List.take_prefix _ _
    · rw [List.length_map, List.length_take, ← relay_moves, List.length_map]
      exact (min_le_left _ _).trans_lt t.isLt
  have ht : (encoded p).tree (0 : Fin 2) 0 ((relay k s).take t.val) =
      .leaf (opponent false) := by
    rw [tree_row]
    simpa only [relayEntry, hp, Bool.false_eq_true, ite_false] using decode_leaf_zero p
  have hm : (relay k s).get t = move false ∨ (relay k s).get t = move true := by
    have hh := List.get_mem (relay k s) t
    simp [relay] at hh
    aesop
  have ho : (encoded p).G.opp (0 : Fin 2) ((relay k s).get t) = opponent false := by
    obtain h | h := hm <;> rw [h] <;> funext j <;> simp [Game.opp, move, opponent, action, bit, j.2]
  change ((encoded p).tree (0 : Fin 2) 0 ((relay k s).take t.val)).eval x _ = 1
  rw [ht, ho, leaf_eval]
  simp

theorem wins (p : ℕ → ℕ) (b : Bool) :
    (encoded p).G.u (0 : Fin 2) ((encoded p).G.join (0 : Fin 2) (action b) (opponent b)) = 1 := by
  rw [payoff]
  simp [Game.join, opponent]

theorem force {p : ℕ → ℕ} (closed : ∀ s t : List Bool, s <+: t → t ∈ tree p → s ∈ tree p)
    {ε : ℚ} (hε : 0 ≤ ε) (he : ε ≤ eTol)
    {x : Profile (encoded p).G} (hx : x ∈ (encoded p).Sol ε)
    {w : List Bool} {b : Bool} {m : ℕ} (hm : event p w b m = true) :
    ∀ s ≤ m, (x (0 : Fin 2)).prob (relay (encode w) s) (action (!b)) ≤ 1 / 10 := by
  have oneStep (s : ℕ)
      (next : event p w b s ≠ true →
        (x (0 : Fin 2)).prob (relay (encode w) (s + 1)) (action (!b)) ≤ 1 / 10) :
      (x (0 : Fin 2)).prob (relay (encode w) s) (action (!b)) ≤ 1 / 10 := by
    apply P4.Bellman.main_result.2.2.2.2.2.2 (encoded p)
      (instance_valid p) (instance_mp p) (weight_zero p) (weight_one p) (weight_two p)
      (weight_rest p) ε hε he x hx (0 : Fin 2) (relay (encode w) s) (opponent b) (action b)
      (relay_length _ _) (relay_lik p x _ _) ?_ (wins p b) (action (!b))
    · have hft : action false ≠ action true := by decide
      cases b
      · exact hft.symm
      · exact hft
    · have hother : event p w (!b) s = false :=
        Bool.eq_false_iff.mpr (event_excl closed hm)
      change (1505 : ℝ) / 1536 ≤ ((encoded p).tree (0 : Fin 2) 0 (relay (encode w) s)).eval x _
      rw [tree_relay]
      by_cases hs : event p w b s = true
      · cases b <;> simp_all only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ite_false, ite_true, leaf_eval] <;> norm_num
      · have hh := majority_high p x (relay (encode w) (s + 1)) b (next hs)
        cases b with
        | false =>
          have ho : event p w true s = false := hother
          simpa only [ho, Bool.false_eq_true, ite_false, hs] using hh
        | true =>
          have ho : event p w false s = false := hother
          simpa only [ho, Bool.false_eq_true, ite_false, hs] using hh
  intro s hs
  exact Nat.decreasingInduction (motive := fun s _ =>
    (x (0 : Fin 2)).prob (relay (encode w) s) (action (!b)) ≤ 1 / 10)
    (fun s _ ih => oneStep s (fun _ => ih)) (oneStep m (fun h => (h hm).elim)) hs

/-! ## The encoder is realized by one oracle code -/

theorem primRun : Primrec run := by
  have hr : Primrec (fun k => List.replicate k (moveCode true)) := by
    exact (Primrec.nat_rec₁ ([] : List ℕ)
      (Primrec.list_cons.comp₂ (Primrec₂.const (moveCode true)) Primrec₂.right)).of_eq
      (fun k => by induction k <;> simp_all [List.replicate_succ])
  exact Primrec.list_concat.comp hr (Primrec.const (moveCode false))

theorem primRelayCode : Primrec₂ relayCode :=
  (Primrec.encode.comp
    (Primrec.list_append.comp (primRun.comp Primrec.fst) (primRun.comp Primrec.snd))).to₂

theorem primIsOne : Primrec isOne :=
  (Primrec.eq.comp Primrec.id (Primrec.const (moveCode true))).decide

theorem primRest : Primrec rest :=
  Primrec.list_drop.comp (Primrec.const 1) (Primrec.list_dropWhile primIsOne)

theorem primReadRun : Primrec readRun :=
  Primrec.list_length.comp (Primrec.list_takeWhile primIsOne)

theorem primReadRelay : Primrec readRelay :=
  primReadRun.pair (primReadRun.comp primRest)

theorem primIsRelay : Primrec isRelay :=
  (Primrec.eq.comp Primrec.id (Primrec.list_append.comp
    (primRun.comp (Primrec.fst.comp primReadRelay))
    (primRun.comp (Primrec.snd.comp primReadRelay)))).decide

theorem primMajority (n : ℕ) : Primrec (fun a : ℕ × ℕ => majorityCode a.1 n a.2) := by
  induction n with
  | zero =>
    have hb : Primrec (fun a : ℕ × ℕ => decide (4 ≤ a.2)) :=
      Primrec.nat_le.decide.comp (Primrec.const 4) Primrec.snd
    exact (Primrec.cond hb (Primrec.const (leafCode true)) (Primrec.const (leafCode false))).of_eq
      (fun a => by by_cases h : 4 ≤ a.2 <;> simp [majorityCode, h])
  | succ n ih =>
    have kids : Primrec (fun a : ℕ × ℕ =>
        [majorityCode a.1 n a.2, majorityCode a.1 n (a.2 + 1)]) :=
      Primrec.list_cons.comp ih (Primrec.list_cons.comp
        (ih.comp (Primrec.fst.pair (Primrec.succ.comp Primrec.snd))) (Primrec.const []))
    have args : Primrec (fun a : ℕ × ℕ =>
        [0, a.1, encode [majorityCode a.1 n a.2, majorityCode a.1 n (a.2 + 1)]]) :=
      Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_cons.comp Primrec.fst
        (Primrec.list_cons.comp (Primrec.encode.comp kids) (Primrec.const [])))
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3)
      (Primrec.encode.comp args)) (Primrec.const 2)

theorem onListsRelayEvent (b : Bool) : OnLists (relayEvent b) := by
  have ha : Primrec relayArgs :=
    (primDecodedWord.comp (Primrec.fst.comp primReadRelay)).pair (Primrec.snd.comp primReadRelay)
  exact OnLists.comp (h := fun _ => relayArgs) (onListsEvent b) (OnLists.pure ha)

theorem primRelayNext : Primrec relayNext := by
  have ha : Primrec relayNextArgs :=
    (primRelayCode.comp (Primrec.fst.comp primReadRelay)
      (Primrec.succ.comp (Primrec.snd.comp primReadRelay))).pair (Primrec.const 0)
  have hh := (primMajority 7).comp ha
  exact hh

theorem onListsRelay : OnLists relayEntry := by
  have hzero : OnLists (fun _ (_ : List ℕ) => (0 : ℕ)) := OnLists.pure (Primrec.const 0)
  have hlo : OnLists (fun p l => if relayEvent false p l then 0 else relayNext l) :=
    OnLists.choose (onListsRelayEvent false) hzero (OnLists.pure primRelayNext)
  have hhi : OnLists (fun p l =>
      if relayEvent true p l then leafCode true else if relayEvent false p l then 0 else relayNext l) :=
    OnLists.choose (onListsRelayEvent true) (OnLists.pure (Primrec.const (leafCode true))) hlo
  exact OnLists.choose (OnLists.pure primIsRelay) hhi hzero

theorem primNth (i : ℕ) : Primrec (fun n => nth n i) :=
  (Primrec.list_getD 0).comp (Primrec.ofNat (List ℕ)) (Primrec.const i)

theorem primPayoff : Primrec₂ payoffCode := by
  have h := (Primrec.eq.comp (primNth 0) (primNth 1)).decide
  exact (Primrec.ite (Primrec.eq.comp (h.comp Primrec.snd)
    (Primrec.eq.comp Primrec.fst (Primrec.const 0)).decide)
    (Primrec.const (Nat.pair 2 0)) (Primrec.const 0)).to₂

theorem primWeight : Primrec weightCode := by
  exact (Primrec.nat_casesOn₁ (Nat.pair 2 7)
    (Primrec.nat_casesOn₁ (Nat.pair 2 7)
      (Primrec.nat_casesOn₁ (Nat.pair 6 3) (Primrec.const 0)))).of_eq
    (fun n => by rcases n with _ | _ | _ | n <;> rfl)

def entryHist (n : ℕ) : List ℕ := listOf n.unpair.2.unpair.2.unpair.2

theorem primEntryHist : Primrec entryHist :=
  (Primrec.ofNat (List ℕ)).comp
    ((Primrec.snd.comp Primrec.unpair).comp
      ((Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)))

theorem onListsEncoder : OnLists encoder := by
  let field := Primrec.fst.comp Primrec.unpair
  let second := Primrec.snd.comp Primrec.unpair
  have test (f : ℕ) : OnLists (fun _ (n : ℕ) => decide (n.unpair.1 = f)) :=
    OnLists.pure (Primrec.eq.comp field (Primrec.const f)).decide
  have relayTest : OnLists (fun _ (n : ℕ) =>
      decide (n.unpair.2.unpair.1 = 0 ∧ n.unpair.2.unpair.2.unpair.1 = 0)) :=
    OnLists.pure ((Primrec.eq.comp (field.comp second) (Primrec.const 0)).and
      (Primrec.eq.comp (field.comp (second.comp second)) (Primrec.const 0))).decide
  have hzero : OnLists (fun _ (_ : ℕ) => (0 : ℕ)) := OnLists.pure (Primrec.const 0)
  have pay : OnLists (fun _ (n : ℕ) => payoffCode n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
    OnLists.pure (primPayoff.comp (field.comp second) (second.comp second))
  have w : OnLists (fun _ (n : ℕ) => weightCode n.unpair.2.unpair.2) :=
    OnLists.pure (primWeight.comp (second.comp second))
  have r := OnLists.choose relayTest (onListsRelay.comp (OnLists.pure primEntryHist)) hzero
  have out := OnLists.choose (test 2) pay
    (OnLists.choose (test 3) (OnLists.pure (Primrec.const (Nat.pair 1 0)))
      (OnLists.choose (test 4) w (OnLists.choose (test 5) (OnLists.pure (Primrec.const 3))
        (OnLists.choose (test 6) r hzero))))
  unfold OnLists at out ⊢
  refine out.of_eq ?_
  rintro ⟨l, n⟩
  generalize he : n.unpair = a
  obtain ⟨f, v⟩ := a
  rcases f with _ | _ | _ | _ | _ | _ | _ | f <;> simp [encoder, he, entryHist]

def encodeBound (n : ℕ) : ℕ :=
  let (k, s) := readRelay (entryHist n)
  wordBound ((decodedWord k).length + 1 + s)

theorem primEncodeBound : Primrec encodeBound :=
  primWordBound.comp (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.list_length.comp
      (primDecodedWord.comp (Primrec.fst.comp (primReadRelay.comp primEntryHist)))))
    (Primrec.snd.comp (primReadRelay.comp primEntryHist)))

theorem encoder_agree {p q : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < encodeBound n, p j = q j) : encoder p n = encoder q n := by
  unfold encoder
  generalize he : n.unpair = a at h ⊢
  obtain ⟨f, v⟩ := a
  rcases f with _ | _ | _ | _ | _ | _ | _ | f <;> try rfl
  change (if v.unpair.1 = 0 ∧ v.unpair.2.unpair.1 = 0 then
    relayEntry p (listOf v.unpair.2.unpair.2) else 0) =
    (if v.unpair.1 = 0 ∧ v.unpair.2.unpair.1 = 0 then
    relayEntry q (listOf v.unpair.2.unpair.2) else 0)
  let l := listOf v.unpair.2.unpair.2
  have h' : ∀ j < wordBound ((relayArgs l).1.length + 1 + (relayArgs l).2), p j = q j := by
    simpa [encodeBound, entryHist, relayArgs, he, l] using h
  have hEntry : relayEntry p l = relayEntry q l := by
    let choose (hi lo : Bool) : ℕ :=
      if isRelay l then
        if hi then leafCode true else if lo then 0 else relayNext l
      else 0
    exact congrArg₂ choose (event_agree (b := true) h') (event_agree (b := false) h')
  exact congrArg (fun x => if v.unpair.1 = 0 ∧ v.unpair.2.unpair.1 = 0 then x else 0) hEntry

/-! ## The decoder and the three reductions -/

def sampleIndex (s : List Bool) : ℕ := Nat.pair 0 (Nat.pair (relayCode (encode s) 0) (Nat.pair 1 3))

theorem sampleIndex_query (p : ℕ → ℕ) (s : List Bool) :
    sampleIndex s = queryCode (G := (encoded p).G) (0 : Fin 2) (relay (encode s) 0) (1 : Fin 2) 3 := by
  simp [sampleIndex, queryCode]

def nextBit (r : ℕ → ℕ) (s : List Bool) : Bool := roundBit (r (sampleIndex s))

theorem nextBit_forced {p r : ℕ → ℕ} {x : Profile (encoded p).G}
    (hr : NamesProfile (encoded p).G r x) {s : List Bool} {b : Bool}
    (h : (x (0 : Fin 2)).prob (relay (encode s) 0) (action (!b)) ≤ 1 / 10) :
    nextBit r s = b := by
  have herr := hr (0 : Fin 2) (relay (encode s) 0) (1 : Fin 2) 3
  rw [← sampleIndex_query p s] at herr
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  have hspec := roundBit_spec (r (sampleIndex s))
  cases b with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have hhalf : (1 / 2 : ℝ) ≤ ((ratOfNat (r (sampleIndex s)) : ℚ) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hspec.mp ht)
    change (x (0 : Fin 2)).prob (relay (encode s) 0) (1 : Fin 2) ≤ 1 / 10 at h
    norm_num at hu
    linarith
  | true =>
    apply hspec.mpr
    have hc := prob_complement x (relay (encode s) 0)
    change (x (0 : Fin 2)).prob (relay (encode s) 0) (0 : Fin 2) ≤ 1 / 10 at h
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

theorem path_sol {p r : ℕ → ℕ} {ε : ℚ} (hε : 0 ≤ ε) (he : ε ≤ eTol)
    (hdom : tree p ∈ WKLmv.dom) {x : Profile (encoded p).G}
    (hx : x ∈ (encoded p).Sol ε) (hr : NamesProfile (encoded p).G r x) :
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
      have hev : event p s (!b) m = true := by
        apply event_spec.mpr
        exact ⟨m, le_rfl, by simpa using hm, other m⟩
      have hb := nextBit_forced hr (force hdom.1 hε he hx hev 0 (Nat.zero_le _))
      change b = !b at hb
      cases hb' : b <;> simp [hb'] at hb
  refine ⟨tree p, path r, rfl, hdom, fun _ => rfl, fun n => ?_⟩
  rw [← stem_eq]
  exact extendible_mem (extend n)

theorem primSampleIndex : Primrec sampleIndex :=
  Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp
    (primRelayCode.comp Primrec.encode (Primrec.const 0)) (Primrec.const (Nat.pair 1 3)))

def decoder (g : ℕ → ℕ) (n : ℕ) : ℕ := bit (path (oddPart g) n)

open P4.OracleCodes.Proof (eval_comp eval_pair eval_zero eval_left eval_right
  eval_oracle eval_prec_zero eval_prec_succ)

/-- The state of the decoder is the code of the path prefix already constructed. -/
theorem realizes_decoder : ∃ K : OCode, ∀ g, Realizes K g (decoder g) := by
  let index (v : ℕ) := 2 * sampleIndex (decodedWord v) + 1
  let extend (v : ℕ) := encode (decodedWord v.unpair.1 ++ [roundBit v.unpair.2])
  have hi : Primrec index :=
    Primrec.nat_double_succ.comp (primSampleIndex.comp primDecodedWord)
  have he : Primrec extend :=
    Primrec.encode.comp (Primrec.list_concat.comp
      (primDecodedWord.comp (Primrec.fst.comp Primrec.unpair))
      (primRoundBit.comp (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨indexCode, hindex⟩ := P4.WeihrauchPreorder.Proof.primitiveCode hi
  obtain ⟨extendCode, hextend⟩ := P4.WeihrauchPreorder.Proof.primitiveCode he
  obtain ⟨bitCode, hbit⟩ := P4.WeihrauchPreorder.Proof.primitiveCode (primBit.comp primRoundBit)
  let read : OCode := .comp .oracle indexCode
  let push : OCode := .comp extendCode (.pair .right (.comp read .right))
  let prefixCode : OCode := .prec .zero (.comp push .right)
  let input : OCode := .pair .zero (.pair .left .right)
  refine ⟨.comp bitCode (.comp read (.comp prefixCode input)), ?_⟩
  intro g n
  have hread (s : List Bool) :
      read.eval g (encode s) = Part.some (oddPart g (sampleIndex s)) := by
    rw [eval_comp, hindex, Part.bind_some, eval_oracle]
    simp [index, oddPart, decodedWord_encode]
  have hp (k : ℕ) :
      prefixCode.eval g (Nat.pair 0 k) = Part.some (encode (stem (oddPart g) k)) := by
    induction k with
    | zero => rw [eval_prec_zero, eval_zero]; rfl
    | succ k ih =>
      rw [eval_prec_succ, ih, Part.bind_some]
      simp only [push, eval_comp, eval_pair, eval_right, Nat.unpair_pair, Part.bind_some,
        hread, Part.map_some, hextend]
      simp only [extend, Nat.unpair_pair, decodedWord_encode]
      rfl
  have hn : input.eval g n = Part.some (Nat.pair 0 n) := by
    simp only [input, eval_pair, eval_zero, eval_left, eval_right, Part.bind_some,
      Part.map_some, Nat.pair_unpair]
  rw [P4.OracleCodes.Proof.eval_comp, P4.OracleCodes.Proof.eval_comp,
    P4.OracleCodes.Proof.eval_comp, hn, Part.bind_some, hp, Part.bind_some, hread,
    Part.bind_some, hbit]
  exact Part.mem_some _

theorem nonlocal_relay : NonlocalRelayStatement := by
  obtain ⟨H, hH⟩ := realizes_of_bound onListsEncoder primEncodeBound encoder_agree
  obtain ⟨K, hK⟩ := realizes_decoder
  refine ⟨H, K, fun ε hε he p hp => ?_⟩
  obtain ⟨T, hT, hd⟩ := hp
  change T = tree p at hT
  subst T
  refine ⟨encoder p, hH p, encoder_dom p,
    P4.Existence.Proof.named_total _ (subset_main 7) ε hε _ (encoder_dom p), ?_⟩
  intro r hr
  change ∃ x ∈ (decodeInstance (encoder p)).Sol ε,
    NamesProfile (decodeInstance (encoder p)).G r x at hr
  rw [decode_encoder] at hr
  obtain ⟨x, hx, hr⟩ := hr
  refine ⟨decoder (pairStream p r), hK _, ?_⟩
  have hodd : oddPart (pairStream p r) = r := by
    funext j
    simp [oddPart, pairStream, show (2 * j + 1) / 2 = j by omega]
  change (fun n => bit (path (oddPart (pairStream p r)) n)) ∈ WKL.sol p
  rw [hodd]
  exact path_sol hε he hd hx hr

theorem uniform_statement (H K : OCode)
    (h : ReducesVia H K WKL (SolProblem (DNL 7) 0)) : CalibrationLeMainUniformStatement := by
  have hprim : OnLists (consStream 0) := by
    have hc : Primrec₂ (fun (l : List ℕ) (n : ℕ) =>
        Nat.casesOn (motive := fun _ => ℕ) n 0 (fun j => l.getD j 0)) :=
      Primrec.nat_casesOn' (Primrec.const 0) (Primrec.list_getD 0)
    have hcons : Primrec₂ (fun (l : List ℕ) (n : ℕ) => consStream 0 (fun i => l.getD i 0) n) :=
      hc.of_eq (fun _ n => by cases n <;> rfl)
    exact hcons
  obtain ⟨C, hC⟩ := realizes_of_bound hprim Primrec.id (by
    intro g g' n h
    cases n with
    | zero => rfl
    | succ n => exact h n (Nat.lt_succ_self n))
  let H' := P4.WeihrauchPreorder.Proof.substitute H C
  have hcons : ∀ {p r}, Realizes H p r → Realizes H' p (consStream 0 r) :=
    fun hr => P4.WeihrauchPreorder.Proof.realizes_substitute hr (hC _)
  refine ⟨H', K, fun p hp => ?_⟩
  obtain ⟨r, hr, hd, hn, hk⟩ := h p hp
  have hz : epsOf (consStream 0 r) = 0 := by
    norm_num [epsOf, consStream, ratOfNat, Nat.unpair_zero]
  have htail : tailStream (consStream 0 r) = r := rfl
  have hs : (SolProblemU MAIN).sol (consStream 0 r) = (SolProblem (DNL 7) 0).sol r := by
    change (SolProblem MAIN (epsOf (consStream 0 r))).sol (tailStream (consStream 0 r)) = _
    rw [hz, htail]
    rfl
  refine ⟨consStream 0 r, hcons hr, ?_, hs ▸ hn, ?_⟩
  · change 0 ≤ epsOf (consStream 0 r) ∧ epsOf (consStream 0 r) ≤ eTol ∧
      tailStream (consStream 0 r) ∈ MAIN
    rw [hz, htail]
    exact ⟨le_rfl, by norm_num [eTol], subset_main 7 hd⟩
  · rw [hs]
    exact hk

end Proof

theorem main_result : HMainStatement := by
  obtain ⟨H, K, h⟩ := Proof.nonlocal_relay
  refine ⟨⟨H, K, h⟩, ?_, Proof.uniform_statement H K (h 0 le_rfl (by norm_num [eTol]))⟩
  intro ε hε he
  refine ⟨H, K, fun p hp => ?_⟩
  obtain ⟨r, hr, hd, hn, hk⟩ := h ε hε he p hp
  exact ⟨r, hr, Proof.subset_main 7 hd, hn, hk⟩

end P4.MainHardness
