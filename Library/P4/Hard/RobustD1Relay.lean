import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value
import Library.P4.Model.OracleCodes
import Library.P4.Model.WeihrauchPreorder
import Library.P4.Model.Representations
import Library.P4.Model.Bellman
import Library.P4.Upper.Existence
import Library.P4.Upper.TreeReduction
import Library.P4.Hard.ExactCells
import Library.P4.Hard.WKLNotComputable
import Library.P4.Hard.MainHardness
import Library.P4.Hard.RelayChain


namespace P4.RobustD1Relay

/-!
# RobustD1Relay — WKL-hardness of the robust cell `(D_1, ε = 1/128)`: the contract's question H

Every conjunct is a frozen statement of `Library/P4/Targets.lean`, unchanged:

* `HUniformEncoderStatement` — one pair of oracle codes `(H, K)` reduces WKL to `Sol_ε` on `D_1`
  for **every** rational `ε ∈ [0, 1/128]` (H.2);
* `HReductionStatement` — `WKL ≤W Sol_{1/128}` on `D_1` (H.1);
* `HComputableInstanceStatement` — a computable `D_1` instance with an `e`-solution and no
  computable one (H.4, B.1e.4);
* `BCellNoncomputableStatement 1 eTol` — no uniform algorithm for the cell, even on the instances
  that have a solution (B.1e.1);
* `BD1RobustStatement` — the cell is Weihrauch-equivalent to `Cal.wkl.problem` (B.1e.2, B.1e.3);
* `BColEquivStatement 1` — on `D_1` the columns `ε = 1/128` and `ε = 0` are equivalent (B.C1.2).

The first two conjuncts are the open content.  The last four follow from them and from Library
theorems (`P4.WKLNotComputable` hardness transfer and monotonicity, `P4.TreeReduction` upper bound,
`P4.WeihrauchPreorder` preorder).  In truth value the conjunction is equivalent to `HReductionStatement`
alone, so its negation is the contract's negative answer `HFailureStatement` (the cell is total).

Source of the proposed proof: `p4/inbox/H1_one_sample_relay.md`, supplied from outside the run by
the sponsor (a proposal: no audit, no Lean).
-/

open P4

/-- H.2 ∧ H.1 ∧ H.4 ∧ B.1e.1 (negative side) ∧ B.1e.2/B.1e.3 with calibration `Cal.wkl` ∧ B.C1.2
(equivalence form), each exactly as frozen in `P4.Targets`. -/
def HRelayStatement : Prop :=
  HUniformEncoderStatement ∧ HReductionStatement ∧ HComputableInstanceStatement ∧
  BCellNoncomputableStatement 1 eTol ∧ BD1RobustStatement ∧ BColEquivStatement 1

/-! ## Proof

The helpers below live in `Proof`.

* `Proof.Relay` and the lemmas up to `Proof.chainLemma`: the relay-chain lemma
  (every `ε`-solution relays the bit along a one-sample LOCAL-1 chain entered with good posterior
  odds), reproduced from `Work/RelayChain.root/Attempt.lean`.
* `Proof.Enc`: the encoder.  A spine `A_0, B_0, A_1, B_1, …` (moves `(0,0)` then `(1,0)`)
  forces the column player at `A_k` and the row player at `B_k`; the forced moves drive the
  posterior odds peer : tree and noise : tree of both players to at most `1/96` and `1/12` at
  every `A_k`, `k ≥ 1`.  The exit `A_k ++ [(0,1)]` starts the chain of the binary word coded by
  `k - 1`, which ends (carrying the surviving child) at the first stage at which a child of the word
  is dead.  The decoder reads the row player's entrance coordinate.
* `Proof.relay_of_uniform`: outline Step 5 (the remaining conjuncts from H.2).
-/

namespace Proof.Relay

export P4.RelayChain.P4.Relay (relayer waiter oppAll zAct path IsChain EntryRatios)

end Proof.Relay

open Proof.Relay

export P4.RelayChain (ChainStatement)

namespace Proof

open scoped BigOperators Topology
open Filter

variable {G : Game} (mp : G.IsMatchingPennies (1 / 2))

include mp

export P4.RelayChain.Proof (action_val relayer_val waiter_val roles_ne opp_unique actions
  action_ne opponent opp_ne opps opp_card join_own opp_join payoff post_dist post_zero post_sum
  pred_three noise peer pred_pos bayes reward winningOpp reward_eq reward_noise reward_bounds
  reward_complement envelope backup backup_envelope backup_mono backup_shift optimal_step
  qstar_eq optimal_upper optimal_lower gap wrong_prob path_succ path_length path_prefix OffPath
  off_append off_child z_wait z_relay opp_z_relay opp_z_wait wait_winningOpp relay_winningOpp
  Safe safe_win safe_value waiter_gap relay_gap Ratios waiter_bound relay_bound)

omit mp

end Proof

namespace Proof

open scoped BigOperators Topology
open Filter

variable {I : Instance} {x : Profile I.G} {i : I.G.Player}
  (mp : I.G.IsMatchingPennies (1 / 2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t + 3) = 0)

export P4.ExactCells.Proof (tsum_three)

end Proof

namespace Proof

open scoped BigOperators Topology
open Filter
open P4.Existence.Proof (optimal actions_nonempty optimal_bounds)

variable {I : Instance} {x : Profile I.G} {i : I.G.Player}
  (mp : I.G.IsMatchingPennies (1 / 2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t + 3) = 0)

end Proof

namespace Proof

open scoped BigOperators

variable {G : Game} (mp : G.IsMatchingPennies (1 / 2))

variable {I : Instance} {x : Profile I.G} {g : I.G.History} {S b : ℕ}
  (hm : I.G.IsMatchingPennies (1 / 2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t + 3) = 0) (chain : IsChain I x g S b)

end Proof

namespace Proof

open scoped BigOperators

variable {I : Instance} {x : Profile I.G} {g : I.G.History} {S b : ℕ}
  (hm : I.G.IsMatchingPennies (1 / 2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t + 3) = 0) (chain : IsChain I x g S b)
  {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ I.Sol ε)

include hm hv ht in
theorem advance (i : I.G.Player) (h : I.G.History) (z : I.G.JointAction) (t : ℕ)
    {r c : ℝ} (hr : 0 ≤ r)
    (hp : I.posterior x i h t ≤ r * I.posterior x i h 2)
    (hk : I.kernel x i t h (I.G.opp i z) ≤ c * I.kernel x i 2 h (I.G.opp i z)) :
    I.posterior x i (h ++ [z]) t ≤ (r * c) * I.posterior x i (h ++ [z]) 2 := by
  let d := I.G.opp i z
  have hd := pred_pos (x := x) hm hv ht i h d
  apply le_of_mul_le_mul_left _ hd
  have step (s : ℕ) := P4.Bellman.main_result.2.2.2.2.2.1 I hv x i h z s
  rw [mul_comm (I.pred x i h d), step t]
  have h₂ : I.pred x i h d * I.posterior x i (h ++ [z]) 2 =
      I.posterior x i h 2 * I.kernel x i 2 h d := by rw [mul_comm, step 2]
  rw [mul_left_comm _ (r*c), h₂]
  calc
    _ ≤ (r * I.posterior x i h 2) * (c * I.kernel x i 2 h d) :=
      mul_le_mul hp hk
        ((P4.BayesSpine.main_result.2.2.1 I x i t h).1 d)
        (mul_nonneg hr ((post_dist (x := x) (i := i) hv h).1 2))
    _ = _ := by ring

include hm hv ht chain he hx in
theorem path_ratios (entry : EntryRatios I x g) (u : ℕ) (hu : u ≤ S) :
    Ratios x (relayer I.G u) (path I.G g u) (1/12) (1/3) ∧
    Ratios x (waiter I.G u) (path I.G g u) (1/12) (2/3) := by
  induction u with
  | zero =>
    have er := entry (relayer I.G 0)
    have ew := entry (waiter I.G 0)
    have hp := (post_dist (x := x) (i := waiter I.G 0) hv g).1 2
    simp only [path, List.range_zero, List.map_nil, List.append_nil]
    exact ⟨er, ew.1,
      ew.2.trans (mul_le_mul_of_nonneg_right (by norm_num : (1/3 : ℝ) ≤ 2/3) hp)⟩
  | succ u ih =>
    obtain ⟨rr, wr⟩ := ih (by omega)
    let h := path I.G g u
    let R := relayer I.G u
    let W := waiter I.G u
    let z := zAct I.G u
    have hW := waiter_bound hm hv ht chain he hx u (by omega) wr
    have rw2 : I.kernel x R 2 h (I.G.opp R z) ≥ 1/4 := by
      change _ ≤ I.kernel x (relayer I.G u) 2 (path I.G g u) _
      rw [opp_z_relay hm, chain.relay u (by omega) 0 (by decide)]
      linarith [(x W).nonneg (path I.G g (u+1)) (I.G.decodeAct W (if u % 2 = 0 then 0 else 1 - 0))]
    have rw0 : I.kernel x R 0 h (I.G.opp R z) ≤ 1/16 := by
      change I.kernel x (relayer I.G u) 0 (path I.G g u) _ ≤ _
      rw [opp_z_relay hm, peer hm R ⟨W, (roles_ne hm u).symm⟩]
      exact hW
    have ww2 : I.kernel x W 2 h (I.G.opp W z) = 1 := by
      change I.kernel x (waiter I.G u) 2 (path I.G g u) _ = _
      rw [opp_z_wait hm, chain.wait u (by omega)]
    have ww0 : I.kernel x W 0 h (I.G.opp W z) ≤ 1 := by
      obtain ⟨hn, hs⟩ := P4.BayesSpine.main_result.2.2.1 I x W 0 h
      rw [← hs]
      exact Finset.single_le_sum (fun d _ => hn d) (Finset.mem_univ _)
    have r0 := advance hm hv ht R h z 0 (by norm_num : (0 : ℝ) ≤ 1/12) rr.1
      (c := 1/4) (by linarith)
    have r1 := advance hm hv ht R h z 1 (by norm_num : (0 : ℝ) ≤ 1/3) rr.2
      (c := 2) (by rw [noise hm]; linarith)
    have w0 := advance hm hv ht W h z 0 (by norm_num : (0 : ℝ) ≤ 1/12) wr.1
      (c := 1) (by rw [ww2, mul_one]; exact ww0)
    have w1 := advance hm hv ht W h z 1 (by norm_num : (0 : ℝ) ≤ 2/3) wr.2
      (c := 1/2) (by simp [ww2, noise hm])
    have eR : waiter I.G (u+1) = R := Fin.ext (by
      change (waiter I.G (u+1)).val = (relayer I.G u).val
      rw [waiter_val hm, relayer_val hm]
      omega)
    have hn := (post_dist (x := x) (i := R) hv (h ++ [z])).1 2
    rw [path_succ, eR]
    change Ratios x W (h ++ [z]) (1/12) (1/3) ∧ Ratios x R (h ++ [z]) (1/12) (2/3)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa using w0
    · linarith
    · linarith
    · linarith

end Proof

namespace Proof

open scoped BigOperators

theorem chainLemma : ChainStatement := by
  intro I hv hm _ _ _ ht ε _ he x hx g S b hb chain entry u hu
  open Proof in
  have ratios (v : ℕ) (hv' : v ≤ S) := path_ratios hm hv ht chain he hx entry v hv'
  refine ⟨?_, Proof.waiter_bound hm hv ht chain he hx u hu (ratios u hu).2⟩
  refine Nat.decreasingInduction'
    (motive := fun v => (7/8 : ℝ) ≤
      (x (relayer I.G v)).prob (path I.G g v) (I.G.decodeAct (relayer I.G v) b)) ?_ hu ?_
  · intro v hvS _ ih
    apply Proof.relay_bound hm hv ht chain he hx v hvS.le hb (ratios v hvS.le).1
    rw [Proof.relay_winningOpp hm]
    let c := if v % 2 = 0 then b else 1 - b
    change _ ≤ I.kernel x (relayer I.G v) 2 (path I.G g v) (oppAll I.G _ c)
    have hc : c ≤ 1 := by dsimp [c]; split <;> omega
    rw [chain.relay v hvS c hc]
    have eq : (if v % 2 = 0 then c else 1 - c) = b := by
      by_cases ev : v % 2 = 0
      · simp [c, ev]
      · rw [ite_eq_right ev, show c = 1 - b from ite_eq_right ev]
        omega
    rw [eq]
    change (7/8 : ℝ) ≤ (x (waiter I.G v)).prob (path I.G g (v+1))
      (I.G.decodeAct (waiter I.G v) b) at ih
    linarith
  · apply Proof.relay_bound hm hv ht chain he hx S le_rfl hb (ratios S le_rfl).1
    rw [Proof.relay_winningOpp hm, chain.last (if S % 2 = 0 then b else 1-b)
      (by split <;> omega), ite_eq_left rfl]
    norm_num

end Proof

namespace Proof.Enc

open Encodable
open P4.Representations.Proof (branchCode triple branch_mod branch_div triple_nth0 triple_nth1
  triple_nth2 branch_child nth_div_lt nth_lt_of_pos nth_encode listCode list_decode player_val)
open P4.MainHardness.Proof (bit dead dead_spec dead_mono extendible event event_spec event_excl
  root_extendible extendible_child extendible_mem roundBit roundBit_spec decodedWord
  decodedWord_encode primDecodedWord wordBound primWordBound dead_agree payoffCode weightCode
  buildGame buildInstance primPayoff primWeight primRoundBit primBit)

/-! ## The automaton classifying histories -/

/-- Code of the joint move (row `r`, column `c`). -/
def jc (r c : ℕ) : ℕ := encode [r, c]

/-- Code of the chain move `z_u`. -/
def zc (u : ℕ) : ℕ := jc 0 (u % 2)

/-- States `(tag, k, u)`: tag 0 = spine node `A k`, 1 = spine node `B k`, 2 = chain `k` at
step `u`, 3 = off. -/
abbrev St := ℕ × ℕ × ℕ

def offSt : St := (3, 0, 0)

def step (s : St) (c : ℕ) : St :=
  if s.1 = 0 then
    (if c = jc 0 0 then (1, s.2.1, 0)
      else if c = jc 0 1 ∧ 1 ≤ s.2.1 then (2, s.2.1, 0) else offSt)
  else if s.1 = 1 then
    (if c = jc 1 0 then (0, s.2.1 + 1, 0) else offSt)
  else if s.1 = 2 then
    (if c = zc s.2.2 then (2, s.2.1, s.2.2 + 1) else offSt)
  else offSt

def cls (l : List ℕ) : St := l.foldl step (0, 0, 0)

theorem cls_snoc (l : List ℕ) (c : ℕ) : cls (l ++ [c]) = step (cls l) c := by
  simp [cls, List.foldl_append]

/-! ## Tree codes -/

def leafC (c : ℕ) : ℕ := 3 * encode [c, c]
def coinC (q lo hi : ℕ) : ℕ := branchCode 1 q lo hi
def sampleC (j g ks : ℕ) : ℕ := branchCode 2 j g ks
def halfC : ℕ := Nat.pair 2 1
def eighthC : ℕ := Nat.pair 2 7
def fairC : ℕ := coinC halfC (leafC 0) (leafC 1)
def flipC (u c : ℕ) : ℕ := if u % 2 = 0 then c else 1 - c
def lastC (u b : ℕ) : ℕ := coinC halfC fairC (leafC (flipC u b))
def relayC (u : ℕ) (l : List ℕ) : ℕ :=
  coinC halfC fairC (sampleC (u + 1) (encode (l ++ [zc u]))
    (encode [leafC (flipC u 0), leafC (flipC u 1)]))

def kill (p : ℕ → ℕ) (σ : List Bool) (d : ℕ) : Bool :=
  dead p (σ ++ [false]) d || dead p (σ ++ [true]) d

def relayerC (p : ℕ → ℕ) (σ : List Bool) (u : ℕ) (l : List ℕ) : ℕ :=
  if (decide (1 ≤ u) && kill p σ (u - 1)) = true then leafC 0
  else if kill p σ u = true then lastC u (bit (dead p (σ ++ [false]) u))
  else relayC u l

def chainC (p : ℕ → ℕ) (k u i : ℕ) (l : List ℕ) : ℕ :=
  if i = (u + 1) % 2 then leafC (u % 2) else relayerC p (decodedWord (k - 1)) u l

def treeC (p : ℕ → ℕ) (i : ℕ) (l : List ℕ) : ℕ :=
  if (cls l).1 = 0 then (if i = 0 then coinC eighthC (leafC 0) (leafC 1) else leafC 0)
  else if (cls l).1 = 1 then (if i = 0 then leafC 0 else leafC 1)
  else if (cls l).1 = 2 then chainC p (cls l).2.1 (cls l).2.2 i l
  else leafC 0

/-! ## The encoder -/

def encoder (p : ℕ → ℕ) (n : ℕ) : ℕ :=
  let (field, arg) := n.unpair
  match field with
  | 2 => payoffCode arg.unpair.1 arg.unpair.2
  | 3 => Nat.pair 1 0
  | 4 => weightCode arg.unpair.2
  | 5 => 3
  | 6 =>
    if arg.unpair.2.unpair.1 = 0 then treeC p arg.unpair.1 (listOf arg.unpair.2.unpair.2)
    else 0
  | _ => 0

abbrev encoded (p : ℕ → ℕ) := buildInstance (encoder p) (buildGame (encoder p) 0 (fun _ => 0))

theorem gameOf_encoder (p : ℕ → ℕ) :
    gameOf (encoder p) = buildGame (encoder p) 0 (fun _ => 0) := by
  change buildGame (encoder p) 0 (fun j => encoder p (Nat.pair 1 j)) = _
  congr 1
  funext j
  simp [encoder]

theorem decode_encoder (p : ℕ → ℕ) : decodeInstance (encoder p) = encoded p :=
  congrArg (buildInstance (encoder p)) (gameOf_encoder p)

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
    (encoded p).w i (t + 3) = 0 := by
  rw [weight]; norm_num [weightCode, ratOfNat, Nat.unpair_zero]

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

theorem payoff' (p : ℕ → ℕ) (i : (encoded p).G.Player) (a : (encoded p).G.JointAction) :
    (encoded p).G.u i a =
      if decide ((a (0 : Fin 2) : ℕ) = (a (1 : Fin 2) : ℕ)) = decide (i = (0 : Fin 2))
      then 1 else 0 := by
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
    rw [payoff', payoff']
    by_cases h : (a (0 : Fin 2) : ℕ) = (a (1 : Fin 2) : ℕ) <;> simp [h]

theorem tree_eq (p : ℕ → ℕ) (i : (encoded p).G.Player) (h : (encoded p).G.History) :
    (encoded p).tree i 0 h = (encoded p).G.decodeTree i (treeC p i (h.map codeJoint)) := by
  change (encoded p).G.decodeTree i
    (encoder p (Nat.pair 6 (Nat.pair i (Nat.pair 0 (codeHist h))))) = _
  simp [encoder, codeHist]

/-! ## Decoding tree codes -/

theorem fuel_eq (G : Game) (i : G.Player) :
    ∀ c f, c ≤ f → G.decodeTreeFuel i f c = G.decodeTree i c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro f hf
    unfold Game.decodeTree
    rcases c with _ | c
    · cases f with
      | zero => rfl
      | succ f => simp [Game.decodeTreeFuel]
    · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hc : 0 < c + 1 := by omega
      have k0 := nth_div_lt hc 0
      have k1 := nth_div_lt hc 1
      have k2 := nth_div_lt hc 2
      have kid (a : ℕ) : nth (nth ((c + 1) / 3) 2) a < c + 1 := by
        by_cases hp : 0 < nth ((c + 1) / 3) 2
        · exact (nth_lt_of_pos hp a).trans k2
        · have hz : nth ((c + 1) / 3) 2 = 0 := by omega
          rw [hz]
          have h0 : listOf 0 = [] := list_decode []
          simp [nth, h0]
      simp only [Game.decodeTreeFuel]
      rw [ih _ k1 f (by omega), ih _ k1 c (by omega), ih _ k2 f (by omega),
        ih _ k2 c (by omega)]
      have e (a : ℕ) : G.decodeTreeFuel i f (nth (nth ((c + 1) / 3) 2) a) =
          G.decodeTreeFuel i c (nth (nth ((c + 1) / 3) 2) a) := by
        have ka := kid a
        rw [ih _ ka f (by omega), ih _ ka c (by omega)]
      simp only [e]

theorem decodeTree_pos (G : Game) (i : G.Player) {c : ℕ} (hc : 0 < c) :
    G.decodeTree i c =
      if c % 3 = 0 then DTree.leaf (G.decodeOpp i (c / 3))
      else if c % 3 = 1 then
        DTree.coin (clamp01 (ratOfNat (nth (c / 3) 0))) (clamp01_mem _)
          (G.decodeTree i (nth (c / 3) 1)) (G.decodeTree i (nth (c / 3) 2))
      else
        DTree.sample (G.decodePlayer (nth (c / 3) 0)) (G.decodeHist (nth (c / 3) 1))
          (fun a => G.decodeTree i (nth (nth (c / 3) 2) a)) := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hc : 0 < c + 1 := by omega
  have k1 := nth_div_lt hc 1
  have k2 := nth_div_lt hc 2
  have kid (a : ℕ) : nth (nth ((c + 1) / 3) 2) a < c + 1 := by
    by_cases hp : 0 < nth ((c + 1) / 3) 2
    · exact (nth_lt_of_pos hp a).trans k2
    · have hz : nth ((c + 1) / 3) 2 = 0 := by omega
      rw [hz]
      have h0 : listOf 0 = [] := list_decode []
      simp [nth, h0]
  conv_lhs => unfold Game.decodeTree
  simp only [Game.decodeTreeFuel]
  rw [fuel_eq G i _ c (by omega), fuel_eq G i _ c (by omega)]
  have e (a : ℕ) : G.decodeTreeFuel i c (nth (nth ((c + 1) / 3) 2) a) =
      G.decodeTree i (nth (nth ((c + 1) / 3) 2) a) := by
    have ka := kid a
    rw [fuel_eq G i _ c (by omega)]
  simp only [e]

theorem decode_leafC (G : Game) (i : G.Player) (c : ℕ) :
    G.decodeTree i (leafC c) = .leaf (G.decodeOpp i (encode [c, c])) := by
  have hpos : 0 < encode [c, c] := by simp [Encodable.encode_list_cons]
  rw [decodeTree_pos G i (by unfold leafC; omega)]
  have h1 : leafC c % 3 = 0 := by unfold leafC; omega
  have h2 : leafC c / 3 = encode [c, c] := by unfold leafC; omega
  simp only [h1, h2, ite_true]

theorem decode_coinC (G : Game) (i : G.Player) (q lo hi : ℕ) :
    G.decodeTree i (coinC q lo hi) =
      .coin (clamp01 (ratOfNat q)) (clamp01_mem _) (G.decodeTree i lo) (G.decodeTree i hi) := by
  have hc := branch_child 1 q lo hi
  unfold coinC
  rw [decodeTree_pos G i (lt_of_le_of_lt (Nat.zero_le _) hc.1)]
  rw [branch_mod _ _ _ _ (by decide : 1 < 3), branch_div _ _ _ _ (by decide : 1 < 3),
    triple_nth0, triple_nth1, triple_nth2]
  simp

theorem decode_sampleC (G : Game) (i : G.Player) (j g ks : ℕ) :
    G.decodeTree i (sampleC j g ks) =
      .sample (G.decodePlayer j) (G.decodeHist g) (fun a => G.decodeTree i (nth ks a)) := by
  have hc := branch_child 2 j g ks
  unfold sampleC
  rw [decodeTree_pos G i (lt_of_le_of_lt (Nat.zero_le _) hc.1)]
  rw [branch_mod _ _ _ _ (by decide : 2 < 3), branch_div _ _ _ _ (by decide : 2 < 3),
    triple_nth0, triple_nth1, triple_nth2]
  simp

/-! ## Histories of the encoded game -/

def jm (G : Game) (r c : ℕ) : G.JointAction :=
  fun j => G.decodeAct j (if (j : ℕ) = 0 then r else c)

theorem zAct_eq (G : Game) (u : ℕ) : zAct G u = jm G 0 (u % 2) := rfl

theorem jc_inj {a b c d : ℕ} : jc a b = jc c d ↔ a = c ∧ b = d := by
  unfold jc
  constructor
  · intro h
    have := Encodable.encode_injective h
    simpa using this
  · rintro ⟨rfl, rfl⟩
    rfl

section Hist

variable (p : ℕ → ℕ)

theorem codeJoint_enc (a : (encoded p).G.JointAction) :
    codeJoint a = jc (a (0 : Fin 2)) (a (1 : Fin 2)) := by
  simp [codeJoint, jc, List.ofFn_succ]

theorem jm_val {r c : ℕ} (hr : r ≤ 1) (hc : c ≤ 1) :
    ((jm (encoded p).G r c (0 : Fin 2) : ℕ) = r) ∧ ((jm (encoded p).G r c (1 : Fin 2) : ℕ) = c) := by
  constructor
  · change r % 2 = r
    omega
  · change c % 2 = c
    omega

theorem code_jm {r c : ℕ} (hr : r ≤ 1) (hc : c ≤ 1) :
    codeJoint (jm (encoded p).G r c) = jc r c := by
  rw [codeJoint_enc, (jm_val p hr hc).1, (jm_val p hr hc).2]

theorem code_zAct (u : ℕ) : codeJoint (zAct (encoded p).G u) = zc u := by
  rw [zAct_eq, code_jm p (by decide) (by omega)]
  rfl

theorem codeJoint_inj : Function.Injective (codeJoint : (encoded p).G.JointAction → ℕ) :=
  fun a b h => by
    rw [← (encoded p).G.decodeJoint_codeJoint a, h, (encoded p).G.decodeJoint_codeJoint]

def st (h : (encoded p).G.History) : St := cls (h.map codeJoint)

theorem st_snoc (h : (encoded p).G.History) (z : (encoded p).G.JointAction) :
    st p (h ++ [z]) = step (st p h) (codeJoint z) := by
  simp [st, cls_snoc]

def spineA : ℕ → (encoded p).G.History
  | 0 => []
  | k + 1 => spineA k ++ [jm _ 0 0, jm _ 1 0]

def spineB (k : ℕ) : (encoded p).G.History := spineA p k ++ [jm _ 0 0]

def exitE (k : ℕ) : (encoded p).G.History := spineA p k ++ [jm _ 0 1]

theorem spineA_succ (k : ℕ) : spineA p (k + 1) = spineB p k ++ [jm _ 1 0] := by
  simp [spineA, spineB]

theorem step_off {s : St} (h : s.1 = 3) (c : ℕ) : step s c = offSt := by
  unfold step
  simp [h]

theorem st_A (k : ℕ) : st p (spineA p k) = (0, k, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spineA_succ, spineB, st_snoc, st_snoc, ih, code_jm p (by decide) (by decide),
      code_jm p (by decide) (by decide)]
    simp [step]

theorem st_B (k : ℕ) : st p (spineB p k) = (1, k, 0) := by
  rw [spineB, st_snoc, st_A, code_jm p (by decide) (by decide)]
  simp [step]

theorem st_E {k : ℕ} (hk : 1 ≤ k) : st p (exitE p k) = (2, k, 0) := by
  rw [exitE, st_snoc, st_A, code_jm p (by decide) (by decide)]
  have hne : jc 0 1 ≠ jc 0 0 := fun e => by simp [jc_inj] at e
  simp [step, hne, hk]

theorem st_path {k : ℕ} (hk : 1 ≤ k) (u : ℕ) :
    st p (path (encoded p).G (exitE p k) u) = (2, k, u) := by
  induction u with
  | zero => simpa [path] using st_E p hk
  | succ u ih =>
    rw [path_succ, st_snoc, ih, code_zAct]
    simp [step]

theorem st_below {k : ℕ} (hk : 1 ≤ k) (t : (encoded p).G.History) :
    (st p (exitE p k ++ t) = (2, k, t.length) ∧
      exitE p k ++ t = path (encoded p).G (exitE p k) t.length) ∨
    (st p (exitE p k ++ t)).1 = 3 := by
  induction t using List.reverseRecOn with
  | nil => exact Or.inl ⟨by simpa using st_E p hk, by simp [path]⟩
  | append_singleton t z ih =>
    rw [← List.append_assoc, st_snoc]
    rcases ih with ⟨hs, hp⟩ | h3
    · rw [hs]
      by_cases hz : codeJoint z = zc t.length
      · left
        have ez : z = zAct (encoded p).G t.length :=
          codeJoint_inj p (hz.trans (code_zAct p _).symm)
        refine ⟨by simp [step, hz], ?_⟩
        rw [hp, List.length_append, List.length_singleton, path_succ, ez]
      · right
        simp [step, hz, offSt]
    · right
      rw [step_off h3]
      rfl

theorem off_of_below {k : ℕ} (hk : 1 ≤ k) {h : (encoded p).G.History}
    (hpre : exitE p k <+: h) (hoff : ∀ u, h ≠ path (encoded p).G (exitE p k) u) :
    (st p h).1 = 3 := by
  obtain ⟨t, rfl⟩ := hpre
  rcases st_below p hk t with ⟨_, hp⟩ | h3
  · exact absurd hp (hoff _)
  · exact h3

theorem off_snoc {h : (encoded p).G.History} (h3 : (st p h).1 = 3) (z : (encoded p).G.JointAction) :
    (st p (h ++ [z])).1 = 3 := by
  rw [st_snoc, step_off h3]
  rfl

/-! ## Kernels of the tree type -/

theorem decodeOpp_cc (i : (encoded p).G.Player) (c : ℕ) :
    (encoded p).G.decodeOpp i (encode [c, c]) = oppAll (encoded p).G i c := by
  funext j
  have hj : (j.1 : ℕ) < 2 := j.1.isLt
  simp only [Game.decodeOpp, oppAll, nth, listOf, Denumerable.ofNat_encode]
  congr 1
  interval_cases (j.1 : ℕ) <;> rfl

theorem kernel_two (x : Profile (encoded p).G) (i : (encoded p).G.Player)
    (h : (encoded p).G.History) (d : (encoded p).G.OppAction i) :
    (encoded p).kernel x i 2 h d =
      ((encoded p).G.decodeTree i (treeC p i (h.map codeJoint))).eval x d := by
  change ((encoded p).tree i 0 h).eval x d = _
  rw [tree_eq]

theorem eval_leaf (x : Profile (encoded p).G) (i : (encoded p).G.Player) {c d : ℕ}
    (hc : c ≤ 1) (hd : d ≤ 1) :
    ((encoded p).G.decodeTree i (leafC c)).eval x (oppAll _ i d) = if d = c then 1 else 0 := by
  classical
  rw [decode_leafC, decodeOpp_cc, DTree.eval]
  by_cases e : d = c
  · subst e; simp
  · have hne : oppAll (encoded p).G i d ≠ oppAll (encoded p).G i c := by
      have h := opp_ne (instance_mp p) i
      have hd' : d = 0 ∨ d = 1 := by omega
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hd' with rfl | rfl <;> rcases hc' with rfl | rfl <;> simp_all [eq_comm]
    simp [hne, e]

theorem eval_coin (x : Profile (encoded p).G) (i : (encoded p).G.Player) (q lo hi : ℕ)
    (d : (encoded p).G.OppAction i) :
    ((encoded p).G.decodeTree i (coinC q lo hi)).eval x d =
      (1 - ((clamp01 (ratOfNat q) : ℚ) : ℝ)) * ((encoded p).G.decodeTree i lo).eval x d +
        ((clamp01 (ratOfNat q) : ℚ) : ℝ) * ((encoded p).G.decodeTree i hi).eval x d := by
  rw [decode_coinC, DTree.eval]

theorem half_val : ((clamp01 (ratOfNat halfC) : ℚ) : ℝ) = 1 / 2 := by
  norm_num [halfC, ratOfNat, clamp01]

theorem eighth_val : ((clamp01 (ratOfNat eighthC) : ℚ) : ℝ) = 1 / 8 := by
  norm_num [eighthC, ratOfNat, clamp01]

theorem treeC_A {l : List ℕ} (h0 : (cls l).1 = 0) (i : ℕ) :
    treeC p i l = if i = 0 then coinC eighthC (leafC 0) (leafC 1) else leafC 0 := by
  simp [treeC, h0]

theorem treeC_B {l : List ℕ} (h1 : (cls l).1 = 1) (i : ℕ) :
    treeC p i l = if i = 0 then leafC 0 else leafC 1 := by
  simp [treeC, h1]

theorem treeC_C {l : List ℕ} (h2 : (cls l).1 = 2) (i : ℕ) :
    treeC p i l = chainC p (cls l).2.1 (cls l).2.2 i l := by
  simp [treeC, h2]

theorem treeC_off {l : List ℕ} (h3 : (cls l).1 = 3) (i : ℕ) : treeC p i l = leafC 0 := by
  simp [treeC, h3]

end Hist

/-! ## The safe region and the forcing lemma -/

section Analysis

variable {p : ℕ → ℕ} {x : Profile (encoded p).G}

theorem kernel_le_one (i : (encoded p).G.Player) (t : ℕ) (h : (encoded p).G.History)
    (d : (encoded p).G.OppAction i) : (encoded p).kernel x i t h d ≤ 1 := by
  obtain ⟨hn, hs⟩ := P4.BayesSpine.main_result.2.2.1 (encoded p) x i t h
  rw [← hs]
  exact Finset.single_le_sum (fun d _ => hn d) (Finset.mem_univ _)

theorem kA_row0 {h : (encoded p).G.History} (h0 : (st p h).1 = 0) :
    (encoded p).kernel x 0 2 h (oppAll _ 0 0) = 7 / 8 := by
  rw [kernel_two, treeC_A p (l := h.map codeJoint) h0]
  simp only [Fin.isValue, Fin.val_zero, ite_true]
  rw [eval_coin, eval_leaf p x 0 (by decide) (by decide), eval_leaf p x 0 (by decide) (by decide),
    eighth_val]
  norm_num

theorem kA_row1 {h : (encoded p).G.History} (h0 : (st p h).1 = 0) :
    (encoded p).kernel x 0 2 h (oppAll _ 0 1) = 1 / 8 := by
  rw [kernel_two, treeC_A p (l := h.map codeJoint) h0]
  simp only [Fin.isValue, Fin.val_zero, ite_true]
  rw [eval_coin, eval_leaf p x 0 (by decide) (by decide), eval_leaf p x 0 (by decide) (by decide),
    eighth_val]
  norm_num

theorem kA_col {h : (encoded p).G.History} (h0 : (st p h).1 = 0) :
    (encoded p).kernel x 1 2 h (oppAll _ 1 0) = 1 := by
  rw [kernel_two, treeC_A p (l := h.map codeJoint) h0]
  simp only [Fin.isValue, Fin.val_one, one_ne_zero, ite_false]
  rw [eval_leaf p x 1 (by decide) (by decide)]
  simp

theorem kB_row {h : (encoded p).G.History} (h1 : (st p h).1 = 1) :
    (encoded p).kernel x 0 2 h (oppAll _ 0 0) = 1 := by
  rw [kernel_two, treeC_B p (l := h.map codeJoint) h1]
  simp only [Fin.isValue, Fin.val_zero, ite_true]
  rw [eval_leaf p x 0 (by decide) (by decide)]
  simp

theorem kB_col {h : (encoded p).G.History} (h1 : (st p h).1 = 1) :
    (encoded p).kernel x 1 2 h (oppAll _ 1 1) = 1 := by
  rw [kernel_two, treeC_B p (l := h.map codeJoint) h1]
  simp only [Fin.isValue, Fin.val_one, one_ne_zero, ite_false]
  rw [eval_leaf p x 1 (by decide) (by decide)]
  simp

theorem kOff {h : (encoded p).G.History} (h3 : (st p h).1 = 3) (i : (encoded p).G.Player) :
    (encoded p).kernel x i 2 h (oppAll _ i 0) = 1 := by
  rw [kernel_two, treeC_off p (l := h.map codeJoint) h3, eval_leaf p x i (by decide) (by decide)]
  simp

theorem kWait {h : (encoded p).G.History} {k u : ℕ} (hs : st p h = (2, k, u)) :
    (encoded p).kernel x (waiter _ u) 2 h (oppAll _ (waiter _ u) (u % 2)) = 1 := by
  have h2 : (cls (h.map codeJoint)).1 = 2 := by
    change (st p h).1 = 2
    rw [hs]
  rw [kernel_two, treeC_C p h2]
  have hw := waiter_val (instance_mp p) u
  have hc : cls (h.map codeJoint) = (2, k, u) := hs
  have e : chainC p (cls (h.map codeJoint)).2.1 (cls (h.map codeJoint)).2.2
      (waiter (encoded p).G u : ℕ) (h.map codeJoint) = leafC (u % 2) := by
    rw [hc]
    unfold chainC
    rw [ite_eq_left_iff.mpr (fun hn => absurd hw hn)]
  rw [e, eval_leaf p x _ (by omega) (by omega)]
  simp

/-- Histories from which player `i` can win against the tree forever. -/
def SafeG (p : ℕ → ℕ) (i : (encoded p).G.Player) (h : (encoded p).G.History) : Prop :=
  (st p h).1 = 3 ∨ ((st p h).1 = 2 ∧ i = waiter _ (st p h).2.2)

theorem safeG_win (i : (encoded p).G.Player) (h : (encoded p).G.History) (hs : SafeG p i h) :
    ∃ a : (encoded p).G.Act i, reward x i h a 2 = 1 ∧
      ∀ d, SafeG p i (h ++ [(encoded p).G.join i a d]) := by
  have hm := instance_mp p
  rcases hs with h3 | ⟨h2, hi⟩
  · let a := if i.val = 0 then 0 else 1
    have ha : a ≤ 1 := by dsimp [a]; split <;> decide
    refine ⟨(encoded p).G.decodeAct i a, ?_, fun d => Or.inl (off_snoc p h3 _)⟩
    rw [reward_eq hm h ha]
    have e : winningOpp i a = 0 := by
      by_cases hi : i.val = 0 <;> simp [winningOpp, a, hi]
    rw [e, kOff h3]
  · refine ⟨(encoded p).G.decodeAct i 1, ?_, fun d => Or.inl ?_⟩
    · have hst : st p h = (2, (st p h).2.1, (st p h).2.2) := by
        ext <;> simp [h2]
      rw [reward_eq hm h (by decide : 1 ≤ 1), hi, wait_winningOpp hm]
      exact kWait hst
    · rw [st_snoc]
      have hst : st p h = (2, (st p h).2.1, (st p h).2.2) := by
        ext <;> simp [h2]
      have hne : codeJoint ((encoded p).G.join i ((encoded p).G.decodeAct i 1) d) ≠
          zc (st p h).2.2 := by
        rw [← code_zAct p]
        intro e
        have ez := codeJoint_inj p e
        have hc := congrFun ez i
        rw [join_own, hi, z_wait hm] at hc
        exact action_ne hm _ (by decide : 1 ≤ 1) (by decide : 0 ≤ 1) (by decide) hc
      rw [hst]
      simp [step, hne, offSt]

theorem safeG_value (i : (encoded p).G.Player) (h : (encoded p).G.History) (hs : SafeG p i h) :
    envelope x i 0 1 h ≤ ((encoded p).Vstar x i h).toReal :=
  optimal_lower (instance_mp p) (instance_valid p) (weight_rest p) (SafeG p i)
    (fun g hg => safeG_win i g hg) h hs

theorem forced {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    (i : (encoded p).G.Player) (h : (encoded p).G.History) {a : ℕ} (ha : a ≤ 1)
    (hgood : ∀ d, SafeG p i (h ++ [(encoded p).G.join i ((encoded p).G.decodeAct i a) d]))
    (hq : (encoded p).kernel x i 2 h (oppAll _ i (winningOpp i a)) = 1)
    {r n : ℝ} (hrat : Ratios x i h r n) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hn : 0 ≤ n) :
    (x i).prob h ((encoded p).G.decodeAct i (1 - a)) * ((1 / 2 - r) / (1 + r + n)) ≤ 1 / 128 := by
  have hm := instance_mp p
  have hv := instance_valid p
  have ht := weight_rest p
  have hg := gap (x := x) (i := i) hm hv ht h ha (fun d => safeG_value i _ (hgood d))
  rw [reward_eq hm h ha, hq] at hg
  apply wrong_prob hm hv he hx h ha
  refine le_trans ?_ hg
  have hs := post_sum (x := x) hv ht i h
  have hp := (post_dist (x := x) (i := i) hv h).1
  obtain ⟨h0, h1⟩ := hrat
  have hpos : 0 < 1 + r + n := by linarith
  rw [div_le_iff₀ hpos]
  have hge : 1 ≤ (encoded p).posterior x i h 2 * (1 + r + n) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hge (by linarith : (0 : ℝ) ≤ 1 / 2 - r),
    mul_nonneg (by nlinarith : (0 : ℝ) ≤ (encoded p).posterior x i h 2 * (1 - 1 / 2) -
      (encoded p).posterior x i h 0 - (encoded p).posterior x i h 2 * (1 / 2 - r)) hpos.le]

end Analysis

/-! ## Odds along the spine -/

section Spine

variable {p : ℕ → ℕ} {x : Profile (encoded p).G}

theorem player_cases (i : (encoded p).G.Player) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  change i.val < 2 at h
  by_cases e : i.val = 0
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Fin.ext (by change i.val = 1; omega))

theorem prob_le_one (i : (encoded p).G.Player) (h : (encoded p).G.History)
    (a : (encoded p).G.Act i) : (x i).prob h a ≤ 1 := by
  rw [← (x i).sum_one h]
  exact Finset.single_le_sum (fun b _ => (x i).nonneg h b) (Finset.mem_univ _)

theorem ratios_mono {i : (encoded p).G.Player} {h : (encoded p).G.History} {r n r' n' : ℝ}
    (hR : Ratios x i h r n) (hr : r ≤ r') (hn : n ≤ n') : Ratios x i h r' n' := by
  have hp := (post_dist (x := x) (i := i) (instance_valid p) h).1 2
  exact ⟨hR.1.trans (mul_le_mul_of_nonneg_right hr hp),
    hR.2.trans (mul_le_mul_of_nonneg_right hn hp)⟩

theorem upd (i : (encoded p).G.Player) (h : (encoded p).G.History) (z : (encoded p).G.JointAction)
    {r n c₀ c₁ : ℝ} (hR : Ratios x i h r n) (hr : 0 ≤ r) (hn : 0 ≤ n)
    (k0 : (encoded p).kernel x i 0 h ((encoded p).G.opp i z) ≤
      c₀ * (encoded p).kernel x i 2 h ((encoded p).G.opp i z))
    (k1 : (encoded p).kernel x i 1 h ((encoded p).G.opp i z) ≤
      c₁ * (encoded p).kernel x i 2 h ((encoded p).G.opp i z)) :
    Ratios x i (h ++ [z]) (r * c₀) (n * c₁) :=
  ⟨advance (instance_mp p) (instance_valid p) (weight_rest p) i h z 0 hr hR.1 k0,
    advance (instance_mp p) (instance_valid p) (weight_rest p) i h z 1 hn hR.2 k1⟩

theorem opp_row (r c : ℕ) : (encoded p).G.opp 0 (jm _ r c) = oppAll _ 0 c := by
  funext j
  have hj : (j.1 : ℕ) ≠ 0 := fun e => j.2 (Fin.ext e)
  simp [Game.opp, jm, oppAll, hj]

theorem opp_col (r c : ℕ) : (encoded p).G.opp 1 (jm _ r c) = oppAll _ 1 r := by
  funext j
  have hj : (j.1 : ℕ) = 0 := by
    have h1 := j.1.isLt
    change (j.1 : ℕ) < 2 at h1
    have h2 : (j.1 : ℕ) ≠ 1 := fun e => j.2 (Fin.ext e)
    omega
  simp [Game.opp, jm, oppAll, hj]

theorem uA_row {k : ℕ} {r n c : ℝ} (hR : Ratios x 0 (spineA p k) r n) (hr : 0 ≤ r) (hn : 0 ≤ n)
    (hx : (x 1).prob (spineA p k) ((encoded p).G.decodeAct 1 0) ≤ c * (7 / 8)) :
    Ratios x 0 (spineB p k) (r * c) (n * (4 / 7)) := by
  have h0 : (st p (spineA p k)).1 = 0 := by rw [st_A]
  unfold spineB
  apply upd 0 _ _ hR hr hn
  · rw [opp_row, peer (instance_mp p) 0 ⟨1, fun e => absurd (congrArg Fin.val e) (by change (1 : ℕ) ≠ 0; decide)⟩, kA_row0 h0]
    exact hx
  · rw [opp_row, noise (instance_mp p), kA_row0 h0]
    norm_num

theorem uA_col {k : ℕ} {r n : ℝ} (hR : Ratios x 1 (spineA p k) r n) (hr : 0 ≤ r) (hn : 0 ≤ n)
    (c : ℕ) : Ratios x 1 (spineA p k ++ [jm _ 0 c]) (r * 1) (n * (1 / 2)) := by
  have h0 : (st p (spineA p k)).1 = 0 := by rw [st_A]
  apply upd 1 _ _ hR hr hn
  · rw [opp_col, kA_col h0, mul_one]
    exact kernel_le_one _ _ _ _
  · rw [opp_col, noise (instance_mp p), kA_col h0]
    norm_num

theorem uB_row {k : ℕ} {r n : ℝ} (hR : Ratios x 0 (spineB p k) r n) (hr : 0 ≤ r) (hn : 0 ≤ n) :
    Ratios x 0 (spineA p (k + 1)) (r * 1) (n * (1 / 2)) := by
  have h1 : (st p (spineB p k)).1 = 1 := by rw [st_B]
  rw [spineA_succ]
  apply upd 0 _ _ hR hr hn
  · rw [opp_row, kB_row h1, mul_one]
    exact kernel_le_one _ _ _ _
  · rw [opp_row, noise (instance_mp p), kB_row h1]
    norm_num

theorem uB_col {k : ℕ} {r n c : ℝ} (hR : Ratios x 1 (spineB p k) r n) (hr : 0 ≤ r) (hn : 0 ≤ n)
    (hx : (x 0).prob (spineB p k) ((encoded p).G.decodeAct 0 1) ≤ c) :
    Ratios x 1 (spineA p (k + 1)) (r * c) (n * (1 / 2)) := by
  have h1 : (st p (spineB p k)).1 = 1 := by rw [st_B]
  rw [spineA_succ]
  apply upd 1 _ _ hR hr hn
  · rw [opp_col, peer (instance_mp p) 1 ⟨0, fun e => absurd (congrArg Fin.val e) (by change (0 : ℕ) ≠ 1; decide)⟩, kB_col h1, mul_one]
    exact hx
  · rw [opp_col, noise (instance_mp p), kB_col h1]
    norm_num

theorem uE_row {k : ℕ} {r n : ℝ} (hR : Ratios x 0 (spineA p k) r n) (hr : 0 ≤ r) (hn : 0 ≤ n) :
    Ratios x 0 (exitE p k) (r * 8) (n * 4) := by
  have h0 : (st p (spineA p k)).1 = 0 := by rw [st_A]
  unfold exitE
  apply upd 0 _ _ hR hr hn
  · rw [opp_row, kA_row1 h0]
    linarith [kernel_le_one (x := x) (0 : (encoded p).G.Player) 0 (spineA p k) (oppAll _ 0 1)]
  · rw [opp_row, noise (instance_mp p), kA_row1 h0]
    norm_num

theorem forceA {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε) (k : ℕ) {r n : ℝ}
    (hR : Ratios x 1 (spineA p k) r n) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hn : 0 ≤ n) :
    (x 1).prob (spineA p k) ((encoded p).G.decodeAct 1 0) * ((1 / 2 - r) / (1 + r + n)) ≤
      1 / 128 := by
  have hm := instance_mp p
  have := forced he hx 1 (spineA p k) (a := 1) (by decide) ?_ ?_ hR hr0 hr hn
  · simpa using this
  · intro d
    unfold SafeG
    rw [st_snoc, st_A]
    have hv1 : (((encoded p).G.join 1 ((encoded p).G.decodeAct 1 1) d) (1 : Fin 2) : ℕ) = 1 := by
      rw [join_own]
      rfl
    have hne : codeJoint ((encoded p).G.join 1 ((encoded p).G.decodeAct 1 1) d) ≠ jc 0 0 := by
      rw [codeJoint_enc, hv1]
      intro e
      simp [jc_inj] at e
    by_cases hc : codeJoint ((encoded p).G.join 1 ((encoded p).G.decodeAct 1 1) d) = jc 0 1 ∧
        1 ≤ k
    · right
      simp only [step, hc, and_self, ite_true]
      refine ⟨rfl, Fin.ext ?_⟩
      rfl
    · left
      simp only [step, hne, hc, ite_true, ite_false]
      rfl
  · have e : winningOpp (1 : (encoded p).G.Player) 1 = 0 := rfl
    rw [e]
    exact kA_col (by rw [st_A])

theorem forceB {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε) (k : ℕ) {r n : ℝ}
    (hR : Ratios x 0 (spineB p k) r n) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hn : 0 ≤ n) :
    (x 0).prob (spineB p k) ((encoded p).G.decodeAct 0 1) * ((1 / 2 - r) / (1 + r + n)) ≤
      1 / 128 := by
  have := forced he hx 0 (spineB p k) (a := 0) (by decide) ?_ ?_ hR hr0 hr hn
  · simpa using this
  · intro d
    left
    rw [st_snoc, st_B]
    have hv0 : (((encoded p).G.join 0 ((encoded p).G.decodeAct 0 0) d) (0 : Fin 2) : ℕ) = 0 := by
      rw [join_own]
      rfl
    have hne : codeJoint ((encoded p).G.join 0 ((encoded p).G.decodeAct 0 0) d) ≠ jc 1 0 := by
      rw [codeJoint_enc, hv0]
      intro e
      simp [jc_inj] at e
    simp only [step, hne, ite_true, ite_false]
    rfl
  · have e : winningOpp (0 : (encoded p).G.Player) 0 = 0 := rfl
    rw [e]
    exact kB_row (by rw [st_B])

theorem root_ratios (i : (encoded p).G.Player) : Ratios x i [] (1 / 6) (1 / 6) := by
  have hv := instance_valid p
  have hpost (t : ℕ) : (encoded p).posterior x i [] t = ((encoded p).w i t : ℝ) := by
    unfold Instance.posterior Instance.Z Instance.lik
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [(hv.w_sum i).tsum_eq, div_one]
  unfold Ratios
  rw [hpost, hpost, hpost, weight_zero, weight_one, weight_two]
  norm_num

theorem spine_inv {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε) :
    ∀ k, 1 ≤ k → Ratios x 0 (spineA p k) (1 / 96) (1 / 12) ∧
      Ratios x 1 (spineA p k) (1 / 96) (1 / 12) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have r0 : Ratios x 0 (spineA p 0) (1 / 6) (1 / 6) := root_ratios 0
    have r1 : Ratios x 1 (spineA p 0) (1 / 6) (1 / 6) := root_ratios 1
    have fa := forceA he hx 0 r1 (by norm_num) (by norm_num) (by norm_num)
    norm_num at fa
    have b0 := uA_row (c := 1 / 28) r0 (by norm_num) (by norm_num) (by linarith)
    have b1 := uA_col r1 (by norm_num) (by norm_num) 0
    change Ratios x 1 (spineB p 0) _ _ at b1
    have fb := forceB he hx 0 b0 (by norm_num) (by norm_num) (by norm_num)
    norm_num at fb
    have a0 := uB_row b0 (by norm_num) (by norm_num)
    have a1 := uB_col (c := 1 / 16) b1 (by norm_num) (by norm_num) (by linarith)
    exact ⟨ratios_mono a0 (by norm_num) (by norm_num), ratios_mono a1 (by norm_num) (by norm_num)⟩
  | succ k hk ih =>
    obtain ⟨r0, r1⟩ := ih
    have fa := forceA he hx k r1 (by norm_num) (by norm_num) (by norm_num)
    norm_num at fa
    have b0 := uA_row (c := 1) r0 (by norm_num) (by norm_num) (by linarith)
    have b1 := uA_col r1 (by norm_num) (by norm_num) 0
    change Ratios x 1 (spineB p k) _ _ at b1
    have a0 := uB_row b0 (by norm_num) (by norm_num)
    have a1 := uB_col (c := 1) b1 (by norm_num) (by norm_num) (prob_le_one _ _ _)
    exact ⟨ratios_mono a0 (by norm_num) (by norm_num), ratios_mono a1 (by norm_num) (by norm_num)⟩

theorem entry {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε) {k : ℕ} (hk : 1 ≤ k) :
    EntryRatios (encoded p) x (exitE p k) := by
  obtain ⟨r0, r1⟩ := spine_inv he hx k hk
  intro i
  rcases player_cases i with rfl | rfl
  · have e := uE_row r0 (by norm_num) (by norm_num)
    exact ratios_mono e (by norm_num) (by norm_num)
  · have e := uA_col r1 (by norm_num) (by norm_num) 1
    exact ratios_mono e (by norm_num) (by norm_num)

end Spine

/-! ## Every exit carries a relay chain -/

section Chain

variable {p : ℕ → ℕ} {x : Profile (encoded p).G}

theorem chainC_relayer {k u : ℕ} (l : List ℕ) :
    chainC p k u (relayer (encoded p).G u : ℕ) l = relayerC p (decodedWord (k - 1)) u l := by
  unfold chainC
  have hr := relayer_val (instance_mp p) u
  rw [hr, if_neg (by omega)]

theorem eval_fair (i : (encoded p).G.Player) {c : ℕ} (hc : c ≤ 1) :
    ((encoded p).G.decodeTree i fairC).eval x (oppAll _ i c) = 1 / 2 := by
  rw [fairC, eval_coin, eval_leaf p x i (by decide) hc, eval_leaf p x i (by decide) hc, half_val]
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl <;> norm_num

theorem decodeHist_next {k : ℕ} (u : ℕ) :
    (encoded p).G.decodeHist
        (encode ((path (encoded p).G (exitE p k) u).map codeJoint ++ [zc u])) =
      path (encoded p).G (exitE p k) (u + 1) := by
  rw [← code_zAct p u, ← List.map_singleton (f := codeJoint), ← List.map_append]
  exact ((encoded p).G.decodeHist_codeHist _).trans (path_succ _ _).symm

theorem isChain_of {k : ℕ} (hk : 1 ≤ k) {S bb : ℕ}
    (hS : kill p (decodedWord (k - 1)) S = true)
    (hmin : ∀ d < S, kill p (decodedWord (k - 1)) d = false)
    (hb : bit (dead p (decodedWord (k - 1) ++ [false]) S) = bb) :
    IsChain (encoded p) x (exitE p k) S bb := by
  have hm := instance_mp p
  have hbb : bb ≤ 1 := by rw [← hb]; unfold bit; split <;> decide
  have hpath (u : ℕ) : (st p (path (encoded p).G (exitE p k) u)).1 = 2 := by
    rw [st_path p hk]
  have hcls (u : ℕ) : cls ((path (encoded p).G (exitE p k) u).map codeJoint) = (2, k, u) :=
    st_path p hk u
  have hprev (u : ℕ) (hu : u ≤ S) :
      (decide (1 ≤ u) && kill p (decodedWord (k - 1)) (u - 1)) = false := by
    by_cases h1 : 1 ≤ u
    · rw [hmin (u - 1) (by omega)]
      simp
    · simp [h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u _
    exact kWait (st_path p hk u)
  · intro u hu c hc
    rw [kernel_two, treeC_C p (hpath u), hcls, chainC_relayer]
    simp only
    rw [relayerC, if_neg (by rw [hprev u hu.le]; decide), if_neg (by rw [hmin u hu]; decide),
      relayC, eval_coin, eval_fair _ hc, half_val, decode_sampleC, DTree.eval, decodeHist_next]
    unfold waiter
    have hne := action_ne hm ((encoded p).G.decodePlayer (u + 1)) (by decide : 0 ≤ 1)
      (by decide : 1 ≤ 1) (by decide)
    rw [actions hm hne, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
    have v0 : (((encoded p).G.decodeAct ((encoded p).G.decodePlayer (u + 1)) 0 : ℕ)) = 0 := rfl
    have v1 : (((encoded p).G.decodeAct ((encoded p).G.decodePlayer (u + 1)) 1 : ℕ)) = 1 := rfl
    rw [v0, v1]
    simp only [nth_encode, List.getD_cons_zero, List.getD_cons_succ]
    have f0 : flipC u 0 ≤ 1 := by unfold flipC; split <;> omega
    have f1 : flipC u 1 ≤ 1 := by unfold flipC; split <;> omega
    rw [eval_leaf p x _ f0 hc, eval_leaf p x _ f1 hc]
    have hc' : c = 0 ∨ c = 1 := by omega
    by_cases hu2 : u % 2 = 0 <;> rcases hc' with rfl | rfl <;>
      simp [flipC, hu2] <;> ring
  · intro c hc
    rw [kernel_two, treeC_C p (hpath S), hcls, chainC_relayer]
    simp only
    rw [relayerC, if_neg (by rw [hprev S le_rfl]; decide), if_pos hS, hb, lastC, eval_coin,
      eval_fair _ hc, half_val]
    have hf : flipC S bb ≤ 1 := by unfold flipC; split <;> omega
    rw [eval_leaf p x _ hf hc]
    unfold flipC
    ring
  · intro h hpre hoff i
    exact kOff (off_of_below p hk hpre hoff) i

theorem force_row (closed : ∀ s t : List Bool, s <+: t → t ∈ P4.MainHardness.Proof.tree p →
      s ∈ P4.MainHardness.Proof.tree p)
    {ε : ℚ} (hε : 0 ≤ ε) (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {σ : List Bool} {b : Bool} {m : ℕ} (hev : event p σ b m = true) :
    (x 0).prob (exitE p (encode σ + 1)) ((encoded p).G.decodeAct 0 (bit (!b))) ≤ 1 / 8 := by
  obtain ⟨i, _, hd, hnd⟩ := event_spec.mp hev
  have hw : decodedWord (encode σ + 1 - 1) = σ := by simp [decodedWord_encode]
  have hkill : ∃ d, kill p σ d = true := ⟨i, by cases b <;> simp_all [kill]⟩
  classical
  let S := Nat.find hkill
  have hS : kill p σ S = true := Nat.find_spec hkill
  have hmin (d : ℕ) (hdS : d < S) : kill p σ d = false :=
    Bool.eq_false_iff.mpr (Nat.find_min hkill hdS)
  have hSi : S ≤ i := Nat.find_min' hkill (by cases b <;> simp_all [kill])
  have hnot : dead p (σ ++ [b]) S ≠ true := fun h => hnd (dead_mono closed hSi h)
  have hb : bit (dead p (σ ++ [false]) S) = bit b := by
    cases b
    · rw [Bool.eq_false_iff.mpr hnot]
    · have : dead p (σ ++ [false]) S = true := by
        simp only [kill, Bool.or_eq_true] at hS
        rcases hS with h | h
        · exact h
        · exact absurd h hnot
      rw [this]
  have hk : 1 ≤ encode σ + 1 := by omega
  have chain : IsChain (encoded p) x (exitE p (encode σ + 1)) S (bit b) := by
    apply isChain_of hk <;> rw [hw]
    · exact hS
    · exact hmin
    · exact hb
  have hbit : bit b ≤ 1 := by unfold bit; split <;> decide
  have hc := Proof.chainLemma (encoded p) (instance_valid p) (instance_mp p) (weight_zero p)
    (weight_one p) (weight_two p) (weight_rest p) ε hε he x hx (exitE p (encode σ + 1)) S (bit b)
    hbit chain (entry he hx hk) 0 (Nat.zero_le _) |>.1
  have hp0 : path (encoded p).G (exitE p (encode σ + 1)) 0 = exitE p (encode σ + 1) := by
    simp [path]
  rw [hp0] at hc
  have hsum := (x 0).sum_one (exitE p (encode σ + 1))
  change (7 / 8 : ℝ) ≤ (x 0).prob _ ((encoded p).G.decodeAct 0 (bit b)) at hc
  have hsum2 : ∑ a : Fin 2, (x 0).prob (exitE p (encode σ + 1)) a = 1 := hsum
  rw [Fin.sum_univ_two] at hsum2
  cases b
  · change (7 / 8 : ℝ) ≤ (x 0).prob _ 0 at hc
    change (x 0).prob _ 1 ≤ 1 / 8
    linarith
  · change (7 / 8 : ℝ) ≤ (x 0).prob _ 1 at hc
    change (x 0).prob _ 0 ≤ 1 / 8
    linarith

end Chain

/-! ## Membership in `D 1` -/

section Member

variable {p : ℕ → ℕ}

def Shallow (h : (encoded p).G.History) {i : (encoded p).G.Player}
    (T : DTree (encoded p).G i) : Prop :=
  T.Local 1 h ∧ T.sampleDepth ≤ 1

theorem shallow_leafC (i : (encoded p).G.Player) (h : (encoded p).G.History) (c : ℕ) :
    Shallow h ((encoded p).G.decodeTree i (leafC c)) := by
  rw [decode_leafC]
  exact ⟨trivial, Nat.zero_le _⟩

theorem shallow_coinC (i : (encoded p).G.Player) (h : (encoded p).G.History) (q lo hi : ℕ)
    (h1 : Shallow h ((encoded p).G.decodeTree i lo))
    (h2 : Shallow h ((encoded p).G.decodeTree i hi)) :
    Shallow h ((encoded p).G.decodeTree i (coinC q lo hi)) := by
  rw [decode_coinC]
  exact ⟨⟨h1.1, h2.1⟩, max_le h1.2 h2.2⟩

theorem shallow_fair (i : (encoded p).G.Player) (h : (encoded p).G.History) :
    Shallow h ((encoded p).G.decodeTree i fairC) :=
  shallow_coinC i h _ _ _ (shallow_leafC i h 0) (shallow_leafC i h 1)

theorem shallow_relayC (i : (encoded p).G.Player) (h : (encoded p).G.History) (u : ℕ) :
    Shallow h ((encoded p).G.decodeTree i (relayC u (h.map codeJoint))) := by
  apply shallow_coinC i h _ _ _ (shallow_fair i h)
  rw [decode_sampleC]
  have hg : (encoded p).G.decodeHist (encode (h.map codeJoint ++ [zc u])) =
      h ++ [(encoded p).G.decodeJoint (zc u)] := by
    simp [Game.decodeHist, listOf, Function.comp_def, Game.decodeJoint_codeJoint]
  have kid (a : (encoded p).G.Act ((encoded p).G.decodePlayer (u + 1))) :
      Shallow h ((encoded p).G.decodeTree i
        (nth (encode [leafC (flipC u 0), leafC (flipC u 1)]) a)) := by
    have ha := a.isLt
    change (a : ℕ) < 2 at ha
    have e : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega
    rcases e with e | e <;> rw [e] <;> simp only [nth_encode, List.getD_cons_zero,
      List.getD_cons_succ] <;> exact shallow_leafC i h _
  refine ⟨⟨Or.inr ⟨?_, ?_⟩, fun a => (kid a).1⟩, ?_⟩
  · rw [hg]
    exact List.prefix_append _ _
  · rw [hg]
    simp
  · change 1 + Finset.univ.sup (fun a : (encoded p).G.Act ((encoded p).G.decodePlayer (u + 1)) =>
        ((encoded p).G.decodeTree i
          (nth (encode [leafC (flipC u 0), leafC (flipC u 1)]) a)).sampleDepth) ≤ 1
    have h0 : Finset.univ.sup (fun a : (encoded p).G.Act ((encoded p).G.decodePlayer (u + 1)) =>
        ((encoded p).G.decodeTree i
          (nth (encode [leafC (flipC u 0), leafC (flipC u 1)]) a)).sampleDepth) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro a _
      have ha := a.isLt
      change (a : ℕ) < 2 at ha
      have e : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega
      rcases e with e | e <;> rw [e] <;> simp only [nth_encode, List.getD_cons_zero,
        List.getD_cons_succ, decode_leafC] <;> rfl
    rw [h0]

theorem tree_shallow (i : (encoded p).G.Player) (h : (encoded p).G.History) :
    Shallow h ((encoded p).tree i 0 h) := by
  rw [tree_eq]
  unfold treeC
  split_ifs
  · exact shallow_coinC i h _ _ _ (shallow_leafC i h 0) (shallow_leafC i h 1)
  · exact shallow_leafC i h 0
  · exact shallow_leafC i h 0
  · exact shallow_leafC i h 1
  · unfold chainC relayerC
    split_ifs
    · exact shallow_leafC i h _
    · exact shallow_leafC i h 0
    · exact shallow_coinC i h _ _ _ (shallow_fair i h) (shallow_leafC i h _)
    · exact shallow_relayC i h _
  · exact shallow_leafC i h 0

theorem encoder_dom (p : ℕ → ℕ) : encoder p ∈ D 1 := by
  change (decodeInstance (encoder p)).InD 1 (1 / 2)
  rw [decode_encoder]
  exact ⟨instance_valid p, instance_mp p, weight_zero p, weight_one p, weight_two p,
    weight_rest p, fun i h => (tree_shallow i h).1,
    fun i h => (tree_shallow i h).2.trans (by norm_num)⟩

end Member

/-! ## The encoder is computable -/

section Compute

open P4.MainHardness.Proof (OnLists onListsChild entryHist primEntryHist)

theorem primJc : Primrec₂ jc :=
  (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).to₂

theorem primZc : Primrec zc :=
  primJc.comp (Primrec.const 0) (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))

theorem primStep : Primrec₂ step := by
  have s1 : Primrec (fun a : St × ℕ => a.1.1) := Primrec.fst.comp Primrec.fst
  have sk : Primrec (fun a : St × ℕ => a.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have su : Primrec (fun a : St × ℕ => a.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have c : Primrec (fun a : St × ℕ => a.2) := Primrec.snd
  have tup (t : ℕ) {f g : St × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun a => ((t, f a, g a) : St)) := (Primrec.const t).pair (hf.pair hg)
  have off : Primrec (fun _ : St × ℕ => offSt) := Primrec.const _
  have h := Primrec.ite (Primrec.eq.comp s1 (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp c (Primrec.const (jc 0 0))) (tup 1 sk (Primrec.const 0))
      (Primrec.ite (PrimrecPred.and (Primrec.eq.comp c (Primrec.const (jc 0 1)))
        (Primrec.nat_le.comp (Primrec.const 1) sk)) (tup 2 sk (Primrec.const 0)) off))
    (Primrec.ite (Primrec.eq.comp s1 (Primrec.const 1))
      (Primrec.ite (Primrec.eq.comp c (Primrec.const (jc 1 0)))
        (tup 0 (Primrec.succ.comp sk) (Primrec.const 0)) off)
      (Primrec.ite (Primrec.eq.comp s1 (Primrec.const 2))
        (Primrec.ite (Primrec.eq.comp c (primZc.comp su)) (tup 2 sk (Primrec.succ.comp su)) off)
        off))
  exact h.to₂

theorem primCls : Primrec cls :=
  (Primrec.list_foldl Primrec.id (Primrec.const ((0, 0, 0) : St))
    (primStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    (fun _ => rfl)

theorem primLeafC : Primrec leafC :=
  Primrec.nat_mul.comp (Primrec.const 3) (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id
    (Primrec.list_cons.comp Primrec.id (Primrec.const []))))

theorem primBranch (t : ℕ) : Primrec (fun a : ℕ × ℕ × ℕ => branchCode t a.1 a.2.1 a.2.2) := by
  have h : Primrec (fun a : ℕ × ℕ × ℕ => 3 * encode [a.1, a.2.1, a.2.2] + t) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3)
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))))
      (Primrec.const t)
  exact h.of_eq (fun _ => rfl)

theorem primFlip : Primrec₂ flipC :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
    (Primrec.const 0)) Primrec.snd (Primrec.nat_sub.comp (Primrec.const 1) Primrec.snd)).to₂

theorem primLastC : Primrec₂ lastC :=
  ((primBranch 1).comp ((Primrec.const halfC).pair ((Primrec.const fairC).pair
    (primLeafC.comp primFlip)))).to₂

theorem primRelayC : Primrec₂ relayC := by
  have kids : Primrec (fun u : ℕ => encode [leafC (flipC u 0), leafC (flipC u 1)]) :=
    Primrec.encode.comp (Primrec.list_cons.comp (primLeafC.comp (primFlip.comp Primrec.id
      (Primrec.const 0))) (Primrec.list_cons.comp (primLeafC.comp (primFlip.comp Primrec.id
        (Primrec.const 1))) (Primrec.const [])))
  have smp : Primrec (fun a : ℕ × List ℕ =>
      sampleC (a.1 + 1) (encode (a.2 ++ [zc a.1])) (encode [leafC (flipC a.1 0),
        leafC (flipC a.1 1)])) :=
    (primBranch 2).comp ((Primrec.succ.comp Primrec.fst).pair ((Primrec.encode.comp
      (Primrec.list_concat.comp Primrec.snd (primZc.comp Primrec.fst))).pair
        (kids.comp Primrec.fst)))
  exact ((primBranch 1).comp ((Primrec.const halfC).pair ((Primrec.const fairC).pair smp))).to₂

theorem onListsKill : OnLists (fun p (a : List Bool × ℕ) => kill p a.1 a.2) :=
  P4.MainHardness.Proof.OnLists.map₂ Primrec.or (onListsChild false) (onListsChild true)

theorem onListsT1 : OnLists (fun p (a : List Bool × ℕ × List ℕ) =>
    decide (1 ≤ a.2.1) && kill p a.1 (a.2.1 - 1)) :=
  P4.MainHardness.Proof.OnLists.map₂ Primrec.and
    (P4.MainHardness.Proof.OnLists.pure
      (Primrec.nat_le.comp (Primrec.const 1) (Primrec.fst.comp Primrec.snd)).decide)
    (P4.MainHardness.Proof.OnLists.comp onListsKill (P4.MainHardness.Proof.OnLists.pure
      (Primrec.fst.pair (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.const 1)))))

theorem onListsT2 : OnLists (fun p (a : List Bool × ℕ × List ℕ) => kill p a.1 a.2.1) :=
  P4.MainHardness.Proof.OnLists.comp onListsKill (P4.MainHardness.Proof.OnLists.pure
    (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))

theorem onListsY2 : OnLists (fun p (a : List Bool × ℕ × List ℕ) =>
    lastC a.2.1 (bit (dead p (a.1 ++ [false]) a.2.1))) :=
  P4.MainHardness.Proof.OnLists.map₂ primLastC
    (P4.MainHardness.Proof.OnLists.pure (Primrec.fst.comp Primrec.snd))
    (P4.MainHardness.Proof.OnLists.map primBit
      (P4.MainHardness.Proof.OnLists.comp (onListsChild false)
        (P4.MainHardness.Proof.OnLists.pure (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))))

theorem onListsNo : OnLists (fun _ (a : List Bool × ℕ × List ℕ) => relayC a.2.1 a.2.2) :=
  P4.MainHardness.Proof.OnLists.pure
    (primRelayC.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem onListsRelayer :
    OnLists (fun p (a : List Bool × ℕ × List ℕ) => relayerC p a.1 a.2.1 a.2.2) := by
  have h := Primrec.cond onListsT1 (Primrec.const (leafC 0)) (Primrec.cond onListsT2 onListsY2
    onListsNo)
  unfold OnLists
  refine h.of_eq (fun a => ?_)
  unfold relayerC
  beta_reduce
  generalize (decide (1 ≤ a.2.2.1) && kill (fun i => a.1.getD i 0) a.2.1 (a.2.2.1 - 1)) = c1
  generalize kill (fun i => a.1.getD i 0) a.2.1 a.2.2.1 = c2
  cases c1 <;> cases c2 <;> rfl

theorem onListsChain :
    OnLists (fun p (a : ℕ × ℕ × ℕ × List ℕ) => chainC p a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hr := P4.MainHardness.Proof.OnLists.comp onListsRelayer
    (P4.MainHardness.Proof.OnLists.pure
      (f := fun (a : ℕ × ℕ × ℕ × List ℕ) => (decodedWord (a.1 - 1), a.2.1, a.2.2.2))
      ((primDecodedWord.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))).pair
        ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  unfold OnLists at hr ⊢
  have hc : PrimrecPred (fun b : List ℕ × (ℕ × ℕ × ℕ × List ℕ) =>
      b.2.2.2.1 = (b.2.2.1 + 1) % 2) :=
    Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mod.comp (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const 2))
  have hl : Primrec (fun b : List ℕ × (ℕ × ℕ × ℕ × List ℕ) => leafC (b.2.2.1 % 2)) :=
    primLeafC.comp (Primrec.nat_mod.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const 2))
  exact (Primrec.ite hc hl hr).of_eq (fun _ => rfl)

theorem onListsTree : OnLists (fun p (a : ℕ × List ℕ) => treeC p a.1 a.2) := by
  have hcl : Primrec (fun b : List ℕ × (ℕ × List ℕ) => cls b.2.2) :=
    primCls.comp (Primrec.snd.comp Primrec.snd)
  have hch := P4.MainHardness.Proof.OnLists.comp onListsChain
    (P4.MainHardness.Proof.OnLists.pure
      (f := fun (a : ℕ × List ℕ) => ((cls a.2).2.1, (cls a.2).2.2, a.1, a.2))
      ((Primrec.fst.comp (Primrec.snd.comp (primCls.comp Primrec.snd))).pair
        ((Primrec.snd.comp (Primrec.snd.comp (primCls.comp Primrec.snd))).pair
          (Primrec.fst.pair Primrec.snd))))
  unfold OnLists at hch ⊢
  have tag (t : ℕ) : PrimrecPred (fun b : List ℕ × (ℕ × List ℕ) => (cls b.2.2).1 = t) :=
    Primrec.eq.comp (Primrec.fst.comp hcl) (Primrec.const t)
  have i0 : PrimrecPred (fun b : List ℕ × (ℕ × List ℕ) => b.2.1 = 0) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)
  have k (c : ℕ) : Primrec (fun _ : List ℕ × (ℕ × List ℕ) => c) := Primrec.const c
  exact (Primrec.ite (tag 0) (Primrec.ite i0 (k _) (k _))
    (Primrec.ite (tag 1) (Primrec.ite i0 (k _) (k _))
      (Primrec.ite (tag 2) hch (k _)))).of_eq (fun _ => rfl)

theorem onListsEncoder : OnLists encoder := by
  let field := Primrec.fst.comp Primrec.unpair
  let second := Primrec.snd.comp Primrec.unpair
  have test (f : ℕ) : OnLists (fun _ (n : ℕ) => decide (n.unpair.1 = f)) :=
    P4.MainHardness.Proof.OnLists.pure (Primrec.eq.comp field (Primrec.const f)).decide
  have treeTest : OnLists (fun _ (n : ℕ) => decide (n.unpair.2.unpair.2.unpair.1 = 0)) :=
    P4.MainHardness.Proof.OnLists.pure
      (Primrec.eq.comp (field.comp (second.comp second)) (Primrec.const 0)).decide
  have hzero : OnLists (fun _ (_ : ℕ) => (0 : ℕ)) :=
    P4.MainHardness.Proof.OnLists.pure (Primrec.const 0)
  have pay : OnLists (fun _ (n : ℕ) => payoffCode n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
    P4.MainHardness.Proof.OnLists.pure (primPayoff.comp (field.comp second) (second.comp second))
  have w : OnLists (fun _ (n : ℕ) => weightCode n.unpair.2.unpair.2) :=
    P4.MainHardness.Proof.OnLists.pure (primWeight.comp (second.comp second))
  have tr : OnLists (fun p (n : ℕ) => treeC p n.unpair.2.unpair.1 (entryHist n)) :=
    P4.MainHardness.Proof.OnLists.comp onListsTree
      (P4.MainHardness.Proof.OnLists.pure ((field.comp second).pair primEntryHist))
  have r := P4.MainHardness.Proof.OnLists.choose treeTest tr hzero
  have out := P4.MainHardness.Proof.OnLists.choose (test 2) pay
    (P4.MainHardness.Proof.OnLists.choose (test 3)
      (P4.MainHardness.Proof.OnLists.pure (Primrec.const (Nat.pair 1 0)))
      (P4.MainHardness.Proof.OnLists.choose (test 4) w
        (P4.MainHardness.Proof.OnLists.choose (test 5)
          (P4.MainHardness.Proof.OnLists.pure (Primrec.const 3))
          (P4.MainHardness.Proof.OnLists.choose (test 6) r hzero))))
  unfold OnLists at out ⊢
  refine out.of_eq ?_
  rintro ⟨l, n⟩
  generalize he : n.unpair = a
  obtain ⟨f, v⟩ := a
  rcases f with _ | _ | _ | _ | _ | _ | _ | f <;> simp [encoder, he, entryHist]

def encodeBound (n : ℕ) : ℕ :=
  wordBound ((decodedWord ((cls (entryHist n)).2.1 - 1)).length + 1 + (cls (entryHist n)).2.2)

theorem primEncodeBound : Primrec encodeBound := by
  have hc : Primrec (fun n => cls (entryHist n)) := primCls.comp primEntryHist
  exact primWordBound.comp (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.list_length.comp
    (primDecodedWord.comp (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp hc))
      (Primrec.const 1))))) (Primrec.snd.comp (Primrec.snd.comp hc)))

theorem relayerC_agree {p q : ℕ → ℕ} {σ : List Bool} {u : ℕ} (l : List ℕ)
    (h : ∀ j < wordBound (σ.length + 1 + u), p j = q j) :
    relayerC p σ u l = relayerC q σ u l := by
  have hd (c : Bool) (d : ℕ) (hd : d ≤ u) : dead p (σ ++ [c]) d = dead q (σ ++ [c]) d :=
    dead_agree (by simp; omega) h
  have hk (d : ℕ) (hdu : d ≤ u) : kill p σ d = kill q σ d := by
    unfold kill
    rw [hd false d hdu, hd true d hdu]
  unfold relayerC
  rw [hk u le_rfl, hk (u - 1) (Nat.sub_le u 1), hd false u le_rfl]

theorem encoder_agree {p q : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < encodeBound n, p j = q j) : encoder p n = encoder q n := by
  unfold encoder
  generalize he : n.unpair = a at h ⊢
  obtain ⟨f, v⟩ := a
  rcases f with _ | _ | _ | _ | _ | _ | _ | f <;> try rfl
  have hl : entryHist n = listOf v.unpair.2.unpair.2 := by simp [entryHist, he]
  change (if v.unpair.2.unpair.1 = 0 then treeC p v.unpair.1 (listOf v.unpair.2.unpair.2)
      else 0) = (if v.unpair.2.unpair.1 = 0 then treeC q v.unpair.1 (listOf v.unpair.2.unpair.2)
      else 0)
  rw [← hl]
  have ht : treeC p v.unpair.1 (entryHist n) = treeC q v.unpair.1 (entryHist n) := by
    unfold treeC chainC
    rw [relayerC_agree _ h]
  rw [ht]

end Compute

/-! ## The decoder -/

section Decode

def spineCodes : ℕ → List ℕ := Nat.rec [] (fun _ l => l ++ [jc 0 0, jc 1 0])

theorem spineCodes_eq (p : ℕ → ℕ) (k : ℕ) : (spineA p k).map codeJoint = spineCodes k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((spineA p k) ++ [jm _ 0 0, jm _ 1 0]).map codeJoint = spineCodes k ++ [jc 0 0, jc 1 0]
    rw [List.map_append, ih]
    simp [code_jm p (by decide : (0 : ℕ) ≤ 1) (by decide : (0 : ℕ) ≤ 1),
      code_jm p (by decide : (1 : ℕ) ≤ 1) (by decide : (0 : ℕ) ≤ 1)]

def exitCode (k : ℕ) : ℕ := encode (spineCodes k ++ [jc 0 1])

theorem codeHist_exit (p : ℕ → ℕ) (k : ℕ) : codeHist (exitE p k) = exitCode k := by
  unfold codeHist exitE exitCode
  rw [List.map_append, spineCodes_eq]
  simp [code_jm p (by decide : (0 : ℕ) ≤ 1) (by decide : (1 : ℕ) ≤ 1)]

def sampleIndex (s : List Bool) : ℕ :=
  Nat.pair 0 (Nat.pair (exitCode (encode s + 1)) (Nat.pair 1 3))

theorem sampleIndex_query (p : ℕ → ℕ) (s : List Bool) :
    sampleIndex s = queryCode (G := (encoded p).G) (0 : Fin 2) (exitE p (encode s + 1))
      (1 : Fin 2) 3 := by
  simp [sampleIndex, queryCode, codeHist_exit]

def nextBit (r : ℕ → ℕ) (s : List Bool) : Bool := roundBit (r (sampleIndex s))

theorem nextBit_forced {p r : ℕ → ℕ} {x : Profile (encoded p).G}
    (hr : NamesProfile (encoded p).G r x) {s : List Bool} {b : Bool}
    (h : (x 0).prob (exitE p (encode s + 1)) ((encoded p).G.decodeAct 0 (bit (!b))) ≤ 1 / 8) :
    nextBit r s = b := by
  have herr := hr (0 : Fin 2) (exitE p (encode s + 1)) (1 : Fin 2) 3
  rw [← sampleIndex_query p s] at herr
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  have hspec := roundBit_spec (r (sampleIndex s))
  have hsum := (x 0).sum_one (exitE p (encode s + 1))
  have hsum2 : ∑ a : Fin 2, (x 0).prob (exitE p (encode s + 1)) a = 1 := hsum
  rw [Fin.sum_univ_two] at hsum2
  cases b with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have hhalf : (1 / 2 : ℝ) ≤ ((ratOfNat (r (sampleIndex s)) : ℚ) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hspec.mp ht)
    change (x 0).prob (exitE p (encode s + 1)) (1 : Fin 2) ≤ 1 / 8 at h
    norm_num at hu
    linarith
  | true =>
    apply hspec.mpr
    change (x 0).prob (exitE p (encode s + 1)) (0 : Fin 2) ≤ 1 / 8 at h
    have hhalf : (1 / 2 : ℝ) ≤ ((ratOfNat (r (sampleIndex s)) : ℚ) : ℝ) := by
      norm_num at hl
      linarith
    apply (Rat.cast_le (K := ℝ)).mp
    simpa using hhalf

def stem (r : ℕ → ℕ) : ℕ → List Bool :=
  Nat.rec [] (fun _ s => s ++ [nextBit r s])

def pathBits (r : ℕ → ℕ) (n : ℕ) : Bool := nextBit r (stem r n)

theorem stem_eq (r : ℕ → ℕ) (n : ℕ) :
    stem r n = List.ofFn (fun i : Fin n => pathBits r i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change stem r n ++ [pathBits r n] = _
    rw [List.ofFn_succ']
    change stem r n ++ [pathBits r n] = (List.ofFn (fun i : Fin n => pathBits r i)).concat
      (pathBits r n)
    rw [← ih, List.concat_eq_append]

theorem path_sol {p r : ℕ → ℕ} {ε : ℚ} (hε : 0 ≤ ε) (he : ε ≤ eTol)
    (hdom : P4.MainHardness.Proof.tree p ∈ WKLmv.dom) {x : Profile (encoded p).G}
    (hx : x ∈ (encoded p).Sol ε) (hr : NamesProfile (encoded p).G r x) :
    (fun n => bit (pathBits r n)) ∈ WKL.sol p := by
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
      have hb := nextBit_forced hr (force_row hdom.1 hε he hx hev)
      change b = !b at hb
      cases hb' : b <;> simp [hb'] at hb
  refine ⟨P4.MainHardness.Proof.tree p, pathBits r, rfl, hdom, fun _ => rfl, fun n => ?_⟩
  rw [← stem_eq]
  exact extendible_mem (extend n)

theorem primSpineCodes : Primrec spineCodes :=
  (Primrec.nat_rec₁ ([] : List ℕ)
    (Primrec.list_append.comp Primrec.snd (Primrec.const [jc 0 0, jc 1 0])).to₂).of_eq
    (fun _ => rfl)

theorem primSampleIndex : Primrec sampleIndex := by
  have he : Primrec exitCode :=
    Primrec.encode.comp (Primrec.list_append.comp primSpineCodes (Primrec.const [jc 0 1]))
  exact Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp
    (he.comp (Primrec.succ.comp Primrec.encode)) (Primrec.const (Nat.pair 1 3)))

def decoder (g : ℕ → ℕ) (n : ℕ) : ℕ := bit (pathBits (P4.MainHardness.Proof.oddPart g) n)

open P4.OracleCodes.Proof (eval_comp eval_pair eval_zero eval_left eval_right
  eval_oracle eval_prec_zero eval_prec_succ)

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
      read.eval g (encode s) =
        Part.some (P4.MainHardness.Proof.oddPart g (sampleIndex s)) := by
    rw [eval_comp, hindex, Part.bind_some, eval_oracle]
    simp [index, P4.MainHardness.Proof.oddPart, decodedWord_encode]
  have hp (k : ℕ) :
      prefixCode.eval g (Nat.pair 0 k) =
        Part.some (encode (stem (P4.MainHardness.Proof.oddPart g) k)) := by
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

theorem uniform_encoder : HUniformEncoderStatement := by
  obtain ⟨H, hH⟩ := P4.MainHardness.Proof.realizes_of_bound onListsEncoder primEncodeBound
    encoder_agree
  obtain ⟨K, hK⟩ := realizes_decoder
  refine ⟨H, K, fun ε hε he p hp => ?_⟩
  obtain ⟨T, hT, hd⟩ := hp
  change T = P4.MainHardness.Proof.tree p at hT
  subst T
  refine ⟨encoder p, hH p, encoder_dom p,
    P4.Existence.Proof.named_total _ (Dδ_subset_MAIN 1 _) ε hε _ (encoder_dom p), ?_⟩
  intro r hr
  change ∃ x ∈ (decodeInstance (encoder p)).Sol ε,
    NamesProfile (decodeInstance (encoder p)).G r x at hr
  rw [decode_encoder] at hr
  obtain ⟨x, hx, hr⟩ := hr
  refine ⟨decoder (pairStream p r), hK _, ?_⟩
  have hodd : P4.MainHardness.Proof.oddPart (pairStream p r) = r := by
    funext j
    simp [P4.MainHardness.Proof.oddPart, pairStream, show (2 * j + 1) / 2 = j by omega]
  change (fun n => bit (pathBits (P4.MainHardness.Proof.oddPart (pairStream p r)) n)) ∈
    WKL.sol p
  rw [hodd]
  exact path_sol hε he hd hx hr

end Decode

end Proof.Enc

namespace Proof

/-- H.2 ⇒ H.1: specialise the uniform encoder to `ε = eTol`. -/
theorem reduction_of_uniform (h : HUniformEncoderStatement) : HReductionStatement := by
  obtain ⟨H, K, hHK⟩ := h
  exact ⟨H, K, hHK eTol (by norm_num [eTol]) le_rfl⟩

/-- Outline Step 5: every conjunct of `HRelayStatement` follows from H.2 and Library theorems. -/
theorem relay_of_uniform (h1 : HUniformEncoderStatement) : HRelayStatement := by
  have he : (0 : ℚ) ≤ eTol := by norm_num [eTol]
  have h2 : HReductionStatement := reduction_of_uniform h1
  have hK := P4.WKLNotComputable.main_result
  have hU := P4.TreeReduction.main_result
  have hW := P4.WeihrauchPreorder.main_result
  -- hardness transfer (KLEENE): B.1e.1 and H.4
  have htr := hK.2.2.1 _ h2
  -- subdomain upper bound (UTREE): Sol_ε on D 1 ≤W WKL
  have hup : SolProblem (D 1) eTol ≤W WKL :=
    hU.2.2.2.2.2.1 (D 1) (Dδ_subset_MAIN 1 _) eTol he le_rfl
  have hup0 : SolProblem (D 1) 0 ≤W WKL :=
    hU.2.2.2.2.2.1 (D 1) (Dδ_subset_MAIN 1 _) 0 le_rfl he
  -- monotonicity (KLEENE): Sol_e ≤W Sol_0 on D 1
  have hmono : SolProblem (D 1) eTol ≤W SolProblem (D 1) 0 :=
    hK.2.2.2.2.1 _ _ 0 eTol (fun _ h => h) (Dδ_subset_MAIN 1 _) le_rfl he
  -- transitivity (WEIH): Sol_0 ≤W WKL ≤W Sol_e
  exact ⟨h1, h2, htr.2.2, htr.1, ⟨hup, h2⟩, hmono, hW.1.2 _ _ _ hup0 h2⟩

end Proof

theorem main_result : HRelayStatement :=
  Proof.relay_of_uniform Proof.Enc.uniform_encoder

end P4.RobustD1Relay
