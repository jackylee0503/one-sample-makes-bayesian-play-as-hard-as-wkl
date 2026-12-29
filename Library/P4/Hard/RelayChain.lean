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


namespace P4.RelayChain

/-!
# RelayChain — the one-sample relay chain: every `ε`-solution relays the bit, for every length
(core lemma of ledger rows H.1/H.2; Lean form of the decoding margin of H.3 and of the
"every solution" clause X.H.3d for the chain gadget)

Matching pennies, `δ = 1/2`, prior `(1/8, 1/8, 3/4)` (peer, noise, tree).  A *chain* of length `S`
carrying the bit `b` hangs below a history `g0`.  Its path is `g0 = h_0, h_1, …`, where
`h_{u+1} = h_u ++ [z_u]`, `z_u = (row 0, column u mod 2)`.  At step `u` the *relayer* is the row
player for even `u` and the column player for odd `u`; the other player is the *waiter*.

* (wait)  At `h_u`, `u ≤ S + 1`, the waiter's tree predicts the relayer's path action with
  probability `1`.
* (relay) At `h_u`, `u < S`, the relayer's tree outputs a fair coin with probability `1/2` and
  otherwise ONE fresh sample of the next relayer's policy at the child `h_{u+1}` (a LOCAL-1 query),
  read so that the current relayer wins with the action the next relayer is sampled to play.
* (last)  At `h_S` the sample is replaced by the constant that makes the relayer win with `b`.
* (off)   At every history below `g0` that is not on the path, both trees predict "the opponent
  plays 0" with probability `1`.

The hypotheses are stated semantically, as equations for the tree kernel `K_{i,2}^x` of the
solution `x` at the histories concerned, so that the lemma applies to any syntactic realisation
of the gadget and to a chain embedded anywhere in a larger instance.  `EntryRatios` bounds the
posterior odds at the entrance: peer : tree ≤ 1/12 and noise : tree ≤ 1/3, for both players.

Conclusion, for every rational `ε ∈ [0, 1/128]` and every `x ∈ Sol_ε`: at every step `u ≤ S` the
relayer plays `b` with probability `≥ 7/8` and the waiter plays its path action with probability
`≤ 1/16`.  In particular the entrance coordinate `x_row(b | g0)` is `≥ 7/8`, whatever `S` is.

Source of the proposed proof: `p4/inbox/H1_one_sample_relay.md` §2–§5 in the `α = 1/2` form of
`p4/inbox/H5_branching_proof.md` §4 (both supplied from outside the run by the sponsor; proposals,
not audited).  Three earlier relay designs were refuted, so the
truth value is open: `Negation.lean` asks for a counter-solution.
-/

open P4

namespace P4.Relay

/-- The relayer at chain step `u`: the row player (player `0`) at even `u`, the column player
(player `1`) at odd `u` (through the total decoder; in a two-player game this is `u mod 2`). -/
def relayer (G : Game) (u : ℕ) : G.Player := G.decodePlayer u

/-- The waiter at chain step `u`: the other player. -/
def waiter (G : Game) (u : ℕ) : G.Player := G.decodePlayer (u + 1)

/-- The opponents' joint action of `i` in which every opponent plays action `n`. -/
def oppAll (G : Game) (i : G.Player) (n : ℕ) : G.OppAction i := fun j => G.decodeAct j.1 n

/-- The path joint action at step `u`: the row player plays `0`, the column player `u mod 2`.
(So the relayer's path action is `u mod 2` and the waiter's path action is `0`.) -/
def zAct (G : Game) (u : ℕ) : G.JointAction :=
  fun j => G.decodeAct j (if (j : ℕ) = 0 then 0 else u % 2)

/-- The path history `h_u = g0 ++ [z_0, …, z_{u-1}]`. -/
def path (G : Game) (g0 : G.History) (u : ℕ) : G.History := g0 ++ (List.range u).map (zAct G)

/-- `x` sees a relay chain of length `S` carrying the bit `b` below `g0` (kernel index `2` is the
single tree type of the slice). -/
structure IsChain (I : Instance) (x : Profile I.G) (g0 : I.G.History) (S b : ℕ) : Prop where
  /-- the waiter's tree predicts the relayer's path action `u mod 2` with certainty -/
  wait : ∀ u, u ≤ S + 1 →
    I.kernel x (waiter I.G u) 2 (path I.G g0 u) (oppAll I.G (waiter I.G u) (u % 2)) = 1
  /-- before the end: fair coin with probability `1/2`, otherwise one sample of the next relayer
  at the child; the row relayer copies the sample, the column relayer flips it -/
  relay : ∀ u, u < S → ∀ c, c ≤ 1 →
    I.kernel x (relayer I.G u) 2 (path I.G g0 u) (oppAll I.G (relayer I.G u) c)
      = 1 / 4 + 1 / 2 *
          (x (waiter I.G u)).prob (path I.G g0 (u + 1))
            (I.G.decodeAct (waiter I.G u) (if u % 2 = 0 then c else 1 - c))
  /-- at the end: fair coin with probability `1/2`, otherwise the constant against which the
  relayer wins with `b` (the row relayer is told "column plays `b`", the column relayer "row plays
  `1 - b`") -/
  last : ∀ c, c ≤ 1 →
    I.kernel x (relayer I.G S) 2 (path I.G g0 S) (oppAll I.G (relayer I.G S) c)
      = 1 / 4 + 1 / 2 * (if c = (if S % 2 = 0 then b else 1 - b) then 1 else 0)
  /-- off the path, below `g0`: both trees predict "the opponent plays 0" with certainty -/
  off : ∀ h : I.G.History, g0 <+: h → (∀ u, h ≠ path I.G g0 u) →
    ∀ i : I.G.Player, I.kernel x i 2 h (oppAll I.G i 0) = 1

/-- Posterior odds at the entrance: peer : tree ≤ 1/12 and noise : tree ≤ 1/3, for every player. -/
def EntryRatios (I : Instance) (x : Profile I.G) (g0 : I.G.History) : Prop :=
  ∀ i : I.G.Player,
    I.posterior x i g0 0 ≤ 1 / 12 * I.posterior x i g0 2 ∧
    I.posterior x i g0 1 ≤ 1 / 3 * I.posterior x i g0 2

end P4.Relay

open P4.Relay

/-- The relay-chain lemma: in every `ε`-solution, `0 ≤ ε ≤ 1/128`, of a matching-pennies instance
with `δ = 1/2` and prior `(1/8, 1/8, 3/4)`, along a chain of any length `S` carrying the bit
`b ∈ {0,1}` and entered with the posterior odds of `EntryRatios`, every relayer plays `b` with
probability at least `7/8` and every waiter plays its path action `0` with probability at most
`1/16`. -/
def ChainStatement : Prop :=
  ∀ (I : Instance), I.Valid → I.G.IsMatchingPennies (1 / 2) →
    (∀ i, I.w i 0 = 1 / 8) → (∀ i, I.w i 1 = 1 / 8) → (∀ i, I.w i 2 = 3 / 4) →
    (∀ i t, I.w i (t + 3) = 0) →
    ∀ (ε : ℚ), 0 ≤ ε → ε ≤ eTol → ∀ x ∈ I.Sol ε,
      ∀ (g0 : I.G.History) (S b : ℕ), b ≤ 1 → IsChain I x g0 S b → EntryRatios I x g0 →
        ∀ u, u ≤ S →
          (7 / 8 : ℝ) ≤ (x (relayer I.G u)).prob (path I.G g0 u) (I.G.decodeAct (relayer I.G u) b) ∧
          (x (waiter I.G u)).prob (path I.G g0 u) (I.G.decodeAct (waiter I.G u) 0) ≤ 1 / 16

namespace Proof

open scoped BigOperators Topology
open Filter

variable {G : Game} (mp : G.IsMatchingPennies (1 / 2))

include mp

theorem action_val (i : G.Player) {c : ℕ} (hc : c ≤ 1) :
    (G.decodeAct i c).val = c := by
  exact Nat.mod_eq_of_lt (by rw [mp.choose_spec.1 i]; omega)

theorem relayer_val (u : ℕ) : (relayer G u).val = u % 2 := by
  change u % G.k = _
  rw [mp.choose]

theorem waiter_val (u : ℕ) : (waiter G u).val = (u + 1) % 2 :=
  relayer_val mp (u + 1)

theorem roles_ne (u : ℕ) : relayer G u ≠ waiter G u := by
  intro e
  have he := congrArg Fin.val e
  rw [relayer_val mp, waiter_val mp] at he
  omega

theorem opp_unique (i : G.Player) (j l : G.Opp i) : j = l := by
  apply Subtype.ext
  apply Fin.ext
  have hj := j.1.isLt
  have hl := l.1.isLt
  have hi := i.isLt
  have hk := mp.choose
  have hj' : j.1.val ≠ i.val := fun e => j.2 (Fin.ext e)
  have hl' : l.1.val ≠ i.val := fun e => l.2 (Fin.ext e)
  omega

theorem actions {i : G.Player} {a a' : G.Act i} (hne : a ≠ a') :
    (Finset.univ : Finset (G.Act i)) = {a, a'} := by
  ext d
  simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
  have h₀ := a.isLt
  have h₁ := a'.isLt
  have hd := d.isLt
  have hn := mp.choose_spec.1 i
  have h : a.val ≠ a'.val := fun e => hne (Fin.ext e)
  by_cases e : d.val = a.val
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Fin.ext (by omega))

theorem action_ne (i : G.Player) {a c : ℕ} (ha : a ≤ 1) (hc : c ≤ 1) (hne : a ≠ c) :
    G.decodeAct i a ≠ G.decodeAct i c := by
  intro e
  apply hne
  simpa only [action_val mp i ha, action_val mp i hc] using congrArg Fin.val e

def opponent (mp : G.IsMatchingPennies (1 / 2)) (i : G.Player) : G.Opp i :=
  ⟨G.decodePlayer (1 - i.val), by
    intro e
    have he := congrArg Fin.val e
    change (1 - i.val) % G.k = i.val at he
    have hk := mp.choose
    rw [Nat.mod_eq_of_lt (by omega : 1 - i.val < G.k)] at he
    have hi := i.isLt
    omega⟩

theorem opp_ne (i : G.Player) : oppAll G i 0 ≠ oppAll G i 1 := by
  intro e
  exact action_ne mp _ (by decide : 0 ≤ 1) (by decide : 1 ≤ 1) (by decide)
    (congrFun e (opponent mp i))

theorem opps (i : G.Player) :
    (Finset.univ : Finset (G.OppAction i)) = {oppAll G i 0, oppAll G i 1} := by
  classical
  let j := opponent mp i
  ext d
  simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
  have hd := (d j).isLt
  have hn := mp.choose_spec.1 j.1
  have eq (n : ℕ) (hn : n ≤ 1) (he : (d j).val = n) : d = oppAll G i n := by
    funext l
    rw [opp_unique mp i l j]
    exact Fin.ext (he.trans (action_val mp j.1 hn).symm)
  by_cases e : (d j).val = 0
  · exact Or.inl (eq 0 (by decide) e)
  · exact Or.inr (eq 1 (by decide) (by omega))

theorem opp_card (i : G.Player) : Fintype.card (G.OppAction i) = 2 := by
  classical
  have hc : Fintype.card (G.Opp i) = 1 := by
    calc
      Fintype.card (G.Opp i) = Fintype.card (Fin G.k) - 1 :=
        @Set.card_ne_eq (Fin G.k) inferInstance i (inferInstance : Fintype (G.Opp i))
      _ = 1 := by rw [Fintype.card_fin, mp.choose]
  change Fintype.card ((j : G.Opp i) → Fin (G.nA j.1)) = 2
  rw [Fintype.card_pi]
  simp [mp.choose_spec.1, hc]

omit mp

theorem join_own (i : G.Player) (a : G.Act i) (d : G.OppAction i) :
    G.join i a d i = a := by simp [Game.join]

theorem opp_join (i : G.Player) (a : G.Act i) (d : G.OppAction i) :
    G.opp i (G.join i a d) = d := by
  funext j
  simp [Game.opp, Game.join, j.2]

include mp in
theorem payoff (i : G.Player) {a c : ℕ} (ha : a ≤ 1) (hc : c ≤ 1) :
    G.u i (G.join i (G.decodeAct i a) (oppAll G i c)) =
      (if a = (if i.val = 0 then c else 1 - c) then 1 else 0) := by
  have hm := mp
  obtain ⟨hk, hn, hd, hu⟩ := hm
  let j₀ : G.Player := ⟨0, by omega⟩
  let j₁ : G.Player := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := fun e => by cases (congrArg Fin.val e : (0 : ℕ) = 1)
  have hi : i = j₀ ∨ i = j₁ := by
    have h := i.isLt
    by_cases h0 : i.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (show i.val = 1 by omega))
  rcases hi with rfl | rfl
  · have e := (hu (G.join j₀ (G.decodeAct j₀ a) (oppAll G j₀ c))).1
    change _ = (if (G.join j₀ _ _ j₀).val = (G.join j₀ _ _ j₁).val then 1 else 0) at e
    simpa [j₀, join_own, show G.join j₀ (G.decodeAct j₀ a) (oppAll G j₀ c) j₁ =
      G.decodeAct j₁ c by simp [Game.join, hne.symm, oppAll], action_val mp _ ha,
      action_val mp _ hc] using e
  · have e := (hu (G.join j₁ (G.decodeAct j₁ a) (oppAll G j₁ c))).2
    change _ = (if (G.join j₁ _ _ j₀).val = (G.join j₁ _ _ j₁).val then 0 else 1) at e
    rw [join_own, show G.join j₁ (G.decodeAct j₁ a) (oppAll G j₁ c) j₀ =
      G.decodeAct j₀ c by simp [Game.join, hne, oppAll], action_val mp _ ha,
      action_val mp _ hc] at e
    change _ = (if a = (if (1 : ℕ) = 0 then c else 1 - c) then 1 else 0)
    rw [e, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    have he : c = a ↔ a ≠ 1 - c := by omega
    by_cases h : a = 1 - c
    · rw [ite_eq_right (by omega : c ≠ a), ite_eq_left h]
    · rw [ite_eq_left (he.mpr h), ite_eq_right h]

end Proof

namespace Proof

open scoped BigOperators Topology
open Filter

variable {I : Instance} {x : Profile I.G} {i : I.G.Player}
  (mp : I.G.IsMatchingPennies (1 / 2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t + 3) = 0)

export P4.ExactCells.Proof (tsum_three)

include hv in
theorem post_dist (h : I.G.History) :
    (∀ t, 0 ≤ I.posterior x i h t) ∧ HasSum (I.posterior x i h) 1 ∧
      (∀ d, 0 ≤ I.pred x i h d) ∧ ∑ d, I.pred x i h d = 1 :=
  P4.BayesSpine.main_result.2.2.2.1 I hv x i h

include ht in
theorem post_zero (i : I.G.Player) (h : I.G.History) (t : ℕ) :
    I.posterior x i h (t + 3) = 0 := by simp [Instance.posterior, ht i t]

include hv ht in
theorem post_sum (i : I.G.Player) (h : I.G.History) :
    I.posterior x i h 0 + I.posterior x i h 1 + I.posterior x i h 2 = 1 := by
  rw [← tsum_three _ (post_zero (x := x) ht i h)]
  exact (post_dist (x := x) (i := i) hv h).2.1.tsum_eq

include ht in
theorem pred_three (i : I.G.Player) (h : I.G.History) (d : I.G.OppAction i) :
    I.pred x i h d = I.posterior x i h 0 * I.kernel x i 0 h d +
      I.posterior x i h 1 * I.kernel x i 1 h d +
      I.posterior x i h 2 * I.kernel x i 2 h d :=
  tsum_three _ (fun t => by rw [post_zero (x := x) ht, zero_mul])

include mp in
theorem noise (i : I.G.Player) (h : I.G.History) (d : I.G.OppAction i) :
    I.kernel x i 1 h d = 1 / 2 := by norm_num [Instance.kernel, opp_card mp i]

include mp in
theorem peer (i : I.G.Player) (j : I.G.Opp i) (h : I.G.History) (c : ℕ) :
    I.kernel x i 0 h (oppAll I.G i c) = (x j.1).prob h (I.G.decodeAct j.1 c) := by
  classical
  change ∏ l : I.G.Opp i, (x l.1).prob h (I.G.decodeAct l.1 c) = _
  have e : (Finset.univ : Finset (I.G.Opp i)) = {j} := by
    ext l
    simp [opp_unique mp i l j]
  rw [e, Finset.prod_singleton]

include mp hv ht in
theorem pred_pos (i : I.G.Player) (h : I.G.History) (d : I.G.OppAction i) :
    0 < I.pred x i h d := by
  have hz : 0 < I.Z x i h :=
    lt_of_lt_of_le (by rw [opp_card mp i]; positivity)
      (P4.BayesSpine.main_result.1 I hv x i h)
  have hl : I.lik x i 1 h = (1/2 : ℝ)^h.length := by
    simp [Instance.lik, noise mp]
  have hw : 0 < (I.w i 1 : ℝ) := by
    have hn := hv.floor_noise i
    exact_mod_cast (show 0 < I.w i 1 by linarith)
  have hp : 0 < I.posterior x i h 1 := by
    rw [Instance.posterior, hl]
    positivity
  have hk := P4.BayesSpine.main_result.2.2.1 I x i
  rw [pred_three (x := x) ht, noise mp]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos
      (mul_nonneg ((post_dist (x := x) (i := i) hv h).1 0) ((hk 0 h).1 d))
      (mul_pos hp (by norm_num)))
    (mul_nonneg ((post_dist (x := x) (i := i) hv h).1 2) ((hk 2 h).1 d))

include hv in
theorem bayes (i : I.G.Player) (h : I.G.History) (a : I.G.Act i)
    (d : I.G.OppAction i) (t : ℕ) :
    I.pred x i h d * I.posterior x i (h ++ [I.G.join i a d]) t =
      I.posterior x i h t * I.kernel x i t h d := by
  have e := P4.Bellman.main_result.2.2.2.2.2.1 I hv x i h (I.G.join i a d) t
  rwa [opp_join, mul_comm (I.posterior x i (h ++ [I.G.join i a d]) t)] at e

noncomputable def reward (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (a : I.G.Act i) (t : ℕ) : ℝ :=
  ∑ d, I.kernel x i t h d * (I.G.u i (I.G.join i a d) : ℝ)

def winningOpp {G : Game} (i : G.Player) (a : ℕ) : ℕ := if i.val = 0 then a else 1 - a

include mp in
theorem reward_eq (h : I.G.History) {a : ℕ} (ha : a ≤ 1) (t : ℕ) :
    reward x i h (I.G.decodeAct i a) t =
      I.kernel x i t h (oppAll I.G i (winningOpp i a)) := by
  classical
  unfold reward
  rw [opps mp, Finset.sum_insert (by simpa using opp_ne mp i), Finset.sum_singleton,
    payoff mp i ha (by decide : 0 ≤ 1), payoff mp i ha (by decide : 1 ≤ 1)]
  have he : a = 0 ∨ a = 1 := by omega
  rcases he with rfl | rfl <;> by_cases hi : i.val = 0 <;> norm_num [winningOpp, hi]

include mp in
theorem reward_noise (h : I.G.History) (a : I.G.Act i) : reward x i h a 1 = 1 / 2 := by
  have ha := a.isLt
  have hn := mp.choose_spec.1 i
  have e : I.G.decodeAct i a.val = a := Fin.ext (action_val mp i (by omega))
  rw [← e, reward_eq mp h (by omega), noise mp]

theorem reward_bounds (h : I.G.History) (a : I.G.Act i) (t : ℕ) :
    0 ≤ reward x i h a t ∧ reward x i h a t ≤ 1 := by
  obtain ⟨hn, hs⟩ := P4.BayesSpine.main_result.2.2.1 I x i t h
  constructor
  · exact Finset.sum_nonneg fun d _ => mul_nonneg (hn d) (by exact_mod_cast I.G.u_nonneg i _)
  · rw [← hs]
    exact Finset.sum_le_sum fun d _ =>
      mul_le_of_le_one_right (hn d) (by exact_mod_cast I.G.u_le_one i _)

include mp in
theorem reward_complement (h : I.G.History) {a : ℕ} (ha : a ≤ 1) (t : ℕ) :
    reward x i h (I.G.decodeAct i a) t + reward x i h (I.G.decodeAct i (1 - a)) t = 1 := by
  classical
  rw [reward_eq mp h ha, reward_eq mp h (by omega : 1 - a ≤ 1)]
  have hs := (P4.BayesSpine.main_result.2.2.1 I x i t h).2
  rw [opps mp, Finset.sum_insert (by simpa using opp_ne mp i), Finset.sum_singleton] at hs
  have he : a = 0 ∨ a = 1 := by omega
  rcases he with rfl | rfl <;> by_cases hi : i.val = 0 <;>
    simpa [winningOpp, hi, add_comm] using hs

/-- A continuation bound expressed in terms of values conditional on each type. -/
noncomputable def envelope (x : Profile I.G) (i : I.G.Player) (s₀ s₂ : ℝ)
    (h : I.G.History) : ℝ :=
  I.posterior x i h 0 * s₀ + I.posterior x i h 1 / 2 + I.posterior x i h 2 * s₂

noncomputable def backup (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (a : I.G.Act i) (f : I.G.History → ℝ) : ℝ :=
  ∑ d, I.pred x i h d *
    ((1/2 : ℝ) * (I.G.u i (I.G.join i a d) : ℝ) + (1/2 : ℝ) * f (h ++ [I.G.join i a d]))

include mp hv ht in
theorem backup_envelope (h : I.G.History) (a : I.G.Act i) (s₀ s₂ : ℝ) :
    backup x i h a (envelope x i s₀ s₂) =
      envelope x i ((reward x i h a 0 + s₀) / 2) ((reward x i h a 2 + s₂) / 2) h := by
  classical
  unfold backup envelope
  have term (d : I.G.OppAction i) :
      I.pred x i h d *
        (1 / 2 * (I.G.u i (I.G.join i a d) : ℝ) + 1 / 2 *
          (I.posterior x i (h ++ [I.G.join i a d]) 0 * s₀ +
           I.posterior x i (h ++ [I.G.join i a d]) 1 / 2 +
           I.posterior x i (h ++ [I.G.join i a d]) 2 * s₂)) =
      I.posterior x i h 0 * (I.kernel x i 0 h d * (I.G.u i (I.G.join i a d) : ℝ) +
        I.kernel x i 0 h d * s₀) / 2 +
      I.posterior x i h 1 * (I.kernel x i 1 h d * (I.G.u i (I.G.join i a d) : ℝ) +
        I.kernel x i 1 h d / 2) / 2 +
      I.posterior x i h 2 * (I.kernel x i 2 h d * (I.G.u i (I.G.join i a d) : ℝ) +
        I.kernel x i 2 h d * s₂) / 2 := by
    rw [mul_add]
    conv_lhs =>
      congr
      · rw [pred_three (x := x) ht]
      · skip
    simp only [mul_add, ← mul_assoc]
    have b₀ := bayes (x := x) hv i h a d 0
    have b₁ := bayes (x := x) hv i h a d 1
    have b₂ := bayes (x := x) hv i h a d 2
    linear_combination
      (s₀ / 2) * b₀ + (1/4) * b₁ + (s₂ / 2) * b₂
  rw [Finset.sum_congr rfl (fun d _ => term d)]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs (t : ℕ) := (P4.BayesSpine.main_result.2.2.1 I x i t h).2
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hs, one_mul, reward]
  have hn := reward_noise (x := x) mp h a
  unfold reward at hn
  rw [hn]
  ring

end Proof

namespace Proof

open scoped BigOperators Topology
open Filter
open P4.Existence.Proof (optimal actions_nonempty optimal_bounds)

variable {I : Instance} {x : Profile I.G} {i : I.G.Player}
  (mp : I.G.IsMatchingPennies (1 / 2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t + 3) = 0)

include hv in
theorem backup_mono (h : I.G.History) (a : I.G.Act i) {f g : I.G.History → ℝ}
    (hfg : ∀ d : I.G.OppAction i, f (h ++ [I.G.join i a d]) ≤ g (h ++ [I.G.join i a d])) :
    backup x i h a f ≤ backup x i h a g := by
  apply Finset.sum_le_sum
  intro d _
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (hfg d) (by norm_num : (0 : ℝ) ≤ 1/2)) _)
    ((post_dist (x := x) (i := i) hv h).2.2.1 d)

include hv in
theorem backup_shift (h : I.G.History) (a : I.G.Act i) (f : I.G.History → ℝ) (r : ℝ) :
    backup x i h a (fun g => f g - r) = backup x i h a f - r / 2 := by
  unfold backup
  conv_lhs =>
    arg 2
    intro d
    rw [show (1/2 : ℝ) * (I.G.u i (I.G.join i a d) : ℝ) +
      (1/2 : ℝ) * (f (h ++ [I.G.join i a d]) - r) =
      (1/2 : ℝ) * (I.G.u i (I.G.join i a d) : ℝ) +
      (1/2 : ℝ) * f (h ++ [I.G.join i a d]) - r / 2 by ring, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (post_dist (x := x) hv h).2.2.2, one_mul]

include mp in
theorem optimal_step (n : ℕ) (h : I.G.History) :
    optimal x i (n + 1) h = Finset.univ.sup' (actions_nonempty i)
      (fun a => backup x i h a (optimal x i n)) := by
  rw [optimal]
  congr 1
  funext a
  have hd : (I.G.δ : ℝ) = 1/2 := by rw [mp.choose_spec.2.1]; norm_num
  have he : 1 - (I.G.δ : ℝ) = 1/2 := by rw [hd]; norm_num
  unfold P4.Existence.Proof.actionValue backup
  rw [he, hd]

include mp in
theorem qstar_eq (h : I.G.History) (a : I.G.Act i) :
    I.Qstar x i h a = backup x i h a (fun g => (I.Vstar x i g).toReal) := by
  simp [Instance.Qstar, backup, mp.choose_spec.2.1]
  ring_nf

include mp hv ht in
theorem optimal_upper (h : I.G.History) :
    (I.Vstar x i h).toReal ≤ envelope x i 1 1 h := by
  have hn (n : ℕ) (g : I.G.History) : optimal x i n g ≤ envelope x i 1 1 g := by
    induction n generalizing g with
    | zero =>
      change 0 ≤ envelope x i 1 1 g
      have hp := (post_dist (x := x) (i := i) hv g).1
      unfold envelope
      linarith [hp 0, hp 1, hp 2]
    | succ n ih =>
      rw [optimal_step mp]
      apply Finset.sup'_le
      intro a _
      refine (backup_mono (x := x) hv g a (fun d => ih _)).trans ?_
      rw [backup_envelope mp hv ht]
      unfold envelope
      have hp := (post_dist (x := x) (i := i) hv g).1
      nlinarith [mul_nonneg (hp 0) (sub_nonneg.mpr (reward_bounds (x := x) g a 0).2),
        mul_nonneg (hp 2) (sub_nonneg.mpr (reward_bounds (x := x) g a 2).2)]
  have he (n : ℕ) : (I.Vstar x i h).toReal ≤ envelope x i 1 1 h + (1/2 : ℝ)^n := by
    have e := (optimal_bounds hv x i n h).2
    have hd : (I.G.δ : ℝ) = 1/2 := by rw [mp.choose_spec.2.1]; norm_num
    rw [hd] at e
    exact e.trans (add_le_add_left (hn n h) _)
  have hl : Tendsto (fun n : ℕ => envelope x i 1 1 h + (1/2 : ℝ)^n)
      atTop (𝓝 (envelope x i 1 1 h)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) < 1))
  exact ge_of_tendsto' hl he

include mp hv ht in
theorem optimal_lower (safe : I.G.History → Prop)
    (win : ∀ h, safe h → ∃ a : I.G.Act i, reward x i h a 2 = 1 ∧
      ∀ d : I.G.OppAction i, safe (h ++ [I.G.join i a d]))
    (h : I.G.History) (hh : safe h) :
    envelope x i 0 1 h ≤ (I.Vstar x i h).toReal := by
  have hn (n : ℕ) (g : I.G.History) (hg : safe g) :
      envelope x i 0 1 g - (1/2 : ℝ)^n ≤ optimal x i n g := by
    induction n generalizing g with
    | zero =>
      have hp := (post_dist (x := x) (i := i) hv g).1
      have hs := post_sum (x := x) hv ht i g
      simp only [envelope, mul_zero, zero_add, mul_one, pow_zero, optimal]
      linarith [hp 0, hp 1]
    | succ n ih =>
      obtain ⟨a, ha, hc⟩ := win g hg
      rw [optimal_step mp]
      refine le_trans ?_ (Finset.le_sup' (fun a => backup x i g a (optimal x i n)) (Finset.mem_univ a))
      refine le_trans ?_ (backup_mono (x := x) hv g a
        (f := fun h => envelope x i 0 1 h - (1/2 : ℝ)^n) (fun d => ih _ (hc d)))
      rw [backup_shift hv, backup_envelope mp hv ht, ha, pow_succ]
      unfold envelope
      have hp := (post_dist (x := x) (i := i) hv g).1
      nlinarith [mul_nonneg (hp 0) (reward_bounds (x := x) g a 0).1]
  have hl : Tendsto (fun n : ℕ => envelope x i 0 1 h - (1/2 : ℝ)^n)
      atTop (𝓝 (envelope x i 0 1 h)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) < 1))
  exact le_of_tendsto' hl fun n => (hn n h hh).trans (optimal_bounds hv x i n h).1

include mp hv ht in
theorem gap (h : I.G.History) {a : ℕ} (ha : a ≤ 1)
    (lower : ∀ d : I.G.OppAction i, envelope x i 0 1
        (h ++ [I.G.join i (I.G.decodeAct i a) d]) ≤
      (I.Vstar x i (h ++ [I.G.join i (I.G.decodeAct i a) d])).toReal) :
    I.posterior x i h 2 * (reward x i h (I.G.decodeAct i a) 2 - 1/2) - I.posterior x i h 0 ≤
      I.Qstar x i h (I.G.decodeAct i a) - I.Qstar x i h (I.G.decodeAct i (1 - a)) := by
  rw [qstar_eq mp, qstar_eq mp]
  have hlo := backup_mono (x := x) hv h (I.G.decodeAct i a)
    (f := envelope x i 0 1) (g := fun h => (I.Vstar x i h).toReal) lower
  have hup := backup_mono (x := x) hv h (I.G.decodeAct i (1-a))
    (f := fun h => (I.Vstar x i h).toReal) (g := envelope x i 1 1)
    (fun d => optimal_upper (x := x) (i := i) mp hv ht (h ++ [I.G.join i (I.G.decodeAct i (1-a)) d]))
  rw [backup_envelope mp hv ht] at hlo hup
  unfold envelope at hlo hup
  have hc := reward_complement (x := x) (i := i) mp h ha 2
  have hp := (post_dist (x := x) (i := i) hv h).1
  have h₀ := (reward_bounds (x := x) h (I.G.decodeAct i a) 0).1
  have h₁ := (reward_bounds (x := x) h (I.G.decodeAct i (1 - a)) 0).2
  nlinarith [mul_nonneg (hp 0) h₀, mul_nonneg (hp 0) (sub_nonneg.mpr h₁),
    congrArg (I.posterior x i h 2 * ·) hc]

include mp hv in
theorem wrong_prob {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ I.Sol ε)
    (h : I.G.History) {a : ℕ} (ha : a ≤ 1) {r : ℝ}
    (hr : r ≤ I.Qstar x i h (I.G.decodeAct i a) - I.Qstar x i h (I.G.decodeAct i (1-a))) :
    (x i).prob h (I.G.decodeAct i (1-a)) * r ≤ 1/128 := by
  classical
  have hne := action_ne mp i ha (show 1-a ≤ 1 by omega) (by omega)
  have hg := P4.Bellman.main_result.2.2.1 I hv x i h (I.G.decodeAct i a)
  have hh := EReal.coe_le_coe_iff.mp (hg.trans (hx i h))
  rw [actions mp hne, Finset.sum_insert (by simpa using hne), Finset.sum_singleton,
    sub_self, mul_zero, zero_add] at hh
  have hε : (ε : ℝ) ≤ 1/128 := by
    simpa [eTol] using (Rat.cast_le (K := ℝ)).mpr he
  exact (mul_le_mul_of_nonneg_left hr ((x i).nonneg h _)).trans (hh.trans hε)

end Proof

namespace Proof

open scoped BigOperators

variable {G : Game} (mp : G.IsMatchingPennies (1 / 2))

theorem path_succ (g : G.History) (u : ℕ) :
    path G g (u + 1) = path G g u ++ [zAct G u] := by
  simp [path, List.range_succ, List.append_assoc]

theorem path_length (g : G.History) (u : ℕ) :
    (path G g u).length = g.length + u := by simp [path]

theorem path_prefix (g : G.History) {u v : ℕ} (h : u ≤ v) :
    path G g u <+: path G g v := by
  induction v with
  | zero =>
    have e : u = 0 := by omega
    subst u
    exact List.prefix_refl _
  | succ v ih =>
    by_cases e : u = v + 1
    · subst u; exact List.prefix_refl _
    · rw [path_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)

def OffPath (g h : G.History) : Prop := g <+: h ∧ ∀ u, h ≠ path G g u

theorem off_append {g h : G.History} (ho : OffPath g h) (z : G.JointAction) :
    OffPath g (h ++ [z]) := by
  have hp := List.prefix_append h [z]
  refine ⟨ho.1.trans hp, fun u e => ?_⟩
  have hl := hp.length_le
  rw [e, path_length] at hl
  have hg := ho.1.length_le
  let v := h.length - g.length
  have hv : v ≤ u := by dsimp [v]; omega
  have hvlen : (path G g v).length = h.length := by rw [path_length]; dsimp [v]; omega
  have hp₁ := path_prefix g hv
  rw [← e] at hp₁
  exact ho.2 v ((List.prefix_of_prefix_length_le hp hp₁ (by omega)).eq_of_length hvlen.symm)

theorem off_child (g : G.History) (u : ℕ) {z : G.JointAction} (hz : z ≠ zAct G u) :
    OffPath g (path G g u ++ [z]) := by
  refine ⟨(show g <+: path G g u from List.prefix_append _ _).trans (List.prefix_append _ _),
    fun v e => ?_⟩
  have hl := congrArg List.length e
  simp only [List.length_append, List.length_singleton, path_length] at hl
  have ev : v = u + 1 := by omega
  subst v
  rw [path_succ] at e
  have hs : [z] = [zAct G u] := List.append_cancel_left e
  exact hz (List.cons.inj hs).1

include mp in
theorem z_wait (u : ℕ) : zAct G u (waiter G u) = G.decodeAct (waiter G u) 0 := by
  dsimp only [zAct]
  rw [waiter_val mp]
  by_cases e : (u + 1) % 2 = 0
  · rw [ite_eq_left e]
  · rw [ite_eq_right e, show u % 2 = 0 by omega]

include mp in
theorem z_relay (u : ℕ) : zAct G u (relayer G u) = G.decodeAct (relayer G u) (u % 2) := by
  dsimp only [zAct]
  rw [relayer_val mp]
  split <;> simp_all

include mp in
theorem opp_z_relay (u : ℕ) : G.opp (relayer G u) (zAct G u) = oppAll G (relayer G u) 0 := by
  funext j
  rw [opp_unique mp _ j ⟨waiter G u, (roles_ne mp u).symm⟩]
  exact z_wait mp u

include mp in
theorem opp_z_wait (u : ℕ) :
    G.opp (waiter G u) (zAct G u) = oppAll G (waiter G u) (u % 2) := by
  funext j
  rw [opp_unique mp _ j ⟨relayer G u, roles_ne mp u⟩]
  exact z_relay mp u

include mp in
theorem wait_winningOpp (u : ℕ) : winningOpp (waiter G u) 1 = u % 2 := by
  unfold winningOpp
  rw [waiter_val mp]
  split <;> omega

include mp in
theorem relay_winningOpp (u a : ℕ) :
    winningOpp (relayer G u) a = (if u % 2 = 0 then a else 1-a) := by
  simp [winningOpp, relayer_val mp]

variable {I : Instance} {x : Profile I.G} {g : I.G.History} {S b : ℕ}
  (hm : I.G.IsMatchingPennies (1 / 2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t + 3) = 0) (chain : IsChain I x g S b)

/-- At a safe history the player can win against the tree and keep every child safe. -/
def Safe (g : G.History) (S : ℕ) (i : G.Player) (h : G.History) : Prop :=
  OffPath g h ∨ ∃ u, u ≤ S + 1 ∧ i = waiter G u ∧ h = path G g u

include hm chain in
theorem safe_win (i : I.G.Player) (h : I.G.History) (hs : Safe g S i h) :
    ∃ a : I.G.Act i, reward x i h a 2 = 1 ∧
      ∀ d : I.G.OppAction i, Safe g S i (h ++ [I.G.join i a d]) := by
  rcases hs with ho | ⟨u, hu, rfl, rfl⟩
  · let a := if i.val = 0 then 0 else 1
    have ha : a ≤ 1 := by dsimp [a]; split <;> decide
    refine ⟨I.G.decodeAct i a, ?_, fun d => Or.inl (off_append ho _)⟩
    rw [reward_eq hm h ha]
    have e : winningOpp i a = 0 := by by_cases hi : i.val = 0 <;> simp [winningOpp, a, hi]
    rw [e, chain.off h ho.1 ho.2 i]
  · refine ⟨I.G.decodeAct _ 1, ?_, fun d => Or.inl (off_child g u ?_)⟩
    · rw [reward_eq hm _ (by decide : 1 ≤ 1), wait_winningOpp hm, chain.wait u hu]
    · intro e
      exact action_ne hm (waiter I.G u) (by decide : 1 ≤ 1) (by decide : 0 ≤ 1) (by decide)
        (by simpa only [join_own, z_wait hm] using congrFun e (waiter I.G u))

include hm hv ht chain in
theorem safe_value (i : I.G.Player) (h : I.G.History) (hs : Safe g S i h) :
    envelope x i 0 1 h ≤ (I.Vstar x i h).toReal :=
  optimal_lower hm hv ht (Safe g S i) (safe_win hm chain i) h hs

include hm hv ht chain in
theorem waiter_gap (u : ℕ) (hu : u ≤ S) :
    I.posterior x (waiter I.G u) (path I.G g u) 2 / 2 -
      I.posterior x (waiter I.G u) (path I.G g u) 0 ≤
      I.Qstar x (waiter I.G u) (path I.G g u) (I.G.decodeAct (waiter I.G u) 1) -
      I.Qstar x (waiter I.G u) (path I.G g u) (I.G.decodeAct (waiter I.G u) 0) := by
  have hlo (d : I.G.OppAction (waiter I.G u)) :
      Safe g S (waiter I.G u) (path I.G g u ++ [I.G.join _ (I.G.decodeAct _ 1) d]) := by
    refine Or.inl (off_child g u ?_)
    intro e
    exact action_ne hm (waiter I.G u) (by decide : 1 ≤ 1) (by decide : 0 ≤ 1) (by decide)
      (by simpa only [join_own, z_wait hm] using congrFun e (waiter I.G u))
  have hg := gap (x := x) (i := waiter I.G u) hm hv ht (path I.G g u)
    (by decide : 1 ≤ 1) (fun d => safe_value hm hv ht chain _ _ (hlo d))
  rw [reward_eq hm _ (by decide : 1 ≤ 1), wait_winningOpp hm, chain.wait u (by omega)] at hg
  norm_num at hg
  linarith

include hm hv ht chain in
theorem relay_gap (u : ℕ) (hu : u ≤ S) (hb : b ≤ 1) :
    I.posterior x (relayer I.G u) (path I.G g u) 2 *
        (I.kernel x (relayer I.G u) 2 (path I.G g u)
          (oppAll I.G (relayer I.G u) (winningOpp (relayer I.G u) b)) - 1/2) -
      I.posterior x (relayer I.G u) (path I.G g u) 0 ≤
      I.Qstar x (relayer I.G u) (path I.G g u) (I.G.decodeAct (relayer I.G u) b) -
      I.Qstar x (relayer I.G u) (path I.G g u) (I.G.decodeAct (relayer I.G u) (1-b)) := by
  rw [← reward_eq hm _ hb]
  apply gap hm hv ht _ hb
  intro d
  apply safe_value hm hv ht chain
  by_cases e : I.G.join (relayer I.G u) (I.G.decodeAct (relayer I.G u) b) d = zAct I.G u
  · rw [e, ← path_succ]
    refine Or.inr ⟨u+1, by omega, Fin.ext ?_, rfl⟩
    rw [relayer_val hm, waiter_val hm]
    omega
  · exact Or.inl (off_child g u e)

end Proof

namespace Proof

open scoped BigOperators

variable {I : Instance} {x : Profile I.G} {g : I.G.History} {S b : ℕ}
  (hm : I.G.IsMatchingPennies (1 / 2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t + 3) = 0) (chain : IsChain I x g S b)
  {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ I.Sol ε)

def Ratios (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (r n : ℝ) : Prop :=
  I.posterior x i h 0 ≤ r * I.posterior x i h 2 ∧
  I.posterior x i h 1 ≤ n * I.posterior x i h 2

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
theorem waiter_bound (u : ℕ) (hu : u ≤ S)
    (ratios : Ratios x (waiter I.G u) (path I.G g u) (1/12) (2/3)) :
    (x (waiter I.G u)).prob (path I.G g u) (I.G.decodeAct (waiter I.G u) 0) ≤ 1/16 := by
  let i := waiter I.G u
  let h := path I.G g u
  obtain ⟨hr, hn⟩ := ratios
  have hs := post_sum (x := x) hv ht i h
  have hg := waiter_gap hm hv ht chain u hu
  have hgap : (5/21 : ℝ) ≤ I.Qstar x i h (I.G.decodeAct i 1) -
      I.Qstar x i h (I.G.decodeAct i 0) := by
    change I.posterior x i h 0 ≤ _ at hr
    change I.posterior x i h 1 ≤ _ at hn
    change _ ≤ I.Qstar x i h _ - I.Qstar x i h _ at hg
    linarith
  have hp := wrong_prob hm hv he hx (i := i) h (by decide : 1 ≤ 1) hgap
  change (x i).prob h (I.G.decodeAct i 0) * (5/21) ≤ 1/128 at hp
  change (x i).prob h (I.G.decodeAct i 0) ≤ 1/16
  linarith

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

include hm hv ht chain he hx in
theorem relay_bound (u : ℕ) (hu : u ≤ S) (hb : b ≤ 1)
    (ratios : Ratios x (relayer I.G u) (path I.G g u) (1/12) (1/3))
    (hq : (11/16 : ℝ) ≤ I.kernel x (relayer I.G u) 2 (path I.G g u)
      (oppAll I.G (relayer I.G u) (winningOpp (relayer I.G u) b))) :
    (7 / 8 : ℝ) ≤ (x (relayer I.G u)).prob (path I.G g u) (I.G.decodeAct (relayer I.G u) b) := by
  classical
  let i := relayer I.G u
  let h := path I.G g u
  obtain ⟨hr, hn⟩ := ratios
  change I.posterior x i h 0 ≤ _ at hr
  change I.posterior x i h 1 ≤ _ at hn
  have hs := post_sum (x := x) hv ht i h
  have hp := (post_dist (x := x) (i := i) hv h).1 2
  have hg := relay_gap hm hv ht chain u hu hb
  have hgap : (5/68 : ℝ) ≤ I.Qstar x i h (I.G.decodeAct i b) -
      I.Qstar x i h (I.G.decodeAct i (1-b)) := by
    have hmul := mul_le_mul_of_nonneg_left hq hp
    change _ ≤ I.Qstar x i h _ - I.Qstar x i h _ at hg
    linarith
  have hw := wrong_prob hm hv he hx h hb hgap
  have hne := action_ne hm i hb (by omega : 1-b ≤ 1) (by omega)
  have hsum := (x i).sum_one h
  rw [actions hm hne, Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hsum
  change (7/8 : ℝ) ≤ (x i).prob h (I.G.decodeAct i b)
  linarith

end Proof

theorem main_result : ChainStatement := by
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

end P4.RelayChain
