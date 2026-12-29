import Mathlib

/-!
# P4 — Definitions (contract §1 object, §2/§3 reference problems, Weihrauch layer)

Formalizes the fixed mathematical object of `P4_LOCK.md` §1 ("selection of mutually covered,
subjectively optimal policies") and the represented-space / Weihrauch layer that §2 and §8.2
require.  Definitions only, plus the small lemmas needed to state targets.  Every declaration is
complete: nothing is left unproved and nothing is postulated.

Layout
* §A  games, histories, behavioral strategies and profiles on **all** histories
* §B  the decision-tree type language (rational coins, fresh policy samples)
* §C  instances: countable latent prior, weight floors, tail modulus
* §D  kernels `K`, likelihood `L`, evidence `Z`, posterior, predictive
* §E  normalized value `V`, deviation gap `d`, `Sol_ε`
* §F  LOCAL-L, sample cap, the stress slice `D_L`
* §G  finite codes: rationals, actions, histories, trees (total decoders)
* §H  input names (streams) and output names (query representation)
* §I  oracle-machine codes `OCode` (uniformly effective functionals on Baire space)
* §J  problems, realizers, Weihrauch reducibility, represented spaces
* §K  WKL, the selection problems, emptiness, RO-total (both variants)
* §L  syntactic admissibility conditions for the constructive family C
* §M  auxiliary notions used by targets: pure and finite-state strategies, one-step residual
* §N  the catalogue `Cal` of independently defined calibration problems
* §O  generator languages with structural parameters (constructive family and its relaxation),
      stage-game equilibria, constant profiles

Conventions that matter to an auditor are stated at each definition and collected in
`p4/phase0/SCOPE.md`.
-/

noncomputable section

open scoped BigOperators

namespace P4

/-! ## §A  Games, histories, profiles -/

/-- A finite public simultaneous-move game: `k ≥ 2` players, finite action sets of size `≥ 2`,
rational stage rewards in `[0,1]` depending on the joint action, rational common discount
`0 ≤ δ < 1` (contract §1, first bullet). -/
structure Game where
  /-- number of players -/
  k : ℕ
  two_le_k : 2 ≤ k
  /-- size of player `j`'s action set -/
  nA : Fin k → ℕ
  two_le_nA : ∀ j, 2 ≤ nA j
  /-- stage reward of player `i` at a joint action -/
  u : (i : Fin k) → ((j : Fin k) → Fin (nA j)) → ℚ
  u_nonneg : ∀ i a, 0 ≤ u i a
  u_le_one : ∀ i a, u i a ≤ 1
  /-- common discount factor -/
  δ : ℚ
  δ_nonneg : 0 ≤ δ
  δ_lt_one : δ < 1

namespace Game

variable (G : Game)

/-- Players. -/
abbrev Player := Fin G.k

/-- Actions of player `j`. -/
abbrev Act (j : G.Player) := Fin (G.nA j)

/-- Joint actions. -/
abbrev JointAction := (j : G.Player) → G.Act j

/-- Histories: **all** finite strings of joint actions, in chronological order (the head of the
list is the first round).  No reachability restriction. -/
abbrev History := List G.JointAction

/-- Opponents of `i`. -/
abbrev Opp (i : G.Player) := {j : G.Player // j ≠ i}

/-- Joint actions of the opponents of `i` (the set `A_{-i}`). -/
abbrev OppAction (i : G.Player) := (j : G.Opp i) → G.Act j.1

/-- The opponents' part `a_{-i}` of a joint action. -/
def opp (i : G.Player) (a : G.JointAction) : G.OppAction i := fun j => a j.1

/-- Recombine an own action and an opponents' joint action. -/
def join (i : G.Player) (ai : G.Act i) (b : G.OppAction i) : G.JointAction :=
  fun j => if h : j = i then h ▸ ai else b ⟨j, h⟩

/-- Replace the discount factor, keeping players, actions and rewards. -/
def withδ (δ : ℚ) (h0 : 0 ≤ δ) (h1 : δ < 1) : Game :=
  { G with δ := δ, δ_nonneg := h0, δ_lt_one := h1 }

end Game

/-- A behavioral strategy of player `i`: a probability distribution over own actions at **every**
history.  Real-valued, no computability restriction ("including noncomputable ones"). -/
structure Strategy (G : Game) (i : G.Player) where
  prob : G.History → G.Act i → ℝ
  nonneg : ∀ h a, 0 ≤ prob h a
  sum_one : ∀ h, ∑ a, prob h a = 1

/-- A profile `x`: one behavioral strategy per player, on all histories.  Randomizations are
conditionally independent given the public history because the object is a tuple of marginals and
every joint law below is the product of these marginals. -/
abbrev Profile (G : Game) := (i : G.Player) → Strategy G i

/-! ## §B  Decision-tree type language -/

/-- A finite rational probabilistic decision tree for a non-peer, non-noise type of player `i`
at a fixed history (contract §1, second bullet).

* `leaf b`: output the joint opponent action `b`.
* `coin q _ lo hi`: a rational coin; continue in `hi` with probability `q`, in `lo` with `1 - q`.
* `sample j g kids`: draw a **fresh** sample `a ∼ x_j(· | g)` (any player `j`, including `i`
  itself; any history `g`) and continue in `kids a`.

There is no threshold test, real parameter, answer bit, callback, tape or loop constructor, and
no macro/subroutine constructor.  Trees are finite because the type is inductive with finite
branching. -/
inductive DTree (G : Game) (i : G.Player) where
  | leaf (b : G.OppAction i) : DTree G i
  | coin (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) (lo hi : DTree G i) : DTree G i
  | sample (j : G.Player) (g : G.History) (kids : G.Act j → DTree G i) : DTree G i

namespace DTree

variable {G : Game} {i : G.Player}

/-- Output distribution of a tree under profile `x`: probability that the tree outputs `b`.
Every `sample` node multiplies by an independent copy of `x_j(· | g)`, so repeated samples are
independent. -/
def eval (x : Profile G) : DTree G i → G.OppAction i → ℝ
  | leaf b', b => by classical exact if b = b' then 1 else 0
  | coin q _ lo hi, b => (1 - (q : ℝ)) * eval x lo b + (q : ℝ) * eval x hi b
  | sample j g kids, b => ∑ a, (x j).prob g a * eval x (kids a) b

/-- Maximal number of policy samples along any root-to-leaf branch. -/
def sampleDepth : DTree G i → ℕ
  | leaf _ => 0
  | coin _ _ lo hi => max (sampleDepth lo) (sampleDepth hi)
  | sample _ _ kids => 1 + Finset.univ.sup fun a => sampleDepth (kids a)

/-- LOCAL-`L` at current history `h`: **each direct** policy query `x_j(· | g)` in the tree has
`g` comparable to `h` in prefix order, either an ancestor of `h` (including `h`) or an extension
of `h` by at most `L` joint moves.  Not closed transitively. -/
def Local (L : ℕ) (h : G.History) : DTree G i → Prop
  | leaf _ => True
  | coin _ _ lo hi => Local L h lo ∧ Local L h hi
  | sample _ g kids =>
      (g <+: h ∨ (h <+: g ∧ g.length ≤ h.length + L)) ∧ ∀ a, Local L h (kids a)

theorem Local.mono {L L' : ℕ} (hL : L ≤ L') {h : G.History} :
    ∀ {t : DTree G i}, t.Local L h → t.Local L' h
  | leaf _, _ => trivial
  | coin _ _ _ _, ⟨h1, h2⟩ => ⟨Local.mono hL h1, Local.mono hL h2⟩
  | sample _ _ _, ⟨hg, hk⟩ =>
      ⟨hg.imp id (fun ⟨h1, h2⟩ => ⟨h1, h2.trans (Nat.add_le_add_left hL _)⟩),
        fun a => Local.mono hL (hk a)⟩

end DTree

/-! ## §C  Instances -/

/-- Raw data of an instance.  For each player `i`:

* `w i t` is the prior weight of latent type `t` (type 0 = actual peer product, type 1 = uniform
  i.i.d. joint noise, type `n + 2` = the tree type with index `n`);
* `tailMod i` is the supplied tail modulus of the weight series;
* `tree i n h` is the decision tree of type `n + 2` at history `h` (trees may vary arbitrarily
  with `h`: unbounded sizes and indices across histories). -/
structure Instance where
  G : Game
  w : G.Player → ℕ → ℚ
  tailMod : G.Player → ℕ → ℕ
  tree : (i : G.Player) → ℕ → G.History → DTree G i

namespace Instance

variable (I : Instance)

/-- Validity of the prior (contract §1, second bullet): nonnegative rational weights summing to
one, the three weight floors `≥ 1/16`, and a correct tail modulus
`∑_{t ≥ tailMod i n} w i t ≤ 2^{-n}`.  Finite lists are zero-padded. -/
structure Valid : Prop where
  w_nonneg : ∀ i t, 0 ≤ I.w i t
  w_sum : ∀ i, HasSum (fun t => (I.w i t : ℝ)) 1
  floor_peer : ∀ i, (1 : ℚ) / 16 ≤ I.w i 0
  floor_noise : ∀ i, (1 : ℚ) / 16 ≤ I.w i 1
  floor_rest : ∀ i, (1 : ℝ) / 16 ≤ ∑' t, (I.w i (t + 2) : ℝ)
  tail : ∀ i n, ∑' t, (I.w i (t + I.tailMod i n) : ℝ) ≤ (1 / 2 : ℝ) ^ n

/-! ## §D  Kernels, likelihood, evidence, posterior -/

/-- The kernel `K_{i,t}^x(· | h)` over joint opponent actions.

* type 0: the **actual peer product** `∏_{j ≠ i} x_j(b_j | h)` at the current `h`;
* type 1: uniform noise `1 / |A_{-i}|`;
* type `n + 2`: output law of the tree `I.tree i n h` under `x`.

The profile `x` is an explicit argument: it is the profile *referenced by the prior*, and it is
never replaced by a deviation. -/
def kernel (x : Profile I.G) (i : I.G.Player) :
    ℕ → I.G.History → I.G.OppAction i → ℝ
  | 0, h, b => ∏ j : I.G.Opp i, (x j.1).prob h (b j)
  | 1, _, _ => (Fintype.card (I.G.OppAction i) : ℝ)⁻¹
  | n + 2, h, b => (I.tree i n h).eval x b

/-- Likelihood `L_{i,t}^x(h) = ∏_{s < |h|} K_{i,t}^x(a_{-i,s} | h_{<s})`.  Only opponents'
actions are scored; own actions enter only through the conditioning history (interventions).
Own-policy probabilities never appear. -/
def lik (x : Profile I.G) (i : I.G.Player) (t : ℕ) (h : I.G.History) : ℝ :=
  ∏ s : Fin h.length, I.kernel x i t (h.take s) (I.G.opp i (h.get s))

/-- Evidence `Z_i^x(h) = ∑_t w_{i,t} L_{i,t}^x(h)`. -/
def Z (x : Profile I.G) (i : I.G.Player) (h : I.G.History) : ℝ :=
  ∑' t, (I.w i t : ℝ) * I.lik x i t h

/-- Posterior weight of type `t` at `h`: `w_{i,t} L_{i,t}^x(h) / Z_i^x(h)`.  The type is drawn
once per infinite episode, so the posterior at `h` is conditioned on the whole of `h`. -/
def posterior (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (t : ℕ) : ℝ :=
  (I.w i t : ℝ) * I.lik x i t h / I.Z x i h

/-- Posterior predictive law of the opponents' next joint action at `h`:
`∑_t posterior_t(h) · K_{i,t}^x(b | h)`.  It does not depend on the own action taken at `h`. -/
def pred (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (b : I.G.OppAction i) : ℝ :=
  ∑' t, I.posterior x i h t * I.kernel x i t h b

/-! ## §E  Value, deviation gap, solutions -/

/-- Finite-horizon truncation of the normalized value: expected `(1-δ) ∑_{s < N} δ^s u_i` from
`h` on, when player `i` follows the behavioral continuation `ρ` and the opponents' actions are
drawn from the posterior predictive of `μ_i^x`, re-conditioned along the simulated history.
The profile `x` inside the prior is held fixed; `ρ` changes only `i`'s own actions and thereby
the public history. -/
def VN (x : Profile I.G) (i : I.G.Player) (ρ : Strategy I.G i) : ℕ → I.G.History → ℝ
  | 0, _ => 0
  | N + 1, h =>
      ∑ a, ρ.prob h a * ∑ b, I.pred x i h b *
        ((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ)
          + (I.G.δ : ℝ) * VN x i ρ N (h ++ [I.G.join i a b]))

/-- Normalized value `V_i(ρ; μ_i^x, h) = E[(1-δ) ∑_{s ≥ 0} δ^s u_i]` from `h` on, as the
supremum (= limit, the truncations being monotone) of the finite-horizon values.  `EReal`-valued
so that the definition carries no junk convention. -/
def V (x : Profile I.G) (i : I.G.Player) (ρ : Strategy I.G i) (h : I.G.History) : EReal :=
  ⨆ N : ℕ, ((I.VN x i ρ N h : ℝ) : EReal)

/-- Optimal value `sup_ρ V_i(ρ; μ_i^x, h)` over **all** behavioral continuations. -/
def Vstar (x : Profile I.G) (i : I.G.Player) (h : I.G.History) : EReal :=
  ⨆ ρ : Strategy I.G i, I.V x i ρ h

/-- Deviation gap `d_i(x,h) = sup_ρ V_i(ρ; μ_i^x, h) − V_i(x_i; μ_i^x, h)`. -/
def d (x : Profile I.G) (i : I.G.Player) (h : I.G.History) : EReal :=
  I.Vstar x i h - I.V x i (x i) h

/-- `Sol_ε(I) = {x : ∀ i h, d_i(x,h) ≤ ε}`: all players, **all** histories. -/
def Sol (ε : ℚ) : Set (Profile I.G) :=
  {x | ∀ (i : I.G.Player) (h : I.G.History), I.d x i h ≤ (((ε : ℚ) : ℝ) : EReal)}

/-! ## §F  LOCAL-L and the stress slice -/

/-- The instance is LOCAL-`L`: every tree type carrying nonzero weight is `DTree.Local L` at every
history.  (Zero-weight slots are zero padding and are not constrained.) -/
def IsLocal (L : ℕ) : Prop :=
  ∀ (i : I.G.Player) (n : ℕ), I.w i (n + 2) ≠ 0 → ∀ h, (I.tree i n h).Local L h

end Instance

/-- Two-player binary matching pennies with discount `δ`: player 0 (row) is paid `1` on equal
actions, player 1 (column) on unequal actions. -/
def Game.IsMatchingPennies (G : Game) (δ : ℚ) : Prop :=
  ∃ hk : G.k = 2, (∀ j, G.nA j = 2) ∧ G.δ = δ ∧
    ∀ a : G.JointAction,
      G.u ⟨0, by omega⟩ a
        = (if ((a ⟨0, by omega⟩ : ℕ) = (a ⟨1, by omega⟩ : ℕ)) then 1 else 0) ∧
      G.u ⟨1, by omega⟩ a
        = (if ((a ⟨0, by omega⟩ : ℕ) = (a ⟨1, by omega⟩ : ℕ)) then 0 else 1)

/-- Membership in the stress slice with lookahead `L` and discount `δ` (contract §1, seventh
bullet, with `δ` exposed for the §4 parameter extension; `D_L` itself is `δ = 1/2`).
Exactly three types per player with weights `(1/8, 1/8, 3/4)` in the order peer, noise, tree;
the single tree type is LOCAL-`L` and uses at most eight policy samples on any branch. -/
structure Instance.InD (I : Instance) (L : ℕ) (δ : ℚ) : Prop where
  valid : I.Valid
  mp : I.G.IsMatchingPennies δ
  w0 : ∀ i, I.w i 0 = 1 / 8
  w1 : ∀ i, I.w i 1 = 1 / 8
  w2 : ∀ i, I.w i 2 = 3 / 4
  w_rest : ∀ i t, I.w i (t + 3) = 0
  isLocal : ∀ i h, (I.tree i 0 h).Local L h
  cap : ∀ i h, (I.tree i 0 h).sampleDepth ≤ 8

/-- The fixed robust tolerance `e = 1/128`. -/
def eTol : ℚ := 1 / 128

/-! ## §G  Finite codes -/

/-- Total surjective decoding `ℕ → ℚ`: `c = ⟨a, b⟩ ↦ zigzag(a) / (b + 1)`. -/
def ratOfNat (c : ℕ) : ℚ :=
  (if c.unpair.1 % 2 = 0 then ((c.unpair.1 / 2 : ℕ) : ℚ) else -(((c.unpair.1 + 1) / 2 : ℕ) : ℚ))
    / ((c.unpair.2 : ℚ) + 1)

/-- Clamp a rational into `[0,1]`. -/
def clamp01 (r : ℚ) : ℚ := max 0 (min 1 r)

theorem clamp01_mem (r : ℚ) : 0 ≤ clamp01 r ∧ clamp01 r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The list coded by a natural number (Mathlib's computable bijection `ℕ ≃ List ℕ`). -/
def listOf (c : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) c

/-- `a`-th entry of the list coded by `c`, `0` beyond its length. -/
def nth (c a : ℕ) : ℕ := (listOf c).getD a 0

/-- Code of a joint action: the list of its coordinates. -/
def codeJoint {k : ℕ} {nA : Fin k → ℕ} (a : (j : Fin k) → Fin (nA j)) : ℕ :=
  Encodable.encode (List.ofFn fun j => ((a j : ℕ)))

/-- Code of a history: the list of the codes of its joint actions. -/
def codeHist {k : ℕ} {nA : Fin k → ℕ} (h : List ((j : Fin k) → Fin (nA j))) : ℕ :=
  Encodable.encode (h.map codeJoint)

namespace Game

variable (G : Game)

/-- Total decoder of players (reduction mod `k`). -/
def decodePlayer (n : ℕ) : G.Player :=
  ⟨n % G.k, Nat.mod_lt _ (by have := G.two_le_k; omega)⟩

/-- Total decoder of actions (reduction mod `nA j`). -/
def decodeAct (j : G.Player) (n : ℕ) : G.Act j :=
  ⟨n % G.nA j, Nat.mod_lt _ (by have := G.two_le_nA j; omega)⟩

/-- Total decoder of joint actions. -/
def decodeJoint (m : ℕ) : G.JointAction := fun j => G.decodeAct j (nth m j)

/-- Total decoder of opponents' joint actions. -/
def decodeOpp (i : G.Player) (m : ℕ) : G.OppAction i := fun j => G.decodeAct j.1 (nth m j.1)

/-- Total decoder of histories. -/
def decodeHist (c : ℕ) : G.History := (listOf c).map G.decodeJoint

theorem decodeJoint_codeJoint (a : G.JointAction) : G.decodeJoint (codeJoint a) = a := by
  funext j
  apply Fin.ext
  simp [decodeJoint, decodeAct, nth, listOf, codeJoint, Nat.mod_eq_of_lt (a j).2]

theorem decodeHist_codeHist (h : G.History) : G.decodeHist (codeHist h) = h := by
  simp [decodeHist, codeHist, listOf, List.map_map, Function.comp_def, decodeJoint_codeJoint]

/-- History codes are injective: distinct histories index distinct name entries. -/
theorem codeHist_injective : Function.Injective (codeHist : G.History → ℕ) := by
  intro h h' e
  rw [← G.decodeHist_codeHist h, ← G.decodeHist_codeHist h', e]

/-- Total decoder of decision trees, with explicit fuel.  A code `c` is read as
`c % 3` (constructor tag) and the list coded by `c / 3` (arguments):

* tag 0: `leaf (decodeOpp (c/3))`;
* tag 1: `coin q lo hi` with arguments `[q, lo, hi]`, `q` clamped into `[0,1]`;
* tag 2: `sample j g kids` with arguments `[j, g, ks]`, child `a` being entry `a` of the list
  coded by `ks`.

Argument codes are strictly smaller than `c`, so fuel `c` suffices (see `decodeTree`). -/
def decodeTreeFuel (i : G.Player) : ℕ → ℕ → DTree G i
  | 0, c => DTree.leaf (G.decodeOpp i c)
  | f + 1, c =>
      if c % 3 = 0 then DTree.leaf (G.decodeOpp i (c / 3))
      else if c % 3 = 1 then
        DTree.coin (clamp01 (ratOfNat (nth (c / 3) 0))) (clamp01_mem _)
          (decodeTreeFuel i f (nth (c / 3) 1)) (decodeTreeFuel i f (nth (c / 3) 2))
      else
        DTree.sample (G.decodePlayer (nth (c / 3) 0)) (G.decodeHist (nth (c / 3) 1))
          (fun a => decodeTreeFuel i f (nth (nth (c / 3) 2) a))

/-- Total decoder of decision trees. -/
def decodeTree (i : G.Player) (c : ℕ) : DTree G i := G.decodeTreeFuel i c c

end Game

/-! ## §H  Input names and output names -/

/-- The game named by a stream.  Entry `⟨0,0⟩` is `k - 2`; entry `⟨1,j⟩` is `nA j - 2`; entry
`⟨2,⟨i, code a⟩⟩` codes the reward `u i a` (clamped into `[0,1]`); entry `⟨3,0⟩ = ⟨a,b⟩` codes
`δ = a / (a + b + 1)`.  Every stream names a valid game and every game has a name. -/
def gameOf (p : ℕ → ℕ) : Game where
  k := p (Nat.pair 0 0) + 2
  two_le_k := by omega
  nA := fun j => p (Nat.pair 1 j) + 2
  two_le_nA := fun j => by omega
  u := fun i a => clamp01 (ratOfNat (p (Nat.pair 2 (Nat.pair i (codeJoint a)))))
  u_nonneg := fun _ _ => (clamp01_mem _).1
  u_le_one := fun _ _ => (clamp01_mem _).2
  δ := ((p (Nat.pair 3 0)).unpair.1 : ℚ)
        / (((p (Nat.pair 3 0)).unpair.1 : ℚ) + ((p (Nat.pair 3 0)).unpair.2 : ℚ) + 1)
  δ_nonneg := by positivity
  δ_lt_one := by
    rw [div_lt_one (by positivity)]
    have : (0 : ℚ) ≤ ((p (Nat.pair 3 0)).unpair.2 : ℚ) := by positivity
    linarith

/-- The instance named by a stream `p` (input names are streams supplying finite data by index).
Entry `⟨4,⟨i,t⟩⟩` codes the weight `w i t`; entry `⟨5,⟨i,n⟩⟩` is the tail modulus at `n`; entry
`⟨6,⟨i,⟨n, code h⟩⟩⟩` codes the tree of type `n + 2` at history `h`.  The map is total; validity
of the named instance is the predicate `Instance.Valid`. -/
def decodeInstance (p : ℕ → ℕ) : Instance where
  G := gameOf p
  w := fun i t => ratOfNat (p (Nat.pair 4 (Nat.pair i t)))
  tailMod := fun i n => p (Nat.pair 5 (Nat.pair i n))
  tree := fun i n h =>
    (gameOf p).decodeTree i (p (Nat.pair 6 (Nat.pair i (Nat.pair n (codeHist h)))))

/-- Index of the query `(i, h, a, n)`. -/
def queryCode {G : Game} (i : G.Player) (h : G.History) (a : G.Act i) (n : ℕ) : ℕ :=
  Nat.pair i (Nat.pair (codeHist h) (Nat.pair a n))

/-- The query representation of profiles (contract §1, first bullet): `q` names `x` iff every
query `(i,h,a,n)` returns a rational within `2^{-n}` of the coordinate `x_i(a | h)` of **the same**
profile `x`.  A name answering different precisions from different profiles is not a name. -/
def NamesProfile (G : Game) (q : ℕ → ℕ) (x : Profile G) : Prop :=
  ∀ (i : G.Player) (h : G.History) (a : G.Act i) (n : ℕ),
    |((ratOfNat (q (queryCode i h a n)) : ℚ) : ℝ) - (x i).prob h a| ≤ (1 / 2 : ℝ) ^ n

/-- Cauchy names of tables `q ∈ ℝ^ℕ`: entry `⟨n,m⟩` is a rational within `2^{-m}` of `q n`. -/
def NamesTable (r : ℕ → ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ n m : ℕ, |((ratOfNat (r (Nat.pair n m)) : ℚ) : ℝ) - q n| ≤ (1 / 2 : ℝ) ^ m

/-! ## §I  Oracle-machine codes -/

/-- Codes of partial recursive functionals `(ℕ → ℕ) → (ℕ ⇀ ℕ)`: Mathlib's `Nat.Partrec.Code`
extended by one constructor `oracle` that queries the input stream. -/
inductive OCode where
  | zero : OCode
  | succ : OCode
  | left : OCode
  | right : OCode
  | oracle : OCode
  | pair : OCode → OCode → OCode
  | comp : OCode → OCode → OCode
  | prec : OCode → OCode → OCode
  | rfind' : OCode → OCode

namespace OCode

/-- Evaluation of an oracle code relative to the stream `g` (same clauses as
`Nat.Partrec.Code.eval`, plus `oracle ↦ g`). -/
def eval (g : ℕ → ℕ) : OCode → ℕ →. ℕ
  | zero => fun _ => Part.some 0
  | succ => fun n => Part.some (n + 1)
  | left => fun n => Part.some n.unpair.1
  | right => fun n => Part.some n.unpair.2
  | oracle => fun n => Part.some (g n)
  | pair cf cg => fun n => Nat.pair <$> eval g cf n <*> eval g cg n
  | comp cf cg => fun n => eval g cg n >>= eval g cf
  | prec cf cg =>
      Nat.unpaired fun a n =>
        n.rec (eval g cf a) fun y IH => do
          let i ← IH
          eval g cg (Nat.pair a (Nat.pair y i))
  | rfind' cf =>
      Nat.unpaired fun a m =>
        (Nat.rfind fun n => (fun m => m = 0) <$> eval g cf (Nat.pair a (n + m))).map (· + m)

end OCode

/-- The oracle code `c` maps the stream `p` to the (total) stream `q`. -/
def Realizes (c : OCode) (p q : ℕ → ℕ) : Prop := ∀ n, q n ∈ c.eval p n

theorem Realizes.unique {c : OCode} {p q q' : ℕ → ℕ} (h : Realizes c p q) (h' : Realizes c p q') :
    q = q' :=
  funext fun n => Part.mem_unique (h n) (h' n)

/-- The identity functional is realized by the code `oracle`. -/
theorem realizes_oracle (p : ℕ → ℕ) : Realizes OCode.oracle p p := fun n => by
  simp [OCode.eval]

/-- Interleaving of two streams: `⟨p,q⟩(2n) = p n`, `⟨p,q⟩(2n+1) = q n`. -/
def pairStream (p q : ℕ → ℕ) : ℕ → ℕ := fun n => if n % 2 = 0 then p (n / 2) else q (n / 2)

/-- Prepend one entry to a stream. -/
def consStream (c : ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => c
  | n + 1 => p n

/-! ## §J  Problems, Weihrauch reducibility, represented spaces -/

/-- A problem on names: a promise `dom` on input streams and, for each input stream, the set of
acceptable output streams.  All problems of the contract are presented in this form, relative to
the explicit representations of §G–§H. -/
structure Problem where
  dom : Set (ℕ → ℕ)
  sol : (ℕ → ℕ) → Set (ℕ → ℕ)

/-- `P ≤W Q` via the pair of oracle codes `(H, K)` — ordinary Weihrauch reducibility:

* `H` computes from each `P`-instance name `p` a `Q`-instance name `p'`;
* `Q` is called **once**, on `p'`, and `p'` must be a genuine instance (inside the promise and
  with at least one solution, so a reduction can never be vacuous through an empty instance);
* for **every** valid returned name `q'`, the postprocessor `K`, which sees the input `p` together
  with `q'`, computes a `P`-solution for `p`. -/
def ReducesVia (H K : OCode) (P Q : Problem) : Prop :=
  ∀ p ∈ P.dom, ∃ p', Realizes H p p' ∧ p' ∈ Q.dom ∧ (Q.sol p').Nonempty ∧
    ∀ q' ∈ Q.sol p', ∃ q, Realizes K (pairStream p q') q ∧ q ∈ P.sol p

/-- Ordinary Weihrauch reducibility `P ≤W Q`. -/
def WeihrauchReducible (P Q : Problem) : Prop := ∃ H K : OCode, ReducesVia H K P Q

@[inherit_doc] scoped infix:50 " ≤W " => WeihrauchReducible

/-- Weihrauch equivalence. -/
def WeihrauchEquiv (P Q : Problem) : Prop := P ≤W Q ∧ Q ≤W P

@[inherit_doc] scoped infix:50 " ≡W " => WeihrauchEquiv

namespace Problem

/-- The nonempty promise of a problem (contract §1, last bullet: "classify selection on the
nonempty promise"): the same solutions, on the promised instances that have at least one. -/
def onNonempty (P : Problem) : Problem where
  dom := {p | p ∈ P.dom ∧ (P.sol p).Nonempty}
  sol := P.sol

end Problem

/-- Genuine non-reducibility `P ≰W Q`: there is no reduction to `Q` even from the instances of `P`
that have a solution.  A bare `¬ P ≤W Q` would hold as soon as one promised instance of `P` had no
solution (an "empty-class win", forbidden by contract §1); this form cannot be won that way.  When
`P` is total on its promise it is equivalent to `¬ P ≤W Q`. -/
def NotWeihrauchReducible (P Q : Problem) : Prop := ¬ P.onNonempty ≤W Q

@[inherit_doc] scoped infix:50 " ≰W " => NotWeihrauchReducible

/-- Strict Weihrauch reducibility: `P ≤W Q` and genuinely `Q ≰W P`. -/
def WeihrauchStrict (P Q : Problem) : Prop := P ≤W Q ∧ Q ≰W P

@[inherit_doc] scoped infix:50 " <W " => WeihrauchStrict

namespace Problem

/-- Uniform computability: one oracle code solves every instance in the promise. -/
def Computable (P : Problem) : Prop :=
  ∃ c : OCode, ∀ p ∈ P.dom, ∃ q, Realizes c p q ∧ q ∈ P.sol p

/-- Every computable instance in the promise that has a solution at all has a computable solution
(non-uniformly). -/
def ComputablePointsSolvable (P : Problem) : Prop :=
  ∀ p ∈ P.dom, _root_.Computable p → (P.sol p).Nonempty → ∃ q ∈ P.sol p, _root_.Computable q

/-- There is an ordinary computable instance in the promise that **has a solution** and all of
whose solutions are noncomputable.  (Without the nonemptiness clause an instance with no solution
would be a witness: an empty-class win.)  This is the exact negation of
`ComputablePointsSolvable`. -/
def HasComputableInstanceWithoutComputableSolution (P : Problem) : Prop :=
  ∃ p ∈ P.dom, _root_.Computable p ∧ (P.sol p).Nonempty ∧ ∀ q ∈ P.sol p, ¬ _root_.Computable q

/-- Totality on the promise: every promised instance has a solution. -/
def Total (P : Problem) : Prop := ∀ p ∈ P.dom, (P.sol p).Nonempty

/-- Parallelization `P̂`: countably many instances at once, row `n` of a stream `p` being
`fun m => p ⟨n,m⟩`. -/
def parallelize (P : Problem) : Problem where
  dom := {p | ∀ n, (fun m => p (Nat.pair n m)) ∈ P.dom}
  sol := fun p => {q | ∀ n, (fun m => q (Nat.pair n m)) ∈ P.sol (fun m => p (Nat.pair n m))}

/-- Restriction of the promise. -/
def restrict (P : Problem) (D : Set (ℕ → ℕ)) : Problem where
  dom := P.dom ∩ D
  sol := P.sol

/-- Binary product `P × Q`: one instance of each, interleaved (`p (2n)` is the `P`-part,
`p (2n+1)` the `Q`-part), and one solution of each, interleaved the same way. -/
def prod (P Q : Problem) : Problem where
  dom := {p | (fun n => p (2 * n)) ∈ P.dom ∧ (fun n => p (2 * n + 1)) ∈ Q.dom}
  sol := fun p => {q | (fun n => q (2 * n)) ∈ P.sol (fun n => p (2 * n)) ∧
    (fun n => q (2 * n + 1)) ∈ Q.sol (fun n => p (2 * n + 1))}

end Problem

/-- A represented space: a naming relation between streams and points. -/
structure RepSpace (X : Type) where
  names : (ℕ → ℕ) → X → Prop

/-- Names determine points. -/
def RepSpace.SingleValued {X : Type} (R : RepSpace X) : Prop :=
  ∀ p x y, R.names p x → R.names p y → x = y

/-- Every point has a name. -/
def RepSpace.Surjective {X : Type} (R : RepSpace X) : Prop := ∀ x, ∃ p, R.names p x

/-- A partial multivalued map between point sets ("a represented service"). -/
structure MVProblem (X Y : Type) where
  dom : Set X
  sol : X → Set Y

/-- The problem on names induced by a multivalued map between represented spaces. -/
def MVProblem.toProblem {X Y : Type} (RX : RepSpace X) (RY : RepSpace Y) (f : MVProblem X Y) :
    Problem where
  dom := {p | ∃ x, RX.names p x ∧ x ∈ f.dom}
  sol := fun p => {q | ∃ x y, RX.names p x ∧ x ∈ f.dom ∧ RY.names q y ∧ y ∈ f.sol x}

/-- Baire space represented by the identity. -/
def baireRep : RepSpace (ℕ → ℕ) := ⟨fun p x => x = p⟩

/-- Instances represented by the total decoder `decodeInstance`. -/
def instanceRep : RepSpace Instance := ⟨fun p I => I = decodeInstance p⟩

/-- Profiles of a fixed game under the query representation. -/
def profileRep (G : Game) : RepSpace (Profile G) := ⟨NamesProfile G⟩

/-- Real tables under the Cauchy representation. -/
def tableRep : RepSpace (ℕ → ℝ) := ⟨NamesTable⟩

/-! ## §K  Reference problems -/

/-- Membership names of sets of binary strings: `σ ∈ T ↔ p (code σ) = 1`. -/
def binTreeRep : RepSpace (Set (List Bool)) :=
  ⟨fun p T => T = {σ | p (Encodable.encode σ) = 1}⟩

/-- Names of infinite binary sequences: `q n = 1` if `f n`, else `0`. -/
def cantorRep : RepSpace (ℕ → Bool) := ⟨fun q f => ∀ n, q n = if f n then 1 else 0⟩

/-- Weak Kőnig's lemma as a multivalued map: an infinite prefix-closed binary tree `T` is mapped to
any infinite path through it. -/
def WKLmv : MVProblem (Set (List Bool)) (ℕ → Bool) where
  dom := {T | (∀ σ τ : List Bool, σ <+: τ → τ ∈ T → σ ∈ T) ∧ T.Infinite}
  sol := fun T => {f | ∀ n : ℕ, (List.ofFn fun i : Fin n => f i) ∈ T}

/-- WKL as a represented task: membership name in, name of any infinite path out. -/
def WKL : Problem := WKLmv.toProblem binTreeRep cantorRep

/-- Domain MAIN: all names of valid instances (arbitrary histories `g` in policy queries). -/
def MAIN : Set (ℕ → ℕ) := {p | (decodeInstance p).Valid}

/-- Domain LOCAL-`L`. -/
def LOCAL (L : ℕ) : Set (ℕ → ℕ) :=
  {p | (decodeInstance p).Valid ∧ (decodeInstance p).IsLocal L}

/-- The stress slice with discount `δ` (parameter extension of `D_L`). -/
def Dδ (L : ℕ) (δ : ℚ) : Set (ℕ → ℕ) := {p | (decodeInstance p).InD L δ}

/-- The fixed stress slice `D_L` (`δ = 1/2`). -/
def D (L : ℕ) : Set (ℕ → ℕ) := Dδ L (1 / 2)

theorem Dδ_mono {L L' : ℕ} (hL : L ≤ L') (δ : ℚ) : Dδ L δ ⊆ Dδ L' δ := fun _ hp =>
  { hp with isLocal := fun i h => DTree.Local.mono hL (hp.isLocal i h) }

/-- `D_0 ⊆ D_1`. -/
theorem D_zero_subset_D_one : D 0 ⊆ D 1 := Dδ_mono (Nat.zero_le 1) _

theorem Dδ_subset_LOCAL (L : ℕ) (δ : ℚ) : Dδ L δ ⊆ LOCAL L := by
  intro p hp
  refine ⟨hp.valid, ?_⟩
  intro i n hn h
  cases n with
  | zero => exact hp.isLocal i h
  | succ m => exact absurd (hp.w_rest i m) hn

theorem LOCAL_subset_MAIN (L : ℕ) : LOCAL L ⊆ MAIN := fun _ hp => hp.1

/-- `D_1 ⊆ MAIN` (indeed every `D_L`, for every discount). -/
theorem Dδ_subset_MAIN (L : ℕ) (δ : ℚ) : Dδ L δ ⊆ MAIN := fun _ hp => hp.valid

/-- The selection problem `Sol_ε` on the domain `D`: an instance name is mapped to any name of any
single profile in `Sol_ε` of the named instance.  The promise is `D` alone — existence of a
solution is **not** part of the promise. -/
def SolProblem (D : Set (ℕ → ℕ)) (ε : ℚ) : Problem where
  dom := D
  sol := fun p =>
    {q | ∃ x ∈ (decodeInstance p).Sol ε, NamesProfile (decodeInstance p).G q x}

/-- The tolerance supplied at position `0` of a stream. -/
def epsOf (r : ℕ → ℕ) : ℚ := ratOfNat (r 0)

/-- The stream after position `0`. -/
def tailStream (r : ℕ → ℕ) : ℕ → ℕ := fun n => r (n + 1)

/-- `Sol_ε` uniformly in the rational tolerance `0 ≤ ε ≤ e` (zero included): the input stream
is a tolerance code followed by an instance name. -/
def SolProblemU (D : Set (ℕ → ℕ)) : Problem where
  dom := {r | 0 ≤ epsOf r ∧ epsOf r ≤ eTol ∧ tailStream r ∈ D}
  sol := fun r => (SolProblem D (epsOf r)).sol (tailStream r)

/-- `Sol_ε` uniformly in the rational tolerance `0 < ε ≤ e` (the input format of C). -/
def SolProblemUpos (D : Set (ℕ → ℕ)) : Problem where
  dom := {r | 0 < epsOf r ∧ epsOf r ≤ eTol ∧ tailStream r ∈ D}
  sol := fun r => (SolProblem D (epsOf r)).sol (tailStream r)

/-- The decision problem of emptiness of `Sol_ε` on the original domain `D`:
answer `1` if `Sol_ε` is empty and `0` otherwise. -/
def EmptinessProblem (D : Set (ℕ → ℕ)) (ε : ℚ) : Problem where
  dom := D
  sol := fun p => {q | q 0 ≤ 1 ∧ (q 0 = 1 ↔ (decodeInstance p).Sol ε = ∅)}

/-- The nonempty promise inside a domain, at the level of profiles.  (Targets use
`Problem.onNonempty`, which asks for a *named* solution; the two agree once every profile is shown
to have a name, target `SRepresentationStatement`.) -/
def nonemptyPromise (D : Set (ℕ → ℕ)) (ε : ℚ) : Set (ℕ → ℕ) :=
  {p | p ∈ D ∧ ((decodeInstance p).Sol ε).Nonempty}

/-- A binary rational sample circuit (RO-total, contract §3.1), presented as a finite decision
tree: Boolean leaves, rational coins, and gates drawing a **fresh** `Bernoulli(q m)` sample at a
named index `m` (any index, including the circuit's own). -/
inductive BCircuit where
  | leaf (b : Bool) : BCircuit
  | coin (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) (lo hi : BCircuit) : BCircuit
  | sample (m : ℕ) (lo hi : BCircuit) : BCircuit

namespace BCircuit

/-- `Pr[M(q) = 1]`. -/
def acc (q : ℕ → ℝ) : BCircuit → ℝ
  | leaf b => if b then 1 else 0
  | coin r _ lo hi => (1 - (r : ℝ)) * acc q lo + (r : ℝ) * acc q hi
  | sample m lo hi => (1 - q m) * acc q lo + q m * acc q hi

/-- Maximal number of samples in one execution. -/
def sampleDepth : BCircuit → ℕ
  | leaf _ => 0
  | coin _ _ lo hi => max (sampleDepth lo) (sampleDepth hi)
  | sample _ lo hi => 1 + max (sampleDepth lo) (sampleDepth hi)

/-- Total decoder with fuel: tag `c % 3`, arguments the list coded by `c / 3`
(`leaf`: bit `(c/3) % 2`; `coin`: `[r, lo, hi]`; `sample`: `[m, lo, hi]`). -/
def decodeFuel : ℕ → ℕ → BCircuit
  | 0, c => leaf (c % 2 = 1)
  | f + 1, c =>
      if c % 3 = 0 then leaf ((c / 3) % 2 = 1)
      else if c % 3 = 1 then
        coin (clamp01 (ratOfNat (nth (c / 3) 0))) (clamp01_mem _)
          (decodeFuel f (nth (c / 3) 1)) (decodeFuel f (nth (c / 3) 2))
      else
        sample (nth (c / 3) 0) (decodeFuel f (nth (c / 3) 1)) (decodeFuel f (nth (c / 3) 2))

/-- Total decoder of circuits. -/
def decode (c : ℕ) : BCircuit := decodeFuel c c

end BCircuit

/-- Circuit `M_n` of an RO-total input stream. -/
def roCircuit (s : ℕ → ℕ) (n : ℕ) : BCircuit := BCircuit.decode (s (2 * n))

/-- Threshold `t_n ∈ [0,1]` of an RO-total input stream. -/
def roThreshold (s : ℕ → ℕ) (n : ℕ) : ℚ := clamp01 (ratOfNat (s (2 * n + 1)))

/-- The table `q ∈ [0,1]^ℕ` is a legal RO-total answer for the input `s`:
`Pr[M_n(q)=1] > t_n ⇒ q_n = 1`, `Pr[M_n(q)=1] < t_n ⇒ q_n = 0`, anything at equality. -/
def ROConsistent (s : ℕ → ℕ) (q : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ q n ∧ q n ≤ 1) ∧
  ∀ n, (((roThreshold s n : ℚ) : ℝ) < (roCircuit s n).acc q → q n = 1) ∧
       ((roCircuit s n).acc q < ((roThreshold s n : ℚ) : ℝ) → q n = 0)

/-- RO-total: from a stream of circuits and thresholds, output a Cauchy name of **one**
consistent table. -/
def ROTotal : Problem where
  dom := Set.univ
  sol := fun s => {r | ∃ q, ROConsistent s q ∧ NamesTable r q}

/-- RO-total restricted to fan-in at most eight samples per execution (the declared fragment). -/
def ROTotal8 : Problem := ROTotal.restrict {s | ∀ n, (roCircuit s n).sampleDepth ≤ 8}

/-! ## §L  Admissibility conditions for the constructive family -/

/-- A two-player nonconstant general-sum stage game in which both players can change each other's
rewards and have conflicting strict preferences somewhere:

* two players;
* the reward sum is not constant (general-sum) and each player's reward is nonconstant;
* each player has a unilateral change of own action that changes the *other* player's reward;
* there are joint actions `a, a'` with `u_0 a < u_0 a'` and `u_1 a' < u_1 a`. -/
def Game.IsGeneralSumConflict (G : Game) : Prop :=
  ∃ hk : G.k = 2,
    (¬ ∃ c : ℚ, ∀ a, G.u ⟨0, by omega⟩ a + G.u ⟨1, by omega⟩ a = c) ∧
    (∀ i : G.Player, ∃ a a', G.u i a ≠ G.u i a') ∧
    (∀ i j : G.Player, i ≠ j → ∃ (a : G.JointAction) (ai : G.Act i),
        G.u j a ≠ G.u j (Function.update a i ai)) ∧
    (∃ a a', G.u ⟨0, by omega⟩ a < G.u ⟨0, by omega⟩ a' ∧
        G.u ⟨1, by omega⟩ a' < G.u ⟨1, by omega⟩ a)

/-- Lean-checkable necessary conditions on a constructive family `F` of instance names
(contract §5 C, second paragraph, first two sentences): inside MAIN, containing matching pennies
and one fixed general-sum conflict stage game at **every** rational discount `δ ∈ [1/2, 1)`.
These are necessary conditions only.  The generator language and its structural parameter are
`GenLang` (§O); the no-finite-state subfamily, the failure of stage-wise equilibria and the paired
obstruction are conjuncts of the C targets; unbounded description complexity, the cycle condition
and resource bounds are separate ledger rows. -/
def CAdmissible (F : Set (ℕ → ℕ)) : Prop :=
  F ⊆ MAIN ∧
  (∀ δ : ℚ, 1 / 2 ≤ δ → δ < 1 → ∃ p ∈ F, (decodeInstance p).G.IsMatchingPennies δ) ∧
  (∃ G₀ : Game, G₀.IsGeneralSumConflict ∧
    ∀ (δ : ℚ) (h0 : 1 / 2 ≤ δ) (h1 : δ < 1),
      ∃ p ∈ F, (decodeInstance p).G = G₀.withδ δ (le_trans (by norm_num) h0) h1)

/-! ## §M  Auxiliary notions used by targets -/

/-- A pure (deterministic) behavioral strategy: a point mass at every history. -/
def Strategy.IsPure {G : Game} {i : G.Player} (σ : Strategy G i) : Prop :=
  ∀ h, ∃ a, σ.prob h a = 1

/-- A finite-state behavioral realization of a strategy: a finite automaton reading the public
history one joint action at a time, whose current state determines the action distribution. -/
def Strategy.FiniteState {G : Game} {i : G.Player} (σ : Strategy G i) : Prop :=
  ∃ (n : ℕ) (s₀ : Fin n) (step : Fin n → G.JointAction → Fin n) (out : Fin n → G.Act i → ℝ),
    ∀ h : G.History, σ.prob h = out (h.foldl step s₀)

/-- A profile has a finite-state behavioral realization iff every player's strategy has one. -/
def Profile.FiniteState {G : Game} (x : Profile G) : Prop := ∀ i, (x i).FiniteState

namespace Instance

variable (I : Instance)

/-- Optimal one-step action value
`Q*_i(a; x, h) = ∑_b pred(b | h) · [(1-δ) u_i(a,b) + δ · sup_ρ V_i(ρ; μ_i^x, h·(a,b))]`.
The optimal continuation value is read through `EReal.toReal`; that it is a real number in
`[0,1]` on valid instances is part of target `SGapStatement`/`SValueStatement`. -/
def Qstar (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (a : I.G.Act i) : ℝ :=
  ∑ b, I.pred x i h b *
    ((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ)
      + (I.G.δ : ℝ) * (I.Vstar x i (h ++ [I.G.join i a b])).toReal)

/-- One-step residual `r_i(x,h) = max_a Q*_i(a; x, h) − ∑_a x_i(a | h) Q*_i(a; x, h)`. -/
def residual (x : Profile I.G) (i : I.G.Player) (h : I.G.History) : ℝ :=
  (⨆ a, I.Qstar x i h a) - ∑ a, (x i).prob h a * I.Qstar x i h a

end Instance

/-! ## §N  The catalogue of calibration problems

Contract §2, §4 and §6 ask for degrees "using an independent calibration problem" and forbid a
service "defined by a GoT solution, BR selector, residual zero set or reformulation of the input".
Every degree target therefore takes its calibration from the closed catalogue `Cal` below: standard
problems of computable analysis and choice, defined here without any reference to games,
instances, profiles or `Sol`, and closed under parallelization and binary product.  A target can
not be instantiated with the problem it classifies, because that problem is not a `Cal` term. -/

/-- The identity problem (the degree of the computable problems with a computable instance). -/
def idProblem : Problem := ⟨Set.univ, fun p => {p}⟩

/-- LPO: answer `0` if the input stream is identically zero and `1` otherwise. -/
def LPO : Problem :=
  ⟨Set.univ, fun p => {q | (q 0 = 0 ∧ ∀ n, p n = 0) ∨ (q 0 = 1 ∧ ∃ n, p n ≠ 0)}⟩

/-- Closed choice on `ℕ` (`C_ℕ`): the input enumerates the complement of a nonempty set
(`n` is enumerated when `n + 1` occurs in the stream); output any `n` that is never enumerated. -/
def closedChoiceNat : Problem :=
  ⟨{p | ∃ n, ∀ m, p m ≠ n + 1}, fun p => {q | ∀ m, p m ≠ q 0 + 1}⟩

/-- Closed choice on `{0, …, k-1}` (`C_k`); `C_2` is LLPO. -/
def closedChoiceFin (k : ℕ) : Problem :=
  ⟨{p | ∃ n, n < k ∧ ∀ m, p m ≠ n + 1}, fun p => {q | q 0 < k ∧ ∀ m, p m ≠ q 0 + 1}⟩

/-- The closed subset of `[0,1]^n` named by `p`: the cube minus the open rational boxes
`∏_i (lo_i, hi_i)`, where box `k` has `lo_i = ratOfNat (nth (p k) (2i))` and
`hi_i = ratOfNat (nth (p k) (2i+1))`.  (A box with some `lo_i ≥ hi_i` is empty.) -/
def ccSet (n : ℕ) (p : ℕ → ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ k, ¬ ∀ i : Fin n, ((ratOfNat (nth (p k) (2 * i)) : ℚ) : ℝ) < x i ∧
      x i < ((ratOfNat (nth (p k) (2 * i + 1)) : ℚ) : ℝ)}

/-- Connected choice `CC_n` on `[0,1]^n` (Brattka–Le Roux–Miller–Pauly): from an enumeration of
open rational boxes whose complement in the cube is nonempty and connected, output a Cauchy name of
a point of the complement.  `CC_1` is the intermediate value theorem; `CC_n` is Brouwer's fixed
point theorem in dimension `n`. -/
def connectedChoice (n : ℕ) : Problem :=
  ⟨{p | IsConnected (ccSet n p)},
    fun p => {q | ∃ x ∈ ccSet n p, ∀ (i : Fin n) (m : ℕ),
      |((ratOfNat (q (Nat.pair i m)) : ℚ) : ℝ) - x i| ≤ (1 / 2 : ℝ) ^ m}⟩

/-- `lim` on Baire space: row `m` of the input is `fun n => p ⟨m,n⟩`; the rows converge
(coordinatewise eventually constant) and the output is their limit. -/
def limProblem : Problem :=
  ⟨{p | ∀ n, ∃ N, ∀ m, N ≤ m → p (Nat.pair m n) = p (Nat.pair N n)},
    fun p => {q | ∀ n, ∃ N, ∀ m, N ≤ m → p (Nat.pair m n) = q n}⟩

/-- Catalogue of calibration problems: base problems and the closure under parallelization and
binary product. -/
inductive Cal where
  /-- the identity (computable degree) -/
  | id : Cal
  /-- LPO -/
  | lpo : Cal
  /-- closed choice on `ℕ` -/
  | cN : Cal
  /-- closed choice on `k` points (`cfin 2` is LLPO) -/
  | cfin (k : ℕ) : Cal
  /-- connected choice on `[0,1]^n` -/
  | cc (n : ℕ) : Cal
  /-- weak Kőnig's lemma -/
  | wkl : Cal
  /-- the limit operator -/
  | lim : Cal
  /-- parallelization -/
  | par (c : Cal) : Cal
  /-- binary product -/
  | prod (c d : Cal) : Cal

/-- The problem denoted by a catalogue term. -/
def Cal.problem : Cal → Problem
  | .id => idProblem
  | .lpo => LPO
  | .cN => closedChoiceNat
  | .cfin k => closedChoiceFin k
  | .cc n => connectedChoice n
  | .wkl => WKL
  | .lim => limProblem
  | .par c => c.problem.parallelize
  | .prod c d => c.problem.prod d.problem

/-! ## §O  Generator languages, stage equilibria, constant profiles -/

/-- A generator language with natural-number structural parameters (contract §5 C: "syntactically
specified family", "a structural parameter of the same generator language").

* `gameOK` and `weightOK` are the declared restrictions on the stage game and on the prior weights.
  They do **not** depend on the parameters, so a relaxation keeps them fixed and cannot bring in an
  unrelated game.
* `treeOK θ G i n h t` is the condition on the tree `t` of player `i`'s type `n + 2` at history
  `h`.  It sees one tree at a time, so it cannot be a promise about solutions of the instance. -/
structure GenLang where
  /-- number of structural parameters -/
  arity : ℕ
  gameOK : Game → Prop
  weightOK : (G : Game) → (G.Player → ℕ → ℚ) → Prop
  treeOK : (Fin arity → ℕ) → (G : Game) → (i : G.Player) → ℕ → G.History → DTree G i → Prop

namespace GenLang

/-- The family of instance names generated at parameter `θ`: valid instances whose game and
weights meet the fixed restrictions and each of whose positive-weight tree types meets `treeOK θ`
at every history.  Always inside `MAIN`. -/
def Fam (𝓛 : GenLang) (θ : Fin 𝓛.arity → ℕ) : Set (ℕ → ℕ) :=
  {p | (decodeInstance p).Valid ∧ 𝓛.gameOK (decodeInstance p).G ∧
    𝓛.weightOK (decodeInstance p).G (decodeInstance p).w ∧
    ∀ (i : (decodeInstance p).G.Player) (n : ℕ), (decodeInstance p).w i (n + 2) ≠ 0 →
      ∀ h, 𝓛.treeOK θ (decodeInstance p).G i n h ((decodeInstance p).tree i n h)}

theorem Fam_subset_MAIN (𝓛 : GenLang) (θ : Fin 𝓛.arity → ℕ) : 𝓛.Fam θ ⊆ MAIN := fun _ hp => hp.1

/-- `θ'` relaxes `θ` in exactly one structural parameter: one coordinate strictly increases and
every other coordinate is unchanged. -/
def Relaxes (𝓛 : GenLang) (θ θ' : Fin 𝓛.arity → ℕ) : Prop :=
  ∃ j, θ j < θ' j ∧ ∀ j', j' ≠ j → θ' j' = θ j'

end GenLang

/-- Expected stage reward of player `i` when the players randomize independently according to
`σ`. -/
def Game.stagePayoff (G : Game) (i : G.Player) (σ : (j : G.Player) → G.Act j → ℝ) : ℝ :=
  ∑ a : G.JointAction, (∏ j, σ j (a j)) * (G.u i a : ℝ)

/-- `σ` is a mixed Nash equilibrium of the stage game. -/
def Game.IsStageNash (G : Game) (σ : (j : G.Player) → G.Act j → ℝ) : Prop :=
  (∀ j a, 0 ≤ σ j a) ∧ (∀ j, ∑ a, σ j a = 1) ∧
  ∀ (i : G.Player) (τ : G.Act i → ℝ), (∀ a, 0 ≤ τ a) → ∑ a, τ a = 1 →
    G.stagePayoff i (Function.update σ i τ) ≤ G.stagePayoff i σ

/-- The profile solves the stage games independently: at every history the players' distributions
form a stage Nash equilibrium (possibly a different one at each history). -/
def Profile.IsStagewiseNash {G : Game} (x : Profile G) : Prop :=
  ∀ h : G.History, G.IsStageNash fun j => (x j).prob h

/-- A constant profile: the same distributions at every history. -/
def Profile.IsConstant {G : Game} (x : Profile G) : Prop :=
  ∀ (i : G.Player) (h h' : G.History), (x i).prob h = (x i).prob h'

end P4
