import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value
import Library.P4.Model.OracleCodes
import Library.P4.Model.WeihrauchPreorder
import Library.P4.Model.Representations
import Library.P4.Model.Bellman
import Library.P4.Upper.Existence
import Library.P4.Constructive.Registration
import Library.P4.Hard.MainHardness
import Library.P4.Hard.WKLNotComputable


namespace P4.PairedObstruction

/-!
# PairedObstruction — the paired obstruction of gate C on the registered relaxation

The generator language `L`, the constructive parameter `θ = (0, 1, 2)` and the relaxed parameter
`θ' = (56, 1, 2)` are the registered objects of row C.24.  They are **imported** from
`Library/P4/Constructive/Registration.lean`, where their full names are `P4.Registration.Spec.GenLangC.L`, `.θ`,
`.θ'`; nothing of the registration is restated or changed here.

`CObstructionStatement L θ θ'` is the frozen target of `Library/P4/Targets.lean`, unchanged.
One sharper statement is added as a conjunct (`CObsConstantStatement`); two more are defined
only as an optional route and are not part of the target.  All three live on `HalfFam`,
the members of the relaxed family whose game is matching pennies with discount `1/2` — inside the
declared discount range `[1/2, 1)` of the constructive family, not at `δ = 0`.

* `CObsRelayStatement`: one encoder and one decoder reduce `WKL` to `Sol_ε` on `HalfFam` for every
  rational tolerance `0 ≤ ε ≤ 1/128` at once.
* `CObsUniformStatement`: `WKL ≤W SolProblemUpos (L.Fam θ')`, the reduction in the input format of
  gate C; with the Library theorem `HardnessTransferStatement` it gives the non-computability
  conjunct of the frozen statement, on the nonempty promise.
* `CObsConstantStatement`: a member of `HalfFam` that has a `1/128`-solution and no constant one.
-/

open P4 P4.Registration.Spec.GenLangC

/-- The members of the relaxed family `L.Fam θ'` whose game is matching pennies with discount
`1/2`.  A subset of the registered relaxed family, cut out by a condition on the game alone. -/
def HalfFam : Set (ℕ → ℕ) :=
  {p | p ∈ L.Fam θ' ∧ (decodeInstance p).G.IsMatchingPennies (1 / 2)}

/-- One encoder `H` and one decoder `K` reduce WKL to `Sol_ε` on `HalfFam` for every rational
tolerance `0 ≤ ε ≤ 1/128` simultaneously.  (`ReducesVia` requires the encoded instance to lie in
`HalfFam` and to have a named solution, and the decoder to succeed on **every** named solution.) -/
def CObsRelayStatement : Prop :=
  ∃ H K : OCode, ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → ReducesVia H K WKL (SolProblem HalfFam ε)

/-- WKL reduces to the selection problem of the relaxed family in the input format of gate C
(a tolerance code `0 < ε ≤ 1/128` followed by an instance name). -/
def CObsUniformStatement : Prop := WKL ≤W SolProblemUpos (L.Fam θ')

/-- C.26 at the declared discount: a member of `HalfFam` that has a `1/128`-solution and on which
no constant profile is a `1/128`-solution. -/
def CObsConstantStatement : Prop :=
  ∃ p ∈ HalfFam, ((decodeInstance p).Sol eTol).Nonempty ∧
    ∀ x : Profile (decodeInstance p).G, x.IsConstant → x ∉ (decodeInstance p).Sol eTol

/-- The paired obstruction: the frozen `CObstructionStatement L θ θ'` (C.16, C.26) and C.26 at
discount `1/2`.  `CObsRelayStatement` and `CObsUniformStatement` above are **not** conjuncts: they
name one route to the non-computability conjunct (see `informal.md`); a prover may use them or
the finite-use diagonal. -/
def CObsStatement : Prop :=
  CObstructionStatement L θ θ' ∧ CObsConstantStatement

namespace Proof

open Encodable
open P4.MainHardness.Proof
open P4.Representations.Proof (branchCode branch_child branch_mod branch_div
  decode_encTree_fuel decode_encTree encTree encOpp clamp_eq nth_encode)
open scoped BigOperators

abbrev G := (P4.MainHardness.Proof.encoded (fun _ => 0)).G

def weightCode : ℕ → ℕ
  | 0 | 1 => Nat.pair 2 15
  | 2 => Nat.pair 14 7
  | _ => 0

def copyCode (i h : ℕ) : ℕ :=
  if i = 0 then branchCode 2 1 h (encode [leafCode false, leafCode true])
  else branchCode 2 0 h (encode [3 * encode ([0, 0] : List ℕ), 3 * encode ([1, 0] : List ℕ)])

def treeCode (F : ℕ → ℕ) (i h : ℕ) : ℕ :=
  if i = 0 then
    branchCode 1 (Nat.pair 14 7) (branchCode 1 (Nat.pair 2 3) (copyCode i h) 0) (F h)
  else branchCode 1 0 (copyCode i h) 0

def name (F : ℕ → ℕ) (n : ℕ) : ℕ :=
  let (field, arg) := n.unpair
  match field with
  | 2 => payoffCode arg.unpair.1 arg.unpair.2
  | 3 => Nat.pair 1 0
  | 4 => weightCode arg.unpair.2
  | 5 => 3
  | 6 => treeCode F arg.unpair.1 arg.unpair.2.unpair.2
  | _ => 0

abbrev I (F : ℕ → ℕ) := buildInstance (name F) G

theorem gameOf_name (F : ℕ → ℕ) : gameOf (name F) = G := by
  change buildGame (name F) 0 (fun j => name F (Nat.pair 1 j)) =
    buildGame (encoder (fun _ => 0)) 0 (fun _ => 0)
  have hn : (fun j : Fin (0 + 2) => name F (Nat.pair 1 j)) = fun _ => 0 := by
    funext j; simp [name]
  rw [hn]
  have hu : ∀ n, name F (Nat.pair 2 n) = encoder (fun _ => 0) (Nat.pair 2 n) := by
    intro n; simp [name, encoder]
  have hd : name F (Nat.pair 3 0) = encoder (fun _ => 0) (Nat.pair 3 0) := by
    simp [name, encoder]
  simp only [buildGame, gameOf, hu, hd]

theorem decode_name (F : ℕ → ℕ) : decodeInstance (name F) = I F :=
  congrArg (buildInstance (name F)) (gameOf_name F)

theorem weight (F : ℕ → ℕ) (i : G.Player) (t : ℕ) :
    (I F).w i t = ratOfNat (weightCode t) := by
  change ratOfNat (name F (Nat.pair 4 (Nat.pair i t))) = _
  simp [name]

@[simp] theorem weight_peer (F : ℕ → ℕ) (i : G.Player) : (I F).w i 0 = 1 / 16 := by
  rw [weight]; norm_num [weightCode, ratOfNat]
@[simp] theorem weight_noise (F : ℕ → ℕ) (i : G.Player) : (I F).w i 1 = 1 / 16 := by
  rw [weight]; norm_num [weightCode, ratOfNat]
@[simp] theorem weight_tree (F : ℕ → ℕ) (i : G.Player) : (I F).w i 2 = 7 / 8 := by
  rw [weight]; norm_num [weightCode, ratOfNat]
@[simp] theorem weight_tail (F : ℕ → ℕ) (i : G.Player) (t : ℕ) : (I F).w i (t + 3) = 0 := by
  rw [weight]; norm_num [weightCode, ratOfNat, Nat.unpair_zero]

theorem valid (F : ℕ → ℕ) : (I F).Valid := by
  constructor
  · intro i t
    rcases t with _ | _ | _ | t
    · rw [weight_peer]; norm_num
    · rw [weight_noise]; norm_num
    · rw [weight_tree]; norm_num
    · change 0 ≤ (I F).w i (t + 3)
      rw [weight_tail]
  · intro i
    have hs : HasSum (fun t => ((I F).w i t : ℝ))
        (∑ t ∈ Finset.range 3, ((I F).w i t : ℝ)) :=
      hasSum_sum_of_ne_finset_zero (by
        intro t ht
        have h : 3 ≤ t := by simpa using ht
        obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_comm, weight_tail]
        norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
    change HasSum (fun t => ((I F).w i t : ℝ))
      (((I F).w i 0 : ℝ) + ((I F).w i 1 : ℝ) + ((I F).w i 2 : ℝ)) at hs
    rw [weight_peer, weight_noise, weight_tree] at hs
    convert hs using 1
    norm_num
  · intro i
    rw [weight_peer]
  · intro i
    rw [weight_noise]
  · intro i
    rw [tsum_eq_single 0]
    · change (1/16 : ℝ) ≤ ((I F).w i 2 : ℝ)
      rw [weight_tree]
      norm_num
    · intro t ht
      cases t with
      | zero => contradiction
      | succ t => exact_mod_cast weight_tail F i t
  · intro i n
    have ht : (I F).tailMod i n = 3 := by
      change name F (Nat.pair 5 (Nat.pair i n)) = _
      simp [name]
    rw [ht]
    have hz : (fun t => ((I F).w i (t + 3) : ℝ)) = fun _ => 0 := by
      funext t
      rw [weight_tail]
      norm_num
    rw [hz, tsum_zero]
    positivity

theorem game_ok : gameOK G := by
  refine ⟨rfl, fun _ => by change 2 ≤ 3; decide, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a00 a01 a10 a11 h00 h00' h01 h01' h10 h10' h11 h11'
    change Fin 2 at i
    fin_cases i <;>
      rw [P4.MainHardness.Proof.payoff, P4.MainHardness.Proof.payoff,
        P4.MainHardness.Proof.payoff, P4.MainHardness.Proof.payoff]
    · change (a00 0).val = 0 at h00
      change (a00 1).val = 0 at h00'
      change (a01 0).val = 0 at h01
      change (a01 1).val = 1 at h01'
      change (a10 0).val = 1 at h10
      change (a10 1).val = 0 at h10'
      change (a11 0).val = 1 at h11
      change (a11 1).val = 1 at h11'
      simp [h00, h00', h01, h01', h10, h10', h11, h11']
    · change (a00 1).val = 0 at h00
      change (a00 0).val = 0 at h00'
      change (a01 1).val = 0 at h01
      change (a01 0).val = 1 at h01'
      change (a10 1).val = 1 at h10
      change (a10 0).val = 0 at h10'
      change (a11 1).val = 1 at h11
      change (a11 0).val = 1 at h11'
      simp [h00, h00', h01, h01', h10, h10', h11, h11']
  · intro a _ _ ha
    exact ((a (other G i)).isLt.ne ha).elim
  · intro a _ _ _ ha
    exact ((a i).isLt.ne ha).elim
  · intro a _ _ ha
    exact ((a i).isLt.ne ha).elim

def zeroOut (i : G.Player) : G.OppAction i := fun _ => 0

theorem decode_zero (i : G.Player) (fuel : ℕ) :
    G.decodeTreeFuel i fuel 0 = .leaf (zeroOut i) := by
  have he : G.decodeOpp i 0 = zeroOut i := by
    funext j
    apply Fin.ext
    have h : listOf 0 = [] := P4.Representations.Proof.list_decode []
    simp [Game.decodeOpp, Game.decodeAct, nth, h, zeroOut]
  cases fuel <;> simpa [Game.decodeTreeFuel] using congrArg DTree.leaf he

theorem enc_copy (i : G.Player) (h : G.History) :
    encTree (copyTree G i h) = copyCode i (codeHist h) := by
  change Fin 2 at i
  fin_cases i
  · change branchCode 2 1 (codeHist h)
      (encode [3 * encode ([0, nth (encode ([0, 0] : List ℕ)) 1 % 2] : List ℕ),
               3 * encode ([0, nth (encode ([0, 1] : List ℕ)) 1 % 2] : List ℕ)]) = _
    simp only [nth_encode]
    rfl
  · change branchCode 2 0 (codeHist h)
      (encode [3 * encode ([nth (encode ([0] : List ℕ)) 0 % 2, 0] : List ℕ),
               3 * encode ([nth (encode ([1] : List ℕ)) 0 % 2, 0] : List ℕ)]) = _
    simp only [nth_encode]
    rfl

theorem decode_coin {i : G.Player} {f q a b : ℕ}
    (hf : branchCode 1 q a b ≤ f) :
    G.decodeTreeFuel i f (branchCode 1 q a b) =
      .coin (clamp01 (ratOfNat q)) (clamp01_mem _)
        (G.decodeTreeFuel i (f - 1) a) (G.decodeTreeFuel i (f - 1) b) := by
  have hc := branch_child 1 q a b
  cases f with
  | zero => omega
  | succ f => simp [Game.decodeTreeFuel, branch_mod _ _ _ _ (by decide : 1 < 3),
      branch_div _ _ _ _ (by decide : 1 < 3)]

theorem stabilized {G' : Game} (i : G'.Player) {c f : ℕ} (hf : c ≤ f) :
    G'.decodeTreeFuel i f c = G'.decodeTree i c := by
  induction c using Nat.strong_induction_on generalizing f with
  | ind c ih =>
    by_cases hz : c = 0
    · subst c
      cases f <;> simp [Game.decodeTree, Game.decodeTreeFuel]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
    simp only [Game.decodeTree, Game.decodeTreeFuel]
    split
    · rfl
    have small (n : ℕ) := P4.Representations.Proof.nth_div_lt (c := c + 1) (by omega) n
    have same {a : ℕ} (ha : a < c + 1) :
        G'.decodeTreeFuel i f a = G'.decodeTreeFuel i c a :=
      (ih a ha (by omega)).trans (ih a ha (by omega)).symm
    split
    · rw [same (small 1), same (small 2)]
    · congr 1
      funext a
      let k := nth ((c + 1) / 3) 2
      have hk : k < c + 1 := small 2
      apply same
      by_cases h : k = 0
      · have : nth 0 a.val = 0 := by
          simp [nth, show listOf 0 = [] from P4.Representations.Proof.list_decode []]
        simpa [k, h, this] using Nat.zero_lt_succ c
      · exact (P4.Representations.Proof.nth_lt_of_pos (Nat.pos_of_ne_zero h) _).trans hk

def near (i : G.Player) (h : G.History) (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) : DTree G i :=
  .coin q hq (copyTree G i h) (.leaf (zeroOut i))

theorem tree_row (F : ℕ → ℕ) (n : ℕ) (h : G.History) :
    (I F).tree 0 n h = .coin (7/8) (by norm_num) (near 0 h (1/4) (by norm_num))
      (G.decodeTree 0 (F (codeHist h))) := by
  let a := branchCode 1 (Nat.pair 2 3) (copyCode 0 (codeHist h)) 0
  let b := F (codeHist h)
  let c := branchCode 1 (Nat.pair 14 7) a b
  change G.decodeTree 0 (name F (Nat.pair 6 (Nat.pair 0 (Nat.pair n (codeHist h))))) = _
  simp only [name, Nat.unpair_pair]
  change G.decodeTreeFuel 0 c c = _
  have hc := branch_child 1 (Nat.pair 14 7) a b
  rw [decode_coin le_rfl, stabilized 0 (show b ≤ c - 1 by omega)]
  have ha := branch_child 1 (Nat.pair 2 3) (copyCode 0 (codeHist h)) 0
  rw [decode_coin (show a ≤ c - 1 by omega), decode_zero]
  have hh : copyCode 0 (codeHist h) = encTree (copyTree G 0 h) := (enc_copy 0 h).symm
  have hbound : copyCode 0 (codeHist h) ≤ c - 1 - 1 := by omega
  rw [hh] at hbound ⊢
  rw [decode_encTree_fuel _ _ hbound]
  congr 1
  · norm_num [ratOfNat, clamp01]
  · unfold near
    congr 1
    norm_num [ratOfNat, clamp01]

theorem tree_col (F : ℕ → ℕ) (n : ℕ) (h : G.History) :
    (I F).tree 1 n h = near 1 h 0 (by norm_num) := by
  let a := copyCode 1 (codeHist h)
  let c := branchCode 1 0 a 0
  change G.decodeTree 1 (name F (Nat.pair 6 (Nat.pair 1 (Nat.pair n (codeHist h))))) = _
  simp only [name, Nat.unpair_pair]
  change G.decodeTreeFuel 1 c c = _
  have hc := branch_child 1 0 a 0
  rw [decode_coin le_rfl, decode_zero]
  have ha : a = encTree (copyTree G 1 h) := (enc_copy 1 h).symm
  change DTree.coin _ _ (G.decodeTreeFuel 1 (c - 1) a) _ = _
  have hbound : a ≤ c - 1 := by omega
  rw [ha] at hbound ⊢
  rw [decode_encTree_fuel _ _ hbound]
  unfold near
  congr 1
  norm_num [ratOfNat, Nat.unpair_zero, clamp01]

theorem mem_half (F : ℕ → ℕ) : name F ∈ HalfFam := by
  change (_ ∧ _)
  rw [show name F ∈ L.Fam θ' ↔
    (I F).Valid ∧ gameOK G ∧ weightOK G (I F).w ∧
      ∀ i n, (I F).w i (n + 2) ≠ 0 → ∀ h, treeOK θ' G i n h ((I F).tree i n h) by
        change (_ ∧ _ ∧ _ ∧ _) ↔ _
        rw [decode_name]; rfl]
  change (_ ∧ _) ∧ (decodeInstance (name F)).G.IsMatchingPennies _
  rw [decode_name]
  refine ⟨⟨valid F, game_ok, ?_, ?_⟩, instance_mp _⟩
  · intro i t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_comm, weight_tail]
  · intro i n _ h
    change Fin 2 at i
    have hn (i : G.Player) (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) (hb : 8*q ≤ 2) :
        NearOK 1 2 i h (near i h q hq) :=
      ⟨q, hq, .leaf (zeroOut i), rfl, hb, trivial, Nat.zero_le _⟩
    fin_cases i
    · change treeOK θ' G (0 : G.Player) n h ((I F).tree 0 n h)
      rw [tree_row]
      exact Or.inr ⟨7/8, by norm_num, _, _, rfl, hn 0 (1/4) _ (by norm_num),
        by norm_num, by change (64 : ℚ) * (7/8) ≤ 56; norm_num⟩
    · change treeOK θ' G (1 : G.Player) n h ((I F).tree 1 n h)
      rw [tree_col]
      exact Or.inl (hn 1 0 _ (by norm_num))

theorem opp_index (j : G.Opp 0) : j.val = (1 : G.Player) := by
  have hn := j.property
  apply Fin.ext
  change (j.val : ℕ) = 1
  have h : (j.val : ℕ) < 2 := j.val.isLt
  have h' : (j.val : ℕ) ≠ 0 := fun e => hn (Fin.ext e)
  omega

def columnIndex : G.Opp 0 := ⟨1, by decide⟩

theorem opp_index_eq (j : G.Opp 0) : j = columnIndex := Subtype.ext (opp_index j)

theorem opp_surj : Function.Surjective (opponent : Bool → G.OppAction 0) := by
  intro b
  refine ⟨decide (b columnIndex = (1 : Fin 2)), ?_⟩
  have h (j : G.Opp 0) : b j = b columnIndex := congrArg b (opp_index_eq j)
  funext j
  change (action (decide (b columnIndex = (1 : Fin 2)))) = b j
  rw [h j]
  generalize he : b columnIndex = a
  change Fin 2 at a
  fin_cases a <;> rfl

noncomputable def oppEquiv : Bool ≃ G.OppAction 0 :=
  Equiv.ofBijective opponent ⟨fun _ _ => (opponent_eq _ _).mp, opp_surj⟩

theorem opp_card : Fintype.card (G.OppAction 0) = 2 := by
  rw [← Fintype.card_congr oppEquiv]
  decide

theorem copy_eval (x : Profile G) (h : G.History) (b : Bool) :
    (copyTree G 0 h).eval x (opponent b) = (x 1).prob h (action b) := by
  classical
  have eq (a : Fin 2) : copyOut G 0 a.val = opponent (decide (a.val = 1)) := by
    funext j
    rw [opp_index_eq j]
    apply Fin.ext
    change nth (encode ([0, a.val] : List ℕ)) 1 % 2 =
      (action (decide (a.val = 1))).val
    rw [nth_encode]
    fin_cases a <;> rfl
  change (∑ a : Fin 2, (x 1).prob h a *
    (DTree.leaf (G := G) (i := 0) (copyOut G 0 a.val)).eval x (opponent b)) = _
  simp only [eq, Fin.sum_univ_two, leaf_eval (fun _ => 0) x]
  cases b <;> simp [action, bit]

theorem peer_kernel (F : ℕ → ℕ) (x : Profile G) (h : G.History) (b : Bool) :
    (I F).kernel x 0 0 h (opponent b) = (x 1).prob h (action b) := by
  classical
  have hu : (Finset.univ : Finset (G.Opp 0)) = {columnIndex} := by
    ext j
    simp [opp_index_eq j]
  change (∏ j : G.Opp 0, (x j.val).prob h (opponent b j)) = _
  rw [hu, Finset.prod_singleton]
  rfl

theorem noise_kernel (F : ℕ → ℕ) (x : Profile G) (h : G.History) (b : G.OppAction 0) :
    (I F).kernel x 0 1 h b = 1/2 := by norm_num [Instance.kernel, opp_card]

theorem tree_kernel (F : ℕ → ℕ) (x : Profile G) (h : G.History) (b : Bool) :
    (I F).kernel x 0 2 h (opponent b) =
      (3/32 : ℝ) * (x 1).prob h (action b) + (1/32 : ℝ) * (if b = false then 1 else 0) +
      (7/8 : ℝ) * (G.decodeTree 0 (F (codeHist h))).eval x (opponent b) := by
  change ((I F).tree 0 0 h).eval x _ = _
  rw [tree_row]
  have hz : zeroOut 0 = opponent false := rfl
  simp only [near, DTree.eval, copy_eval, hz]
  have hl := leaf_eval (fun _ => 0) x b false
  rw [DTree.eval] at hl
  rw [hl]
  push_cast
  ring

theorem prob_le_one (x : Profile G) (i : G.Player) (h : G.History) (a : G.Act i) :
    (x i).prob h a ≤ 1 := by
  classical
  rw [← (x i).sum_one h]
  exact Finset.single_le_sum (fun b _ => (x i).nonneg h b) (Finset.mem_univ _)

theorem kernel_nonneg (F : ℕ → ℕ) (x : Profile G) (t : ℕ) (h : G.History) (b : G.OppAction 0) :
    0 ≤ (I F).kernel x 0 t h b :=
  (P4.BayesSpine.main_result.2.2.1 (I F) x 0 t h).1 b

theorem lik_nonneg (F : ℕ → ℕ) (x : Profile G) (t : ℕ) (h : G.History) :
    0 ≤ (I F).lik x 0 t h :=
  Finset.prod_nonneg fun _ _ => kernel_nonneg F x t _ _

theorem tsum_three (f : ℕ → ℝ) (hf : ∀ t, f (t + 3) = 0) :
    ∑' t, f t = f 0 + f 1 + f 2 := by
  rw [tsum_eq_sum (s := Finset.range 3) (fun t ht => ?_)]
  · norm_num [Finset.sum_range_succ]
  · have h : 3 ≤ t := by simpa using ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm, hf]

theorem evidence (F : ℕ → ℕ) (x : Profile G) (h : G.History) :
    (I F).Z x 0 h =
      (I F).lik x 0 0 h / 16 + (I F).lik x 0 1 h / 16 + 7/8 * (I F).lik x 0 2 h := by
  unfold Instance.Z
  rw [tsum_three _ (fun t => by rw [weight_tail]; simp)]
  rw [weight_peer, weight_noise, weight_tree]
  push_cast
  ring

theorem pred_mul (F : ℕ → ℕ) (x : Profile G) (h : G.History) (b : Bool)
    (hz : 0 < (I F).Z x 0 h) :
    (I F).pred x 0 h (opponent b) * (I F).Z x 0 h =
      (I F).lik x 0 0 h * (I F).kernel x 0 0 h (opponent b) / 16 +
      (I F).lik x 0 1 h / 32 +
      7/8 * (I F).lik x 0 2 h * (I F).kernel x 0 2 h (opponent b) := by
  unfold Instance.pred
  rw [tsum_three _ (fun t => by unfold Instance.posterior; rw [weight_tail]; simp)]
  unfold Instance.posterior
  rw [weight_peer, weight_noise, weight_tree, noise_kernel]
  push_cast
  field_simp [hz.ne']
  ring

theorem likelihood_bounds (F : ℕ → ℕ) (x : Profile G) (h : G.History)
    (hlen : 6 ≤ h.length)
    (hcol : ∀ j : Fin h.length, G.opp 0 (h.get j) = opponent false)
    (hfar : ∀ j : Fin h.length, F (codeHist (h.take j)) = 0) :
    0 < (I F).lik x 0 2 h ∧ (I F).lik x 0 0 h ≤ (I F).lik x 0 2 h ∧
      (I F).lik x 0 1 h ≤ (I F).lik x 0 2 h / 35 := by
  have ht (j : Fin h.length) :
      (I F).kernel x 0 2 (h.take j) (G.opp 0 (h.get j)) =
        29/32 + 3/32 * (x 1).prob (h.take j) 0 := by
    rw [hcol, tree_kernel, hfar, show G.decodeTree 0 0 = .leaf (opponent false) from decode_zero 0 0,
      leaf_eval (fun _ => 0) x]
    norm_num [action, bit]
    ring
  have hb : (29/32 : ℝ)^h.length ≤ (I F).lik x 0 2 h := by
    unfold Instance.lik
    have he : (∏ _ : Fin h.length, (29/32 : ℝ)) = (29/32 : ℝ)^h.length := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← he]
    apply Finset.prod_le_prod₀
    · intro j _
      norm_num
    · intro j _
      rw [ht]
      linarith [(x 1).nonneg (h.take j) 0]
  have hn : (I F).lik x 0 1 h = (1/2 : ℝ)^h.length := by
    simp [Instance.lik, noise_kernel]
  refine ⟨(by positivity : 0 < (29/32 : ℝ)^h.length).trans_le hb, ?_, ?_⟩
  · unfold Instance.lik
    apply Finset.prod_le_prod₀
    · exact fun j _ => kernel_nonneg F x 0 _ _
    · intro j _
      rw [ht, hcol, peer_kernel]
      change (x 1).prob (h.take j) 0 ≤ _
      linarith [prob_le_one x 1 (h.take j) 0]
  · rw [hn]
    apply le_trans _ (div_le_div_of_nonneg_right hb (by norm_num))
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hlen
    rw [hn, pow_add, pow_add]
    have hpow : (1/2 : ℝ)^n ≤ (29/32 : ℝ)^n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc
      _ ≤ (1/2 : ℝ)^6 * (29/32 : ℝ)^n :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by
        have hmul := mul_le_mul_of_nonneg_right
          (by norm_num : (1/2 : ℝ)^6 ≤ (29/32 : ℝ)^6 / 35)
          (by positivity : 0 ≤ (29/32 : ℝ)^n)
        convert hmul using 1 <;> ring

theorem pred_bound (F : ℕ → ℕ) (x : Profile G) (h : G.History) (b : Bool)
    (hlen : 6 ≤ h.length)
    (hcol : ∀ j : Fin h.length, G.opp 0 (h.get j) = opponent false)
    (hfar : ∀ j : Fin h.length, F (codeHist (h.take j)) = 0)
    (A : ℝ) (hA : 0 ≤ A) (ht : A ≤ (I F).kernel x 0 2 h (opponent b)) :
    (245/263 : ℝ) * A ≤ (I F).pred x 0 h (opponent b) := by
  obtain ⟨htpos, hp, hn⟩ := likelihood_bounds F x h hlen hcol hfar
  have hp0 := lik_nonneg F x 0 h
  have hn0 := lik_nonneg F x 1 h
  have hz : 0 < (I F).Z x 0 h := by rw [evidence]; positivity
  have hzle : (I F).Z x 0 h ≤ (263/280 : ℝ) * (I F).lik x 0 2 h := by
    rw [evidence]
    linarith
  apply le_of_mul_le_mul_right _ hz
  calc
    _ ≤ ((245/263 : ℝ) * A) * ((263/280 : ℝ) * (I F).lik x 0 2 h) :=
      mul_le_mul_of_nonneg_left hzle (by positivity)
    _ = 7/8 * (I F).lik x 0 2 h * A := by ring
    _ ≤ _ := by
      rw [pred_mul F x h b hz]
      have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 7/8 * (I F).lik x 0 2 h by positivity)
      have hp' := mul_nonneg hp0 (kernel_nonneg F x 0 h (opponent b))
      linarith

theorem stage (F : ℕ → ℕ) (x : Profile G) (h : G.History) (b : Bool) :
    P4.Bellman.stageR (I F) x 0 h (action b) = (I F).pred x 0 h (opponent b) := by
  classical
  unfold P4.Bellman.stageR
  rw [← Fintype.sum_equiv oppEquiv _ _ (fun _ => rfl)]
  have miss : G.u 0 (G.join 0 (action b) (opponent (!b))) = 0 := by
    rw [P4.MainHardness.Proof.payoff]
    cases b <;> rfl
  have win := wins (fun _ => 0) b
  change G.u 0 (G.join 0 (action b) (opponent b)) = 1 at win
  change (∑ c : Bool, (I F).pred x 0 h (opponent c) * (G.u 0 (G.join 0 (action b) (opponent c)) : ℝ)) = _
  cases b <;> simp_all [Fintype.sum_bool]

theorem force_at (F : ℕ → ℕ) {ε : ℚ} (hε : 0 ≤ ε) (he : ε ≤ eTol)
    (x : Profile G) (hx : x ∈ (I F).Sol ε) (h : G.History) (b : Bool) (C : ℝ) (hC : 0 ≤ C)
    (hp : C + 3/4 ≤ (I F).pred x 0 h (opponent b)) :
    (x 0).prob h (action (!b)) * C ≤ 1/128 := by
  have hd : action b ≠ action (!b) := by cases b <;> decide
  have hf := P4.Bellman.main_result.2.2.2.2.1 (I F) (valid F) (1/2)
    (instance_mp _) ε hε x hx 0 h (action b) (action (!b)) hd
  rw [stage, stage] at hf
  have hs := (P4.BayesSpine.main_result.2.2.2.1 (I F) (valid F) x 0 h).2.2.2
  rw [← Fintype.sum_equiv oppEquiv _ _ (fun _ => rfl)] at hs
  change (∑ c : Bool, (I F).pred x 0 h (opponent c)) = 1 at hs
  simp only [Fintype.sum_bool] at hs
  have hs' : (I F).pred x 0 h (opponent b) + (I F).pred x 0 h (opponent (!b)) = 1 := by
    cases b
    · exact (add_comm _ _).trans hs
    · exact hs
  have hgap : C ≤ (1 - ((1/2 : ℚ) : ℝ)) *
      ((I F).pred x 0 h (opponent b) - (I F).pred x 0 h (opponent (!b))) - ((1/2 : ℚ) : ℝ)/2 := by
    norm_num
    linarith
  have he' : (ε : ℝ) ≤ 1/128 := by
    simpa [eTol] using (Rat.cast_le (K := ℝ)).mpr he
  exact ((mul_le_mul_of_nonneg_left hgap ((x 0).nonneg h _)).trans hf).trans he'

theorem majority_failure (u : ℝ) (hu : 0 ≤ u) (hle : u ≤ 1/7) :
    P4.MainHardness.Proof.failure u ≤ 1/81 := by
  have hv : 0 ≤ 1 - u := by linarith
  by_cases hs : u ≤ 1/8
  · have h4 : u^4 * (1-u)^3 ≤ (1/8 : ℝ)^4 * 1^3 := by gcongr <;> linarith
    have h5 : u^5 * (1-u)^2 ≤ (1/8 : ℝ)^5 * 1^2 := by gcongr <;> linarith
    have h6 : u^6 * (1-u) ≤ (1/8 : ℝ)^6 * 1 := by gcongr <;> linarith
    have h7 : u^7 ≤ (1/8 : ℝ)^7 := by gcongr
    norm_num at h4 h5 h6 h7
    unfold P4.MainHardness.Proof.failure
    linarith
  · have h4 : u^4 * (1-u)^3 ≤ (1/7 : ℝ)^4 * (7/8)^3 := by gcongr <;> linarith
    have h5 : u^5 * (1-u)^2 ≤ (1/7 : ℝ)^5 * (7/8)^2 := by gcongr <;> linarith
    have h6 : u^6 * (1-u) ≤ (1/7 : ℝ)^6 * (7/8) := by gcongr <;> linarith
    have h7 : u^7 ≤ (1/7 : ℝ)^7 := by gcongr
    norm_num at h4 h5 h6 h7
    unfold P4.MainHardness.Proof.failure
    linarith

theorem majority_good (x : Profile G) (h : G.History) (b : Bool)
    (hb : (x 0).prob h (action (!b)) ≤ 1/7) :
    (80/81 : ℝ) ≤ (majority (fun _ => 0) h 7 0).eval x (opponent b) := by
  rw [majority_eval]
  cases b
  · rw [majorityMass_false]
    have hf := majority_failure _ ((x 0).nonneg h 1) hb
    linarith
  · rw [majorityMass_true]
    have he := prob_complement (p := fun _ => 0) x h
    change (x 0).prob h 0 ≤ 1/7 at hb
    have hn := (x 0).nonneg h 0
    have hf := majority_failure (1 - (x 0).prob h 1) (by linarith) (by linarith)
    linarith

theorem force_high (F : ℕ → ℕ) {ε : ℚ} (hε : 0 ≤ ε) (he : ε ≤ eTol)
    (x : Profile G) (hx : x ∈ (I F).Sol ε) (h : G.History) (b : Bool)
    (hlen : 6 ≤ h.length)
    (hcol : ∀ j : Fin h.length, G.opp 0 (h.get j) = opponent false)
    (hfar : ∀ j : Fin h.length, F (codeHist (h.take j)) = 0)
    (hh : (80/81 : ℝ) ≤ (G.decodeTree 0 (F (codeHist h))).eval x (opponent b)) :
    (x 0).prob h (action (!b)) ≤ 1/7 := by
  have hk : (70/81 : ℝ) ≤ (I F).kernel x 0 2 h (opponent b) := by
    rw [tree_kernel]
    have hn := (x 1).nonneg h (action b)
    cases b <;> norm_num at * <;> linarith
  have hp := pred_bound F x h b hlen hcol hfar (70/81) (by norm_num) hk
  have hf := force_at F hε he x hx h b (7/128) (by norm_num) (by linarith)
  linarith

abbrev R (w : List Bool) (s : ℕ) : G.History := relay (encode w + 4) s

def relayData (h : ℕ) : List Bool × ℕ :=
  (decodedWord ((readRelay (listOf h)).1 - 4), (readRelay (listOf h)).2)

def nextRelay (h : ℕ) : ℕ :=
  relayCode (readRelay (listOf h)).1 ((readRelay (listOf h)).2 + 1)

def far (p : ℕ → ℕ) (h : ℕ) : ℕ :=
  if isRelay (listOf h) then
    if event p (relayData h).1 true (relayData h).2 then leafCode true
    else if event p (relayData h).1 false (relayData h).2 then 0
    else majorityCode (nextRelay h) 7 0
  else 0

theorem relay_list (k s : ℕ) : listOf (codeHist (relay k s)) = run k ++ run s := by
  rw [codeHist_relay, relayCode, P4.Representations.Proof.list_decode]

theorem far_relay (p : ℕ → ℕ) (w : List Bool) (s : ℕ) :
    G.decodeTree 0 (far p (codeHist (R w s))) =
      if event p w true s then .leaf (opponent true)
      else if event p w false s then .leaf (opponent false)
      else majority (fun _ => 0) (R w (s+1)) 7 0 := by
  simp only [far, relayData, nextRelay, relay_list, readRelay_run, isRelay_run, ite_true,
    Nat.add_sub_cancel, decodedWord_encode]
  split <;> try split
  · exact decode_leaf _ true
  · exact decode_leaf_zero _
  · exact decode_majority _ _ _ _ _

theorem relay_prefix_far (p : ℕ → ℕ) (k s : ℕ) (j : Fin (relay k s).length) :
    far p (codeHist ((relay k s).take j)) = 0 := by
  have hp : isRelay (((relay k s).take j).map codeJoint) = false := by
    apply relay_not_prefix (k := k) (s := s)
    · rw [List.map_take, relay_moves]
      exact List.take_prefix _ _
    · rw [List.length_map, List.length_take, ← relay_moves, List.length_map]
      exact (min_le_left _ _).trans_lt j.isLt
  simp only [far, codeHist, P4.Representations.Proof.list_decode, hp, Bool.false_eq_true, ite_false]

theorem opp_move (b : Bool) : G.opp 0 (move b) = opponent false := by
  funext j
  rw [opp_index_eq j]
  rfl

theorem relay_col (k s : ℕ) (j : Fin (relay k s).length) :
    G.opp 0 ((relay k s).get j) = opponent false := by
  have hm : (relay k s).get j = move false ∨ (relay k s).get j = move true := by
    have hh := List.get_mem (relay k s) j
    simp [relay] at hh
    aesop
  rcases hm with he | he <;> rw [he, opp_move]

theorem force_relay {p : ℕ → ℕ}
    (closed : ∀ s t : List Bool, s <+: t → t ∈ tree p → s ∈ tree p)
    {ε : ℚ} (hε : 0 ≤ ε) (he : ε ≤ eTol)
    {x : Profile G} (hx : x ∈ (I (far p)).Sol ε)
    {w : List Bool} {b : Bool} {m : ℕ} (hm : event p w b m = true) :
    ∀ s ≤ m, (x 0).prob (R w s) (action (!b)) ≤ 1/7 := by
  have oneStep (s : ℕ)
      (next : event p w b s ≠ true → (x 0).prob (R w (s + 1)) (action (!b)) ≤ 1/7) :
      (x 0).prob (R w s) (action (!b)) ≤ 1/7 := by
    have hlen : 6 ≤ (R w s).length := by simp [relay]; omega
    apply force_high (far p) hε he x hx _ b hlen (relay_col _ _) (relay_prefix_far p _ _)
    have hother : event p w (!b) s = false := Bool.eq_false_iff.mpr (event_excl closed hm)
    rw [far_relay]
    by_cases hs : event p w b s = true
    · cases b <;> simp_all only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, leaf_eval (fun _ => 0) x] <;> norm_num
    · have hh := majority_good x (R w (s + 1)) b (next hs)
      cases b
      · have ho : event p w true s = false := hother
        simpa only [ho, Bool.false_eq_true, ite_false, hs] using hh
      · have ho : event p w false s = false := hother
        simpa only [ho, Bool.false_eq_true, ite_false, hs] using hh
  intro s hs
  exact Nat.decreasingInduction (motive := fun s _ => (x 0).prob (R w s) (action (!b)) ≤ 1/7)
    (fun s _ ih => oneStep s (fun _ => ih)) (oneStep m (fun h => (h hm).elim)) hs

def sampleIndex (s : List Bool) : ℕ :=
  Nat.pair 0 (Nat.pair (relayCode (encode s + 4) 0) (Nat.pair 1 3))

def nextBit (r : ℕ → ℕ) (s : List Bool) : Bool := roundBit (r (sampleIndex s))

theorem next_forced {r : ℕ → ℕ} {x : Profile G} (hr : NamesProfile G r x)
    {s : List Bool} {b : Bool} (h : (x 0).prob (R s 0) (action (!b)) ≤ 1/7) :
    nextBit r s = b := by
  have herr := hr (0 : G.Player) (R s 0) (1 : G.Act 0) 3
  have hi : queryCode (G := G) 0 (R s 0) 1 3 = sampleIndex s := by simp [sampleIndex, queryCode]
  rw [hi] at herr
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  have hspec := roundBit_spec (r (sampleIndex s))
  cases b with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have hhalf : (1 / 2 : ℝ) ≤ ((ratOfNat (r (sampleIndex s)) : ℚ) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hspec.mp ht)
    change (x 0).prob (R s 0) 1 ≤ 1/7 at h
    norm_num at hu
    linarith
  | true =>
    apply hspec.mpr
    have hc := prob_complement (p := fun _ => 0) x (R s 0)
    change (x 0).prob (R s 0) 0 ≤ 1/7 at h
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
    (hdom : tree p ∈ WKLmv.dom) {x : Profile G}
    (hx : x ∈ (I (far p)).Sol ε) (hr : NamesProfile G r x) :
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
      have hb := next_forced hr (force_relay hdom.1 hε he hx hev 0 (Nat.zero_le _))
      change b = !b at hb
      cases hb' : b <;> simp [hb'] at hb
  refine ⟨tree p, path r, rfl, hdom, fun _ => rfl, fun n => ?_⟩
  rw [← stem_eq]
  exact extendible_mem (extend n)

def witnessHist : G.History := List.replicate 6 (move true)

def witnessFar (h : ℕ) : ℕ :=
  if h = codeHist witnessHist then leafCode true else 0

theorem witness_half : name witnessFar ∈ HalfFam := mem_half _

theorem constant_obstruction : CObsConstantStatement := by
  have hε : 0 ≤ eTol := by norm_num [eTol]
  refine ⟨name witnessFar, witness_half,
    P4.Existence.main_result.2.1 _ witness_half.1.1 eTol hε le_rfl, ?_⟩
  rw [decode_name]
  intro x hc hx
  have hu : (I witnessFar).pred x 0 [] (opponent false) ≥ 211/256 := by
    have hk : (I witnessFar).kernel x 0 2 [] (opponent false) ≥ 29/32 := by
      rw [tree_kernel]
      have hzero : witnessFar (codeHist ([] : G.History)) = 0 := by decide
      rw [hzero, show G.decodeTree 0 0 = .leaf (opponent false) from decode_zero 0 0,
        leaf_eval (fun _ => 0) x]
      norm_num
      linarith [(x 1).nonneg [] (action false)]
    have hl (t : ℕ) : (I witnessFar).lik x 0 t [] = 1 := by simp [Instance.lik]
    have hz : (I witnessFar).Z x 0 [] = 1 := by rw [evidence, hl, hl, hl]; norm_num
    have hp := pred_mul witnessFar x [] false (by rw [hz]; norm_num)
    rw [hz, hl, hl, hl] at hp
    have hn := kernel_nonneg witnessFar x 0 [] (opponent false)
    linarith
  have hroot := force_at witnessFar hε le_rfl x hx [] false (19/256) (by norm_num) (by linarith)
  have hfar (j : Fin witnessHist.length) : witnessFar (codeHist (witnessHist.take j)) = 0 := by
    have hh : witnessHist.take j ≠ witnessHist := by
      intro he
      have hl := congrArg List.length he
      rw [List.length_take] at hl
      rw [min_eq_left j.isLt.le] at hl
      exact j.isLt.ne hl
    exact ite_eq_right (fun e => hh (G.codeHist_injective e))
  have hcol (j : Fin witnessHist.length) : G.opp 0 (witnessHist.get j) = opponent false := by
    have hh : witnessHist.get j = move true := List.eq_of_mem_replicate (List.get_mem _ _)
    rw [hh, opp_move]
  have hleaf : (80/81 : ℝ) ≤
      (G.decodeTree 0 (witnessFar (codeHist witnessHist))).eval x (opponent true) := by
    simp [witnessFar, decode_leaf (fun _ => 0), leaf_eval (fun _ => 0) x]
    norm_num
  have hremote := force_high witnessFar hε le_rfl x hx witnessHist true
    (by simp [witnessHist]) hcol hfar hleaf
  have he := congrFun (hc 0 [] witnessHist) (1 : G.Act 0)
  have hp := prob_complement (p := fun _ => 0) x witnessHist
  change (x 0).prob [] 1 * (19/256) ≤ 1/128 at hroot
  change (x 0).prob witnessHist 0 ≤ 1/7 at hremote
  linarith


theorem primSampleIndex : Primrec sampleIndex :=
  Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp
    (primRelayCode.comp (Primrec.nat_add.comp Primrec.encode (Primrec.const 4)) (Primrec.const 0))
    (Primrec.const (Nat.pair 1 3)))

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

theorem primBranch (tag : ℕ) {α : Type} [Primcodable α] {a b c : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun x => branchCode tag (a x) (b x) (c x)) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.encode.comp
      (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb
        (Primrec.list_cons.comp hc (Primrec.const [])))))) (Primrec.const tag)

theorem primCopy : Primrec₂ copyCode := by
  apply Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
  · exact primBranch 2 (Primrec.const 1) Primrec.snd (Primrec.const _)
  · exact primBranch 2 (Primrec.const 0) Primrec.snd (Primrec.const _)

theorem primWeightCode : Primrec weightCode := by
  have hh : Primrec (fun t => ([Nat.pair 2 15, Nat.pair 2 15, Nat.pair 14 7] : List ℕ).getD t 0) :=
    (Primrec.list_getD 0).comp (Primrec.const _) Primrec.id
  apply hh.of_eq
  intro t
  rcases t with _ | _ | _ | t <;> rfl

theorem onListsTree {F : (ℕ → ℕ) → ℕ → ℕ} (hF : OnLists F) :
    OnLists (fun p (a : ℕ × ℕ) => treeCode (F p) a.1 a.2) := by
  have ht : OnLists (fun _ (a : ℕ × ℕ) => decide (a.1 = 0)) :=
    OnLists.pure (Primrec.eq.comp Primrec.fst (Primrec.const 0)).decide
  have hc : OnLists (fun _ (a : ℕ × ℕ) => copyCode a.1 a.2) := OnLists.pure primCopy
  have hfar := hF.comp (OnLists.pure (Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)))
  have hnear (q : ℕ) : OnLists (fun _ (a : ℕ × ℕ) =>
      branchCode 1 q (copyCode a.1 a.2) 0) := by
    have hq : Primrec (fun v : ℕ => branchCode 1 q v 0) :=
      primBranch 1 (Primrec.const q) Primrec.id (Primrec.const 0)
    exact OnLists.map (f := fun v => branchCode 1 q v 0) hq hc
  have hrow := OnLists.map₂
    (primBranch 1 (Primrec.const (Nat.pair 14 7)) Primrec.fst Primrec.snd)
    (hnear (Nat.pair 2 3)) hfar
  unfold treeCode
  simpa only [decide_eq_true_eq] using OnLists.choose ht hrow (hnear 0)

def nameArgs (n : ℕ) : ℕ × ℕ := (n.unpair.2.unpair.1, n.unpair.2.unpair.2.unpair.2)

theorem primNameArgs : Primrec nameArgs :=
  let first := Primrec.fst.comp Primrec.unpair
  let second := Primrec.snd.comp Primrec.unpair
  (first.comp second).pair (second.comp (second.comp second))

theorem onListsName {F : (ℕ → ℕ) → ℕ → ℕ} (hF : OnLists F) :
    OnLists (fun p => name (F p)) := by
  let field := Primrec.fst.comp Primrec.unpair
  let second := Primrec.snd.comp Primrec.unpair
  have test (f : ℕ) : OnLists (fun _ (n : ℕ) => decide (n.unpair.1 = f)) :=
    OnLists.pure (Primrec.eq.comp field (Primrec.const f)).decide
  have hzero : OnLists (fun _ (_ : ℕ) => (0 : ℕ)) := OnLists.pure (Primrec.const 0)
  have pay : OnLists (fun _ (n : ℕ) => payoffCode n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
    OnLists.pure (primPayoff.comp (field.comp second) (second.comp second))
  have w : OnLists (fun _ (n : ℕ) => weightCode n.unpair.2.unpair.2) :=
    OnLists.pure (primWeightCode.comp (second.comp second))
  have r := (onListsTree hF).comp (OnLists.pure primNameArgs)
  have out := OnLists.choose (test 2) pay
    (OnLists.choose (test 3) (OnLists.pure (Primrec.const (Nat.pair 1 0)))
      (OnLists.choose (test 4) w (OnLists.choose (test 5) (OnLists.pure (Primrec.const 3))
        (OnLists.choose (test 6) r hzero))))
  unfold OnLists at out ⊢
  refine out.of_eq ?_
  rintro ⟨l, n⟩
  generalize he : n.unpair = a
  obtain ⟨f, v⟩ := a
  rcases f with _ | _ | _ | _ | _ | _ | _ | f <;> simp [name, he, nameArgs]

theorem primReadHist : Primrec (fun h => readRelay (listOf h)) :=
  primReadRelay.comp (Primrec.ofNat (List ℕ))

theorem primRelayData : Primrec relayData :=
  (primDecodedWord.comp (Primrec.nat_sub.comp (Primrec.fst.comp primReadHist)
    (Primrec.const 4))).pair (Primrec.snd.comp primReadHist)

theorem onListsFar : OnLists far := by
  have htest : OnLists (fun _ h => isRelay (listOf h)) :=
    OnLists.pure (primIsRelay.comp (Primrec.ofNat (List ℕ)))
  have hev (b : Bool) : OnLists (fun p h => event p (relayData h).1 b (relayData h).2) :=
    OnLists.comp (h := fun _ => relayData) (onListsEvent b) (OnLists.pure primRelayData)
  have hn : Primrec nextRelay :=
    primRelayCode.comp (Primrec.fst.comp primReadHist)
      (Primrec.succ.comp (Primrec.snd.comp primReadHist))
  have hm : OnLists (fun (_ : ℕ → ℕ) h => majorityCode (nextRelay h) 7 0) := by
    have hh := (primMajority 7).comp (hn.pair (Primrec.const 0))
    exact OnLists.pure hh
  have hz : OnLists (fun _ (_ : ℕ) => (0 : ℕ)) := OnLists.pure (Primrec.const 0)
  have hlo : OnLists (fun p h =>
      if event p (relayData h).1 false (relayData h).2 then 0
      else majorityCode (nextRelay h) 7 0) := OnLists.choose (hev false) hz hm
  have hhi : OnLists (fun p h =>
      if event p (relayData h).1 true (relayData h).2 then leafCode true
      else if event p (relayData h).1 false (relayData h).2 then 0
      else majorityCode (nextRelay h) 7 0) :=
    OnLists.choose (hev true) (OnLists.pure (Primrec.const (leafCode true))) hlo
  unfold far
  exact OnLists.choose htest hhi hz

def nameBound (n : ℕ) : ℕ :=
  wordBound ((relayData (nameArgs n).2).1.length + 1 + (relayData (nameArgs n).2).2)

theorem primNameBound : Primrec nameBound := by
  have hr := primRelayData.comp (Primrec.snd.comp primNameArgs)
  exact primWordBound.comp (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.fst.comp hr))) (Primrec.snd.comp hr))

theorem name_agree {p q : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j < nameBound n, p j = q j) : name (far p) n = name (far q) n := by
  let h := (nameArgs n).2
  have hb : ∀ j < wordBound ((relayData h).1.length + 1 + (relayData h).2), p j = q j := ha
  have hf : far p h = far q h := by
    unfold far
    rw [event_agree (b := true) hb, event_agree (b := false) hb]
  unfold name
  generalize he : n.unpair = a
  obtain ⟨f, v⟩ := a
  rcases f with _ | _ | _ | _ | _ | _ | _ | f <;> try rfl
  change treeCode (far p) v.unpair.1 v.unpair.2.unpair.2 =
    treeCode (far q) v.unpair.1 v.unpair.2.unpair.2
  have hh : h = v.unpair.2.unpair.2 := by simp [h, nameArgs, he]
  unfold treeCode
  rw [← hh, hf]

theorem relay_reduction : CObsRelayStatement := by
  obtain ⟨H, hH⟩ := realizes_of_bound (onListsName onListsFar) primNameBound name_agree
  obtain ⟨K, hK⟩ := realizes_decoder
  refine ⟨H, K, fun ε hε he p hp => ?_⟩
  obtain ⟨T, hT, hd⟩ := hp
  change T = tree p at hT
  subst T
  have hm := mem_half (far p)
  refine ⟨name (far p), hH p, hm,
    P4.Existence.main_result.2.2.1 HalfFam (fun _ h => h.1.1) ε hε _ hm, ?_⟩
  intro r hr
  change ∃ x ∈ (decodeInstance (name (far p))).Sol ε,
    NamesProfile (decodeInstance (name (far p))).G r x at hr
  rw [decode_name] at hr
  obtain ⟨x, hx, hr⟩ := hr
  refine ⟨decoder (pairStream p r), hK _, ?_⟩
  have hodd : oddPart (pairStream p r) = r := by
    funext j
    simp [oddPart, pairStream, show (2 * j + 1) / 2 = j by omega]
  change (fun n => bit (path (oddPart (pairStream p r)) n)) ∈ WKL.sol p
  rw [hodd]
  exact path_sol hε he hd hx hr

theorem uniform_reduction : CObsUniformStatement := by
  obtain ⟨H, K, h⟩ := relay_reduction
  let e := Nat.pair 2 127
  have hprim : OnLists (consStream e) := by
    have hc : Primrec₂ (fun (l : List ℕ) (n : ℕ) =>
        Nat.casesOn (motive := fun _ => ℕ) n e (fun j => l.getD j 0)) :=
      Primrec.nat_casesOn' (Primrec.const e) (Primrec.list_getD 0)
    have hcons : Primrec₂ (fun (l : List ℕ) (n : ℕ) => consStream e (fun i => l.getD i 0) n) :=
      hc.of_eq (fun _ n => by cases n <;> rfl)
    exact hcons
  obtain ⟨C, hC⟩ := realizes_of_bound hprim Primrec.id (by
    intro g g' n hagree
    cases n with
    | zero => rfl
    | succ n => exact hagree n (Nat.lt_succ_self n))
  let H' := P4.WeihrauchPreorder.Proof.substitute H C
  refine ⟨H', K, fun p hp => ?_⟩
  obtain ⟨r, hr, hd, hn, hk⟩ := h eTol (by norm_num [eTol]) le_rfl p hp
  have hz : epsOf (consStream e r) = eTol := by
    norm_num [epsOf, consStream, e, ratOfNat, eTol]
  have htail : tailStream (consStream e r) = r := rfl
  have hs : (SolProblemUpos (L.Fam θ')).sol (consStream e r) =
      (SolProblem HalfFam eTol).sol r := by
    change (SolProblem (L.Fam θ') (epsOf (consStream e r))).sol (tailStream (consStream e r)) = _
    rw [hz, htail]
    rfl
  refine ⟨consStream e r, P4.WeihrauchPreorder.Proof.realizes_substitute hr (hC r), ?_, hs ▸ hn, ?_⟩
  · change 0 < epsOf (consStream e r) ∧ epsOf (consStream e r) ≤ eTol ∧
      tailStream (consStream e r) ∈ L.Fam θ'
    rw [hz, htail]
    exact ⟨by norm_num [eTol], le_rfl, hd.1⟩
  · rw [hs]
    exact hk

end Proof

theorem main_result : CObsStatement := by
  have hreg := P4.Registration.main_result.1
  have hhard := (P4.WKLNotComputable.main_result.2.2.1 _
    Proof.uniform_reduction).1
  obtain ⟨p, hp, hn, hc⟩ := Proof.constant_obstruction
  exact ⟨⟨hreg.1, hreg.2.1, hhard, p, hp.1, hn, hc⟩, p, hp, hn, hc⟩

end P4.PairedObstruction
