import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value
import Library.P4.Reflective.ROTotalTotality
import Library.P4.Model.Representations
import Library.P4.Upper.Existence


namespace P4.Registration

/-!
# Registration — registration of the generator language of gate C, and its first theorems

The definitions below are the registration text of row C.24: the generator language `L`
(`gameOK`, `weightOK`, `treeOK`), the constructive parameter `θ = (0, 1, 2)` and the relaxed
parameter `θ' = (56, 1, 2)`.  They are the candidate of wave w02 task T5
(`waves/w02/tasks_out/T5/GenLangC.lean`) with one numeral changed: the far mass of `θ'` is `56`
(64ths) instead of `37`, the value at which the paired obstruction is available at `δ = 1/2`.

Coordinates of a parameter `θ : Fin 3 → ℕ`:

* `θ 0 = μ`  — *far mass*, in 64ths: the largest probability `q` with which a tree may enter a
  part `F` that may query the policy at **any** history (`0 < q ≤ μ/64`); `μ = 0` forbids it.
* `θ 1 = c`  — *current samples*: in the near part `S`, at most `c` policy samples at the current
  history on any branch.
* `θ 2 = b`  — *free weight*, in 8ths: the near part is `coin β copy S` with `8β ≤ b`.

`treeOK θ G i n h t` mentions one finite tree `t` at one history `h` only: no profile, value,
solution, weight or other tree.

The target proves what must hold of a registration before any algorithm or obstruction is
attempted on it: `θ'` relaxes `θ` in exactly the coordinate `0` and the families are nested
(C.24); the relaxed family is total at every tolerance `0 < ε ≤ 1/128` (C.27); the constructive
family is admissible — inside MAIN, containing matching pennies and one fixed general-sum
conflict game at every rational discount in `[1/2, 1)` (C.9, C.10).
-/

noncomputable section

open scoped BigOperators
open Classical

namespace Spec
namespace GenLangC

/-! ## Syntactic building blocks (as in `P4.T3`) -/

/-- The other player (`1 - i` in a two-player game; next player mod `k` in general). -/
def other (G : Game) (i : G.Player) : G.Player := G.decodePlayer (i.val + 1)

/-- The opponents' joint action whose coordinate at `other G i` is `a` (other coordinates `0`). -/
def copyOut (G : Game) (i : G.Player) (a : ℕ) : G.OppAction i :=
  G.decodeOpp i (Encodable.encode (List.replicate (other G i).val 0 ++ [a]))

/-- The copy tree of player `i` at `h`: one fresh sample of the opponent's policy at `h` itself,
output as the predicted opponent action. -/
def copyTree (G : Game) (i : G.Player) (h : G.History) : DTree G i :=
  DTree.sample (other G i) h (fun a => DTree.leaf (copyOut G i a.val))

/-- Largest number of policy samples taken at the current history `h` along one branch. -/
def curDepth {G : Game} {i : G.Player} (h : G.History) : DTree G i → ℕ
  | .leaf _ => 0
  | .coin _ _ lo hi => max (curDepth h lo) (curDepth h hi)
  | .sample _ g kids => (if g = h then 1 else 0) + Finset.univ.sup fun a => curDepth h (kids a)

/-- Near form with current-sample bound `c` and free weight `b/8`. -/
def NearOK (c b : ℕ) {G : Game} (i : G.Player) (h : G.History) (t : DTree G i) : Prop :=
  ∃ (β : ℚ) (hβ : 0 ≤ β ∧ β ≤ 1) (S : DTree G i),
    t = DTree.coin β hβ (copyTree G i h) S ∧ 8 * β ≤ (b : ℚ) ∧ S.Local 0 h ∧ curDepth h S ≤ c

/-- The tree condition at parameter `θ`: the near form, or a coin entering an arbitrary finite
tree `F` with probability `q`, `0 < q ≤ θ 0 / 64`, and the near form otherwise. -/
def treeOK (θ : Fin 3 → ℕ) (G : Game) (i : G.Player) (_n : ℕ) (h : G.History)
    (t : DTree G i) : Prop :=
  NearOK (θ 1) (θ 2) i h t ∨
  ∃ (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) (t' F : DTree G i),
    t = DTree.coin q hq t' F ∧ NearOK (θ 1) (θ 2) i h t' ∧ 0 < q ∧ 64 * q ≤ (θ 0 : ℚ)

/-! ## Game restriction (independent of `θ`) -/

/-- (G2) core indifference of player `i`: against the opponent's uniform mix over its actions
`0, 1`, own actions `0` and `1` earn the same. -/
def CoreIndiff (G : Game) (i : G.Player) : Prop :=
  ∀ a00 a01 a10 a11 : G.JointAction,
    (a00 i : ℕ) = 0 → (a00 (other G i) : ℕ) = 0 → (a01 i : ℕ) = 0 → (a01 (other G i) : ℕ) = 1 →
    (a10 i : ℕ) = 1 → (a10 (other G i) : ℕ) = 0 → (a11 i : ℕ) = 1 → (a11 (other G i) : ℕ) = 1 →
    G.u i a00 + G.u i a01 = G.u i a10 + G.u i a11

/-- (G3) the opponent's action `2`, if present, is neutral for own actions `0, 1`: it pays the
average of what the opponent's actions `0` and `1` pay. -/
def Neutral (G : Game) (i : G.Player) : Prop :=
  ∀ a a' a'' : G.JointAction,
    (a (other G i) : ℕ) = 2 → (a' (other G i) : ℕ) = 0 → (a'' (other G i) : ℕ) = 1 →
    (a i : ℕ) ≤ 1 → (a' i : ℕ) = (a i : ℕ) → (a'' i : ℕ) = (a i : ℕ) →
    2 * G.u i a = G.u i a' + G.u i a''

/-- (G4) the own outside option `2`, if present, never beats the common value
`c_i = (u_i(0,0) + u_i(0,1))/2` when the opponent's actions `0, 1` are equally likely. -/
def Outside (G : Game) (i : G.Player) : Prop :=
  (∀ a20 a21 a00 a01 : G.JointAction,
    (a20 i : ℕ) = 2 → (a20 (other G i) : ℕ) = 0 → (a21 i : ℕ) = 2 → (a21 (other G i) : ℕ) = 1 →
    (a00 i : ℕ) = 0 → (a00 (other G i) : ℕ) = 0 → (a01 i : ℕ) = 0 → (a01 (other G i) : ℕ) = 1 →
    G.u i a20 + G.u i a21 ≤ G.u i a00 + G.u i a01) ∧
  (∀ a22 a00 a01 : G.JointAction,
    (a22 i : ℕ) = 2 → (a22 (other G i) : ℕ) = 2 →
    (a00 i : ℕ) = 0 → (a00 (other G i) : ℕ) = 0 → (a01 i : ℕ) = 0 → (a01 (other G i) : ℕ) = 1 →
    2 * G.u i a22 ≤ G.u i a00 + G.u i a01)

/-- The game restriction: two players, two or three actions each, and (G2)–(G4) for both
players.  (G3), (G4) are vacuous for players without a third action.  The discount is
unrestricted.  Matching pennies and a general-sum conflict game satisfy it (conjunct `CAdmissible` of the
target). -/
def gameOK (G : Game) : Prop :=
  G.k = 2 ∧ (∀ j, G.nA j ≤ 3) ∧ ∀ i : G.Player, CoreIndiff G i ∧ Neutral G i ∧ Outside G i

/-- The weight restriction: one tree type per player (types `t ≥ 3` have weight `0`). -/
def weightOK (G : Game) (w : G.Player → ℕ → ℚ) : Prop := ∀ i t, 3 ≤ t → w i t = 0

/-! ## The registered objects -/

/-- The generator language `𝓛`. -/
def L : GenLang where
  arity := 3
  gameOK := gameOK
  weightOK := weightOK
  treeOK := treeOK

/-- The constructive parameter: far mass `0`, one current sample, free weight `β ≤ 1/4`. -/
def θ : Fin L.arity → ℕ := ![0, 1, 2]

/-- The relaxed parameter: far mass up to `56/64 = 7/8`; everything else as in `θ`. -/
def θ' : Fin L.arity → ℕ := ![56, 1, 2]

/-- C.24: `θ'` relaxes `θ`, the families are nested, and the parameters differ exactly at
coordinate `0`. -/
def RegistrationStatement : Prop :=
  L.Relaxes θ θ' ∧ L.Fam θ ⊆ L.Fam θ' ∧ ∀ j : Fin L.arity, θ j ≠ θ' j ↔ j = ⟨0, by decide⟩

/-- C.24 ∧ C.27 ∧ (C.9 ∧ C.10). -/
def CRegStatement : Prop :=
  RegistrationStatement ∧ CRelaxedTotalStatement L θ' ∧ CAdmissible (L.Fam θ)

end GenLangC
end Spec

open P4 Spec.GenLangC

namespace Proof

private theorem registration : RegistrationStatement := by
  refine ⟨⟨⟨0, by decide⟩, by decide, ?_⟩, ?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro p hp
    obtain ⟨hv, hg, hw, ht⟩ := hp
    refine ⟨hv, hg, hw, ?_⟩
    intro i n hn h
    rcases ht i n hn h with hnear | ⟨q, _, _, _, _, _, hq, hbound⟩
    · exact Or.inl hnear
    · change 64 * q ≤ (0 : ℚ) at hbound
      linarith
  · intro j
    fin_cases j <;> decide

private theorem relaxedTotal : CRelaxedTotalStatement L θ' := by
  intro r hr
  change 0 < epsOf r ∧ epsOf r ≤ eTol ∧ tailStream r ∈ L.Fam θ' at hr
  exact P4.Existence.main_result.2.2.1
    (L.Fam θ') (L.Fam_subset_MAIN θ') (epsOf r) hr.1.le (tailStream r) hr.2.2

private def weights : ℕ → ℚ
  | 0 => 1 / 8
  | 1 => 1 / 8
  | 2 => 3 / 4
  | _ => 0

private theorem weights_tail (t : ℕ) (ht : 3 ≤ t) : weights t = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm]
  rfl

private def instanceFor (G : Game) : Instance where
  G := G
  w := fun _ => weights
  tailMod := fun _ _ => 3
  tree := fun i _ h => .coin 0 (by norm_num) (copyTree G i h) (.leaf (copyOut G i 0))

private theorem instanceFor_valid (G : Game) : (instanceFor G).Valid := by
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

private theorem nameGame (G : Game) (hg : gameOK G) :
    ∃ p ∈ L.Fam θ, (decodeInstance p).G = G := by
  obtain ⟨p, hp⟩ := P4.Representations.Proof.representation.1 (instanceFor G)
  refine ⟨p, ?_, congrArg Instance.G hp⟩
  change (decodeInstance p).Valid ∧ L.gameOK (decodeInstance p).G ∧
    L.weightOK (decodeInstance p).G (decodeInstance p).w ∧
    ∀ i n, (decodeInstance p).w i (n + 2) ≠ 0 →
      ∀ h, L.treeOK θ (decodeInstance p).G i n h ((decodeInstance p).tree i n h)
  rw [hp]
  refine ⟨instanceFor_valid G, hg, fun _ => weights_tail, ?_⟩
  intro i n _ h
  left
  exact ⟨0, by norm_num, .leaf (copyOut G i 0), rfl, by norm_num, trivial, by simp [curDepth]⟩

private def binaryPayoff (conflict : Bool) (i : Fin 2) (a : Fin 2 → Fin 2) : ℚ :=
  if i.val = 0 then (if (a 0).val = (a 1).val then 1 else 0)
  else if conflict && (a 1).val == 1 then 1 / 2
  else if (a 0).val = (a 1).val then 0 else 1

private def binaryGame (conflict : Bool) (δ : ℚ) (h0 : 0 ≤ δ) (h1 : δ < 1) : Game where
  k := 2
  two_le_k := le_rfl
  nA := fun _ => 2
  two_le_nA := fun _ => le_rfl
  u := binaryPayoff conflict
  u_nonneg := by
    intro i a
    unfold binaryPayoff
    split_ifs <;> norm_num
  u_le_one := by
    intro i a
    unfold binaryPayoff
    split_ifs <;> norm_num
  δ := δ
  δ_nonneg := h0
  δ_lt_one := h1

private theorem binaryGame_ok (conflict : Bool) (δ : ℚ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    gameOK (binaryGame conflict δ h0 h1) := by
  let G := binaryGame conflict δ h0 h1
  refine ⟨rfl, fun _ => by change 2 ≤ 3; decide, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · change CoreIndiff G i
    change Fin 2 at i
    fin_cases i
    · intro a00 a01 a10 a11 h00 h00' h01 h01' h10 h10' h11 h11'
      change (a00 (1 : Fin 2)).val = 0 at h00'
      change (a01 (1 : Fin 2)).val = 1 at h01'
      change (a10 (1 : Fin 2)).val = 0 at h10'
      change (a11 (1 : Fin 2)).val = 1 at h11'
      change binaryPayoff conflict 0 a00 + binaryPayoff conflict 0 a01 =
        binaryPayoff conflict 0 a10 + binaryPayoff conflict 0 a11
      change (a00 (0 : Fin 2)).val = 0 at h00
      change (a01 (0 : Fin 2)).val = 0 at h01
      change (a10 (0 : Fin 2)).val = 1 at h10
      change (a11 (0 : Fin 2)).val = 1 at h11
      norm_num [binaryPayoff, h00, h00', h01, h01', h10, h10', h11, h11']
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
      change binaryPayoff conflict 1 a00 + binaryPayoff conflict 1 a01 =
        binaryPayoff conflict 1 a10 + binaryPayoff conflict 1 a11
      change (a00 (1 : Fin 2)).val = 0 at h00
      change (a01 (1 : Fin 2)).val = 0 at h01
      change (a10 (1 : Fin 2)).val = 1 at h10
      change (a11 (1 : Fin 2)).val = 1 at h11
      cases conflict <;>
        norm_num [binaryPayoff, h00, h00', h01, h01', h10, h10', h11, h11']
  · intro a _ _ ha
    have hlt : (a (other G i)).val < 2 := (a (other G i)).isLt
    exact (hlt.ne ha).elim
  · intro a _ _ _ ha
    have hlt : (a i).val < 2 := (a i).isLt
    exact (hlt.ne ha).elim
  · intro a _ _ ha
    have hlt : (a i).val < 2 := (a i).isLt
    exact (hlt.ne ha).elim

private def actionPair (r c : Fin 2) : Fin 2 → Fin 2 := ![r, c]

private def conflictGame : Game := binaryGame true (1 / 2) (by norm_num) (by norm_num)

private theorem conflictGame_conflict : conflictGame.IsGeneralSumConflict := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h00 := hc (actionPair 0 0)
    have h01 := hc (actionPair 0 1)
    change (1 : ℚ) + 0 = c at h00
    change (0 : ℚ) + 1 / 2 = c at h01
    linarith
  · intro i
    change Fin 2 at i
    fin_cases i <;>
      exact ⟨actionPair 0 0, actionPair 1 0, by decide⟩
  · intro i j hij
    change Fin 2 at i j
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨actionPair 0 0, (1 : Fin 2), by decide⟩
    · exact ⟨actionPair 0 0, (1 : Fin 2), by decide⟩
    · exact (hij rfl).elim
  · exact ⟨actionPair 1 0, actionPair 0 0, by decide⟩

private theorem admissible : CAdmissible (L.Fam θ) := by
  refine ⟨L.Fam_subset_MAIN θ, ?_, ⟨conflictGame, conflictGame_conflict, ?_⟩⟩
  · intro δ h0 h1
    have hδ : 0 ≤ δ := le_trans (by norm_num) h0
    obtain ⟨p, hp, hG⟩ := nameGame _ (binaryGame_ok false δ hδ h1)
    refine ⟨p, hp, ?_⟩
    rw [hG]
    exact ⟨rfl, fun _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · intro δ h0 h1
    exact nameGame _ (binaryGame_ok true δ (le_trans (by norm_num) h0) h1)

end Proof

theorem main_result : CRegStatement :=
  ⟨Proof.registration, Proof.relaxedTotal, Proof.admissible⟩

end
end P4.Registration
