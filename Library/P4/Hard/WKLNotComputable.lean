import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value
import Library.P4.Model.OracleCodes
import Library.P4.Model.WeihrauchPreorder
import Library.P4.Reflective.ROTotalTotality
import Library.P4.Model.Representations
import Library.P4.Upper.Existence


namespace P4.WKLNotComputable

/-!
# WKLNotComputable — WKL is not computable; hardness transfers along `≤W`; the four identity comparisons

Everything here is stated on the frozen objects of `Library/P4/Definitions.lean`; there is no
problem-local definition besides the statements themselves.

* `WKLKleeneStatement`: an ordinary computable membership name of an infinite prefix-closed binary
  tree with no computable path (Kleene's tree).
* `WKLNotComputableStatement`: no oracle code solves `WKL` on its promise.
* `HardnessTransferStatement`: whatever `WKL` reduces to is not uniformly computable, not even on
  the instances that have a solution, and has a computable instance that has a solution and no
  computable one.
* `StrictnessTransferStatement`: whatever `WKL` reduces to does not reduce (genuinely, `≰W`) to a
  uniformly computable problem.
* `SolMonotoneStatement`: enlarging the domain inside `MAIN` and shrinking the tolerance (down to
  any `ε ≥ 0`) can only make the selection problem harder.
* The four identity comparisons of contract §4, exactly as rows B.R0.1, B.Re.1, B.C0.1, B.C1.1
  state them.
-/

open P4

/-- Kleene's tree: `WKL` has an ordinary computable instance (in the promise, with a solution)
none of whose solutions is computable. -/
def WKLKleeneStatement : Prop := WKL.HasComputableInstanceWithoutComputableSolution

/-- `WKL` is not uniformly computable. -/
def WKLNotComputableStatement : Prop := ¬ WKL.Computable

/-- Hardness transfer: if `WKL ≤W P` then `P` has no uniform algorithm, not even on the instances
that have a solution (so an instance without solutions cannot be the reason), and `P` has an
ordinary computable instance that has a solution and no computable one. -/
def HardnessTransferStatement : Prop :=
  ∀ P : Problem, WKL ≤W P →
    ¬ P.onNonempty.Computable ∧ ¬ P.Computable ∧
    P.HasComputableInstanceWithoutComputableSolution

/-- Strictness transfer: if `WKL ≤W P` and `Q` is uniformly computable, then `P ≰W Q` (genuine
non-reducibility: no reduction even from the instances of `P` that have a solution). -/
def StrictnessTransferStatement : Prop :=
  ∀ P Q : Problem, WKL ≤W P → Q.Computable → P ≰W Q

/-- Monotonicity of the selection problem: for domains `D ⊆ D' ⊆ MAIN` and tolerances
`0 ≤ ε ≤ ε'`, `Sol_{ε'}` on `D` reduces to `Sol_ε` on `D'`. -/
def SolMonotoneStatement : Prop :=
  ∀ (D D' : Set (ℕ → ℕ)) (ε ε' : ℚ), D ⊆ D' → D' ⊆ MAIN → 0 ≤ ε → ε ≤ ε' →
    SolProblem D ε' ≤W SolProblem D' ε

/-- Row B.R0.1: row comparison at `ε = 0`, direction `D_0` to `D_1`. -/
def BRowLeZeroStatement : Prop := SolProblem (D 0) 0 ≤W SolProblem (D 1) 0

/-- Row B.Re.1: row comparison at `ε = 1/128`, direction `D_0` to `D_1`. -/
def BRowLeRobustStatement : Prop := SolProblem (D 0) eTol ≤W SolProblem (D 1) eTol

/-- Row B.C0.1: column comparison on `D_0`, direction `ε = 1/128` to `ε = 0`. -/
def BColLeD0Statement : Prop := SolProblem (D 0) eTol ≤W SolProblem (D 0) 0

/-- Row B.C1.1: column comparison on `D_1`, direction `ε = 1/128` to `ε = 0`. -/
def BColLeD1Statement : Prop := SolProblem (D 1) eTol ≤W SolProblem (D 1) 0

/-- Kleene ∧ non-computability of WKL ∧ the two transfer lemmas ∧ monotonicity ∧ B.R0.1 ∧ B.Re.1 ∧
B.C0.1 ∧ B.C1.1. -/
def KleeneStatement : Prop :=
  WKLKleeneStatement ∧ WKLNotComputableStatement ∧ HardnessTransferStatement ∧
  StrictnessTransferStatement ∧ SolMonotoneStatement ∧
  BRowLeZeroStatement ∧ BRowLeRobustStatement ∧ BColLeD0Statement ∧ BColLeD1Statement

namespace Proof

open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_mono evaln_sound evaln_complete)

def diagonal (s n : ℕ) : Option ℕ := evaln s (Denumerable.ofNat Code n) n

/-- A finished computation forces the bit to be true for output zero and false otherwise. -/
def checkBit (σ : List Bool) (n : ℕ) : Bool :=
  (diagonal σ.length n).casesOn true (fun v => decide (σ.getD n false = decide (v = 0)))

def checkTree (σ : List Bool) : Bool := (List.range σ.length).all (checkBit σ)

def tree : Set (List Bool) := {σ | checkTree σ = true}

def treeName (m : ℕ) : ℕ :=
  (Encodable.decode (α := List Bool) m).casesOn 0 (fun σ => bif checkTree σ then 1 else 0)

theorem mem_tree (σ : List Bool) :
    σ ∈ tree ↔ ∀ n < σ.length, ∀ v ∈ diagonal σ.length n,
      σ.getD n false = decide (v = 0) := by
  change (List.range σ.length).all (checkBit σ) = true ↔ _
  simp only [List.all_eq_true, List.mem_range]
  apply forall_congr' fun n => imp_congr_right fun _ => ?_
  cases h : diagonal σ.length n <;> simp [checkBit, h]

theorem checkTree_primrec : Primrec checkTree := by
  apply Primrec.list_all (Primrec.list_range.comp Primrec.list_length)
  have hn : Primrec (fun a : List Bool × ℕ => a.2) := Primrec.snd
  have hd : Primrec (fun a : List Bool × ℕ => diagonal a.1.length a.2) :=
    Code.primrec_evaln.comp
      (((Primrec.list_length.comp Primrec.fst).pair ((Primrec.ofNat Code).comp hn)).pair hn)
  change Primrec (fun a : List Bool × ℕ => checkBit a.1 a.2)
  unfold checkBit
  refine Primrec.option_casesOn hd (Primrec.const true) ?_
  have hb : Primrec (fun a : (List Bool × ℕ) × ℕ => a.1.1.getD a.1.2 false) :=
    (Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) (hn.comp Primrec.fst)
  have hz : Primrec (fun a : (List Bool × ℕ) × ℕ => decide (a.2 = 0)) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide
  exact (Primrec.eq.comp hb hz).decide

theorem treeName_computable : Computable treeName := by
  apply Primrec.to_comp
  unfold treeName
  refine Primrec.option_casesOn Primrec.decode (Primrec.const 0) ?_
  exact Primrec.cond (checkTree_primrec.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)

theorem names_tree : binTreeRep.names treeName tree := by
  ext σ
  change checkTree σ = true ↔ treeName (Encodable.encode σ) = 1
  cases h : checkTree σ <;> simp [treeName, Encodable.encodek, h]

theorem tree_closed (σ τ : List Bool) (h : σ <+: τ) (hτ : τ ∈ tree) : σ ∈ tree := by
  obtain ⟨suffix, rfl⟩ := h
  apply (mem_tree σ).mpr
  intro n hn v hv
  have hlen : σ.length ≤ (σ ++ suffix).length := by simp
  have hbit := (mem_tree _).mp hτ n (lt_of_lt_of_le hn hlen) v (evaln_mono hlen hv)
  simpa only [List.getD_append σ suffix false n hn] using hbit

theorem tree_infinite : tree.Infinite := by
  classical
  let f (n : ℕ) : Bool := decide (∃ s, 0 ∈ diagonal s n)
  let stem (m : ℕ) := List.ofFn (fun i : Fin m => f i)
  apply Set.infinite_of_injective_forall_mem (f := stem)
  · intro l m h
    simpa [stem] using congrArg List.length h
  · intro m
    apply (mem_tree _).mpr
    intro n hn v hv
    rw [List.getD_eq_getElem _ _ hn, List.getElem_ofFn]
    change f n = decide (v = 0)
    by_cases hz : v = 0
    · subst v
      have hzero : ∃ s, 0 ∈ diagonal s n := ⟨(stem m).length, hv⟩
      simp only [f, hzero, decide_true]
    · have hnone : ¬ ∃ s, 0 ∈ diagonal s n := by
        rintro ⟨s, hs⟩
        exact hz (Part.mem_unique (evaln_sound hv) (evaln_sound hs))
      simp only [f, hnone, hz, decide_false]

theorem kleene : WKLKleeneStatement := by
  have hdom : tree ∈ WKLmv.dom := ⟨tree_closed, tree_infinite⟩
  have hp : treeName ∈ WKL.dom := ⟨tree, names_tree, hdom⟩
  have htotal : WKL.Total := P4.WeihrauchPreorder.Proof.wklTotal
  refine ⟨treeName, hp, treeName_computable, htotal _ hp, ?_⟩
  intro q hq hcomp
  obtain ⟨T, f, hT, _, hname, hpath⟩ := hq
  have heq : T = tree := hT.trans names_tree.symm
  rw [heq] at hpath
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hcomp.partrec)
  let n := Encodable.encode c
  have hval : q n ∈ c.eval n := by rw [hc]; exact Part.mem_some _
  obtain ⟨s, hs⟩ := evaln_complete.mp hval
  let L := max s (n + 1)
  have hn : n < L := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
  have hstage : q n ∈ diagonal L n := by
    unfold diagonal
    rw [Denumerable.ofNat_encode]
    exact evaln_mono (le_max_left _ _) hs
  have hprefix : (List.ofFn fun i : Fin L => f i) ∈ tree := hpath L
  have hindex : n < (List.ofFn fun i : Fin L => f i).length := by simpa using hn
  have hbit := (mem_tree _).mp hprefix n hindex (q n) (by simpa using hstage)
  rw [List.getD_eq_getElem _ _ hindex, List.getElem_ofFn] at hbit
  change f n = decide (q n = 0) at hbit
  have hqn : q n = if f n then 1 else 0 := hname n
  rw [hqn] at hbit
  cases h : f n <;> simp [h] at hbit

theorem computable_of_realizes {c : OCode} {p q : ℕ → ℕ}
    (hp : Computable p) (h : Realizes c p q) : Computable q := by
  have he : c.eval p = fun n => Part.some (q n) :=
    funext fun n => Part.eq_some_iff.mpr (h n)
  have hc := P4.OracleCodes.main_result.1.1 c p hp
  rw [he] at hc
  exact Partrec.nat_iff.mpr hc

theorem computable_pair {p q : ℕ → ℕ} (hp : Computable p) (hq : Computable q) :
    Computable (pairStream p q) := by
  obtain ⟨c, hc⟩ := P4.OracleCodes.Proof.totalCode hp
  obtain ⟨d, hd⟩ := P4.OracleCodes.Proof.totalCode hq
  obtain ⟨_, _, pairC, _, _, hpair⟩ := P4.WeihrauchPreorder.Proof.streamCodes
  have h₀ : Computable (fun _ : ℕ => (0 : ℕ)) := Computable.const 0
  have hcp : Realizes c (fun _ => 0) p := fun n => by rw [hc]; exact Part.mem_some _
  have hdq : Realizes d (fun _ => 0) q := fun n => by rw [hd]; exact Part.mem_some _
  exact computable_of_realizes h₀ (hpair hcp hdq)

theorem not_computable_of_instance {P : Problem}
    (h : P.HasComputableInstanceWithoutComputableSolution) : ¬ P.Computable := by
  obtain ⟨p, hp, hpc, _, hno⟩ := h
  rintro ⟨c, hc⟩
  obtain ⟨q, hq, hsol⟩ := hc p hp
  exact hno q hsol (computable_of_realizes hpc hq)

theorem hardness : HardnessTransferStatement := by
  intro P h
  obtain ⟨p, hp, hpc, _, hno⟩ := kleene
  obtain ⟨H, K, hHK⟩ := h
  obtain ⟨p', hH, hp', hne, hK⟩ := hHK p hp
  have no_solution : ∀ q' ∈ P.sol p', ¬ Computable q' := by
    intro q' hq' hq'c
    obtain ⟨q, hq, hsol⟩ := hK q' hq'
    exact hno q hsol (computable_of_realizes (computable_pair hpc hq'c) hq)
  have hp'c := computable_of_realizes hpc hH
  have witness : P.HasComputableInstanceWithoutComputableSolution :=
    ⟨p', hp', hp'c, hne, no_solution⟩
  have witnessNonempty : P.onNonempty.HasComputableInstanceWithoutComputableSolution :=
    ⟨p', ⟨hp', hne⟩, hp'c, hne, no_solution⟩
  exact ⟨not_computable_of_instance witnessNonempty, not_computable_of_instance witness, witness⟩

theorem strictness : StrictnessTransferStatement := by
  intro P Q hP hQ h
  obtain ⟨p, hp, hpc, hne, hno⟩ := (hardness P hP).2.2
  obtain ⟨H, K, hHK⟩ := h
  obtain ⟨p', hH, hp', _, hK⟩ := hHK p ⟨hp, hne⟩
  obtain ⟨c, hc⟩ := hQ
  obtain ⟨q', hq', hsol'⟩ := hc p' hp'
  obtain ⟨q, hq, hsol⟩ := hK q' hsol'
  have hq'c := computable_of_realizes (computable_of_realizes hpc hH) hq'
  exact hno q hsol (computable_of_realizes (computable_pair hpc hq'c) hq)

theorem sol_monotone : SolMonotoneStatement := by
  intro D D' ε ε' hsub hmain hε hle
  obtain ⟨_, oddC, _, _, hodd, _⟩ := P4.WeihrauchPreorder.Proof.streamCodes
  have htotal := P4.Existence.main_result.2.2.1 D' hmain ε hε
  refine ⟨OCode.oracle, oddC, ?_⟩
  intro p hp
  have hp' : p ∈ (SolProblem D' ε).dom := hsub hp
  refine ⟨p, realizes_oracle p, hp', htotal p hp', ?_⟩
  intro q hq
  obtain ⟨x, hx, hname⟩ := hq
  have hcast : ((ε : ℝ) : EReal) ≤ ((ε' : ℝ) : EReal) := by exact_mod_cast hle
  exact ⟨q, hodd p q, x, fun i h => (hx i h).trans hcast, hname⟩

end Proof

theorem main_result : KleeneStatement := by
  have he : 0 ≤ eTol := by norm_num [eTol]
  refine ⟨Proof.kleene, Proof.not_computable_of_instance Proof.kleene,
    Proof.hardness, Proof.strictness, Proof.sol_monotone, ?_, ?_, ?_, ?_⟩
  · exact Proof.sol_monotone _ _ 0 0 D_zero_subset_D_one (Dδ_subset_MAIN 1 _) le_rfl le_rfl
  · exact Proof.sol_monotone _ _ eTol eTol D_zero_subset_D_one (Dδ_subset_MAIN 1 _) he le_rfl
  · exact Proof.sol_monotone _ _ 0 eTol (fun _ h => h) (Dδ_subset_MAIN 0 _) le_rfl he
  · exact Proof.sol_monotone _ _ 0 eTol (fun _ h => h) (Dδ_subset_MAIN 1 _) le_rfl he

end P4.WKLNotComputable
