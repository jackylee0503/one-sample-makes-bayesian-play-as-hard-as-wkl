import Library.P4.Targets


namespace P4.WeihrauchPreorder

/-!
# WeihrauchPreorder — `≤W` is a preorder; the nonempty promise is harmless; audit of the negative targets

Two frozen targets of `Library/P4/Targets.lean`, unchanged — ordinary Weihrauch reducibility with
explicit one-call oracle-code reductions is reflexive on total problems and transitive (S.16), and
`Problem.onNonempty` changes nothing on total problems (first sentence of S.23) — together with the
machine-checkable part of the audit that the second sentence of S.23 demands:

> every negative target in `Library/P4/Targets.lean` (non-reducibility, non-computability,
> strictness, computable instance without computable solution) is stated with `≰W`, with
> `onNonempty`, or with an explicit nonemptiness clause, so that no instance without solutions
> proves it.

The audit list is in `informal.md` (section "Audit of the negative targets") and every line of it
that is a syntactic fact is checked by `rfl` in `NonVacuity.lean`.  Two targets are **not**
literally of one of the three forms, and for each the fact that makes it harmless is a conjunct
below, so that S.23 is not credited on a reading of the list alone:

* `BDeltaFailureStatement` is a bare `¬ WKL ≤W …`.  The reduced problem is `WKL`, which is total
  (`WKLTotalStatement`), so the bare negation is the genuine `≰W`
  (`BDeltaFailureAuditStatement`).
* `CStageIndependentFailsStatement F` is `∃ p ∈ F, ∀ x, … → x ∉ Sol_e`, with no nonemptiness
  clause; it occurs in the targets only as a conjunct of `CPositiveStatement`, next to
  `CSolves F c`, and `CSolves F c` gives every member of `F` an `e`-solution
  (`CSolvesNonemptyStatement`).
-/

open P4

/-- WKL is total on its promise: every membership name of an infinite prefix-closed binary tree
has a named infinite path (Kőnig's lemma for binary trees). -/
def WKLTotalStatement : Prop := WKL.Total

/-- The one bare negation among the frozen targets is the genuine non-reducibility: the negative
answer to the §4 parameter extension holds iff some rational `0 < δ < 1` has `WKL ≰W Sol_e` on
`D_1` at discount `δ`. -/
def BDeltaFailureAuditStatement : Prop :=
  BDeltaFailureStatement ↔ ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧ WKL ≰W SolProblem (Dδ 1 δ) eTol

/-- An algorithm for a family (the first half of C correctness) leaves no member of the family
without an `e`-solution.  Hence the witness of `CStageIndependentFailsStatement F` inside
`CPositiveStatement` is never an empty instance. -/
def CSolvesNonemptyStatement : Prop :=
  ∀ (F : Set (ℕ → ℕ)) (c : OCode), CSolves F c →
    ∀ p ∈ F, ((decodeInstance p).Sol eTol).Nonempty

/-- S.16 ∧ S.23 (each exactly as frozen in `P4.Targets`) ∧ the three audit facts of S.23. -/
def WeihStatement : Prop :=
  SWeihrauchPreorderStatement ∧ SNonemptyPromiseStatement ∧
  WKLTotalStatement ∧ BDeltaFailureAuditStatement ∧ CSolvesNonemptyStatement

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

theorem primitiveCode {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ c : OCode, ∀ g n, c.eval g n = Part.some (f n) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf.to_comp.partrec)
  exact ⟨embed c, fun g n => congrFun ((eval_embed g c).trans hc) n⟩

def substitute (d : OCode) : OCode → OCode
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => d
  | .pair f g => .pair (substitute d f) (substitute d g)
  | .comp f g => .comp (substitute d f) (substitute d g)
  | .prec f g => .prec (substitute d f) (substitute d g)
  | .rfind' f => .rfind' (substitute d f)

theorem eval_substitute (c : OCode) {d : OCode} {g q : ℕ → ℕ} (hd : Realizes d g q) :
    (substitute d c).eval g = c.eval q := by
  have hd' : d.eval g = fun n => Part.some (q n) :=
    funext fun n => Part.eq_some_iff.mpr (hd n)
  induction c <;> simp only [substitute, OCode.eval, *] <;> rfl

theorem realizes_substitute {c d : OCode} {g q r : ℕ → ℕ}
    (hd : Realizes d g q) (hc : Realizes c q r) : Realizes (substitute d c) g r := by
  intro n
  rw [eval_substitute c hd]
  exact hc n

theorem eval_comp (g : ℕ → ℕ) (c d : OCode) (n : ℕ) :
    (OCode.comp c d).eval g n = (d.eval g n).bind (fun a => c.eval g a) := rfl

theorem eval_pair (g : ℕ → ℕ) (c d : OCode) (n : ℕ) :
    (OCode.pair c d).eval g n = (c.eval g n).bind (fun a => (d.eval g n).map (Nat.pair a)) := by
  simp [OCode.eval, Seq.seq, ← Part.bind_some_eq_map, Part.bind_assoc, Part.bind_some]

theorem streamCodes :
    ∃ evenC oddC : OCode, ∃ pairC : OCode → OCode → OCode,
      (∀ p q, Realizes evenC (pairStream p q) p) ∧
      (∀ p q, Realizes oddC (pairStream p q) q) ∧
      (∀ {c d g p q}, Realizes c g p → Realizes d g q →
        Realizes (pairC c d) g (pairStream p q)) := by
  have twice : Primrec (fun n : ℕ => 2 * n) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  obtain ⟨evenIndex, heven⟩ := primitiveCode twice
  obtain ⟨oddIndex, hodd⟩ := primitiveCode (Primrec.succ.comp twice)
  obtain ⟨half, hhalf⟩ := primitiveCode (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
  let select (w : ℕ) := if w.unpair.1 % 2 = 0 then w.unpair.2.unpair.1 else w.unpair.2.unpair.2
  have first : Primrec (fun w : ℕ => w.unpair.1) := Primrec.fst.comp Primrec.unpair
  have second : Primrec (fun w : ℕ => w.unpair.2) := Primrec.snd.comp Primrec.unpair
  have hselect : Primrec select :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp first (Primrec.const 2)) (Primrec.const 0))
      (first.comp second) (second.comp second)
  obtain ⟨selector, hselector⟩ := primitiveCode hselect
  let index : OCode := .pair .left .right
  refine ⟨.comp .oracle evenIndex, .comp .oracle oddIndex,
    fun c d => .comp selector (.pair index (.comp (.pair c d) half)), ?_, ?_, ?_⟩
  · intro p q n
    have hm : 2 * n % 2 = 0 := by omega
    have hd : 2 * n / 2 = n := by omega
    simp [heven, Part.bind_some, OCode.eval, pairStream, hm, hd]
  · intro p q n
    have hd : (2 * n + 1) / 2 = n := by omega
    simp [hodd, Part.bind_some, OCode.eval, pairStream, hd, Nat.succ_eq_add_one]
  · intro c d g p q hc hd n
    have hc' := Part.eq_some_iff.mpr (hc (n / 2))
    have hd' := Part.eq_some_iff.mpr (hd (n / 2))
    have hindex : index.eval g n = Part.some n := by
      change (OCode.pair .left .right).eval g n = Part.some n
      rw [eval_pair]
      simp only [OCode.eval, Part.bind_some, Part.map_some, Nat.pair_unpair]
    have hvalues : (OCode.comp (.pair c d) half).eval g n =
        Part.some (Nat.pair (p (n / 2)) (q (n / 2))) := by
      rw [eval_comp, hhalf, Part.bind_some]
      change (OCode.pair c d).eval g (n / 2) = _
      rw [eval_pair, hc', hd', Part.bind_some, Part.map_some]
    change pairStream p q n ∈ (OCode.comp selector (.pair index (.comp (.pair c d) half))).eval g n
    rw [eval_comp, eval_pair, hindex, Part.bind_some, hvalues, Part.map_some, Part.bind_some,
      hselector]
    simp only [select, Nat.unpair_pair, pairStream, Part.mem_some_iff]

theorem preorder : SWeihrauchPreorderStatement := by
  obtain ⟨evenC, oddC, pairC, heven, hodd, hpair⟩ := streamCodes
  constructor
  · intro P hP
    refine ⟨.oracle, oddC, fun p hp => ⟨p, realizes_oracle p, hp, hP p hp, ?_⟩⟩
    exact fun q hq => ⟨q, hodd p q, hq⟩
  · rintro P Q R ⟨H₁, K₁, h₁⟩ ⟨H₂, K₂, h₂⟩
    -- Recompute the first query from the original input, then reconstruct its answer.
    let toK₂ := pairC (substitute evenC H₁) oddC
    let toK₁ := pairC evenC (substitute toK₂ K₂)
    refine ⟨substitute H₁ H₂, substitute toK₁ K₁, ?_⟩
    intro p hp
    obtain ⟨p', hp', hp'Q, _, post₁⟩ := h₁ p hp
    obtain ⟨p'', hp'', hp''R, nonempty, post₂⟩ := h₂ p' hp'Q
    refine ⟨p'', realizes_substitute (c := H₂) (d := H₁) hp' hp'', hp''R, nonempty, ?_⟩
    intro q'' hq''
    obtain ⟨q', hq', hq'Q⟩ := post₂ q'' hq''
    obtain ⟨q, hq, hqP⟩ := post₁ q' hq'Q
    have fromEven := heven p q''
    have input₂ : Realizes toK₂ (pairStream p q'') (pairStream p' q'') :=
      hpair (realizes_substitute (c := H₁) (d := evenC) fromEven hp') (hodd p q'')
    have input₁ : Realizes toK₁ (pairStream p q'') (pairStream p q') :=
      hpair fromEven (realizes_substitute (c := K₂) (d := toK₂) input₂ hq')
    exact ⟨q, realizes_substitute (c := K₁) (d := toK₁) input₁ hq, hqP⟩

theorem onNonempty_eq (P : Problem) (hP : P.Total) : P.onNonempty = P := by
  cases P with
  | mk dom sol =>
    change Problem.mk {p | p ∈ dom ∧ (sol p).Nonempty} sol = Problem.mk dom sol
    rw [Problem.mk.injEq]
    exact ⟨Set.ext fun p => ⟨And.left, fun hp => ⟨hp, hP p hp⟩⟩, rfl⟩

theorem nonemptyPromise : SNonemptyPromiseStatement := by
  refine ⟨fun P p hp => hp.2, onNonempty_eq, ?_⟩
  intro P Q hP
  unfold NotWeihrauchReducible
  rw [onNonempty_eq P hP]

theorem wklTotal : WKLTotalStatement := by
  classical
  intro p hp
  rcases hp with ⟨T, hT, closed, infinite⟩
  let extensions (s : List Bool) : Set (List Bool) := {t | t ∈ T ∧ s <+: t}
  let good (s : List Bool) : Prop := (extensions s).Infinite
  have root : good [] := infinite.mono fun t ht => ⟨ht, ⟨t, rfl⟩⟩
  have mem_tree {s : List Bool} (hs : good s) : s ∈ T := by
    obtain ⟨t, ht, hprefix⟩ := Set.Infinite.nonempty hs
    exact closed s t hprefix ht
  have child {s : List Bool} (hs : good s) : good (s ++ [false]) ∨ good (s ++ [true]) := by
    have covers : extensions s ⊆ {s} ∪ (extensions (s ++ [false]) ∪ extensions (s ++ [true])) := by
      rintro t ⟨ht, u, rfl⟩
      cases u with
      | nil => exact Or.inl (by simp)
      | cons b u =>
        have hprefix : s ++ [b] <+: s ++ b :: u := ⟨u, by simp⟩
        cases b with
        | false => exact Or.inr (Or.inl ⟨ht, hprefix⟩)
        | true => exact Or.inr (Or.inr ⟨ht, hprefix⟩)
    rcases Set.infinite_union.mp (hs.mono covers) with hsingle | hchildren
    · exact (hsingle (Set.finite_singleton s)).elim
    · exact Set.infinite_union.mp hchildren
  let bit (s : List Bool) : Bool := decide (¬good (s ++ [false]))
  have good_next {s : List Bool} (hs : good s) : good (s ++ [bit s]) := by
    by_cases h : good (s ++ [false])
    · simp [bit, h]
    · simpa [bit, h] using (child hs).resolve_left h
  let stem (n : ℕ) : List Bool := Nat.rec [] (fun _ s => s ++ [bit s]) n
  let f (n : ℕ) : Bool := bit (stem n)
  have stem_good (n : ℕ) : good (stem n) := by
    induction n with
    | zero => exact root
    | succ n ih => exact good_next ih
  have stem_eq (n : ℕ) : stem n = List.ofFn (fun i : Fin n => f i) := by
    induction n with
    | zero => simp [stem]
    | succ n ih =>
      change stem n ++ [f n] = _
      rw [List.ofFn_succ']
      change stem n ++ [f n] = (List.ofFn (fun i : Fin n => f i)).concat (f n)
      rw [← ih, List.concat_eq_append]
  refine ⟨fun n => if f n then 1 else 0, T, f, hT, ⟨closed, infinite⟩, fun _ => rfl, ?_⟩
  intro n
  rw [← stem_eq]
  exact mem_tree (stem_good n)

theorem deltaAudit : BDeltaFailureAuditStatement := by
  unfold BDeltaFailureAuditStatement BDeltaFailureStatement
  refine exists_congr fun δ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact (nonemptyPromise.2.2 WKL (SolProblem (Dδ 1 δ) eTol) wklTotal).symm

theorem solvesNonempty : CSolvesNonemptyStatement := by
  intro F c hc p hp
  let r := consStream (Nat.pair 2 127) p
  have he : epsOf r = eTol := by
    norm_num [r, epsOf, consStream, ratOfNat, Nat.unpair_pair, eTol]
  have ht : tailStream r = p := rfl
  have hr : r ∈ (SolProblemUpos F).dom := by
    change 0 < epsOf r ∧ epsOf r ≤ eTol ∧ tailStream r ∈ F
    rw [he, ht]
    exact ⟨by norm_num [eTol], le_rfl, hp⟩
  obtain ⟨q, _, hq⟩ := hc r hr
  change q ∈ (SolProblem F (epsOf r)).sol (tailStream r) at hq
  rw [he, ht] at hq
  obtain ⟨x, hx, _⟩ := hq
  exact ⟨x, hx⟩

end Proof

theorem main_result : WeihStatement :=
  ⟨Proof.preorder, Proof.nonemptyPromise, Proof.wklTotal, Proof.deltaAudit,
    Proof.solvesNonempty⟩

end P4.WeihrauchPreorder
