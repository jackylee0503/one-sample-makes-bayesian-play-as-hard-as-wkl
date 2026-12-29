import Library.P4.Targets
import Library.P4.Model.BayesSpine
import Library.P4.Model.Value
import Library.P4.Model.OracleCodes
import Library.P4.Model.WeihrauchPreorder
import Library.P4.Reflective.ROTotalTotality
import Library.P4.Model.Representations
import Library.P4.Model.Bellman
import Library.P4.Upper.Existence
import Library.P4.Upper.Continuity


namespace P4.TreeReduction

/-!
# TreeReduction — the upper bound: `Sol_ε ≤W WKL` on MAIN, uniformly in `ε ∈ [0, e]`

`UTreeConstructionStatement` (U.3, U.10), `UReductionStatement` (U.2) and
`MainLeCalibrationStatement` (U.14) are the frozen targets of `Library/P4/Targets.lean`,
unchanged.  The two problem-local statements freeze the effectiveness clauses that rows U.4 and
U.6 demand beyond their frozen existence halves (proved in waves w01, w02):

* `UViolationEffectiveStatement` (U.4): one oracle code enumerates, from `(ε, p)`, certified
  violation witnesses — a player, a history and a rational box on finitely many coordinates on
  which the gap at that player and history exceeds `ε` — such that every non-solution lies in an
  enumerated box; and a second oracle code finds such a witness from a name of the non-solution.
* `UTruncatedOptimumStatement` (U.6): at every horizon the truncated optimum is attained by one
  pure continuation, and one oracle code computes it to any precision from the instance name and
  a name of the profile.

The last conjuncts are the upper halves of the two `ε = 0` cells with calibration `Cal.wkl`
(B.00.2, B.10.2) and their common generalization to every subdomain of MAIN.

`hcOpen` is the box language of problem P4ROUP (wave w02), restated; boxes are read on profiles
through `profTable`.
-/

open P4

/-- The basic open subset of `ℝ^ℕ` coded by `c`.  `listOf c` is a finite list of entries; an entry
`e` constrains the coordinate `nth e 0` to the open interval
`(ratOfNat (nth e 1), ratOfNat (nth e 2))`.  An entry with `lo ≥ hi` makes the set empty; the
empty list codes the whole space. -/
def hcOpen (c : ℕ) : Set (ℕ → ℝ) :=
  {x | ∀ e ∈ listOf c,
    ((ratOfNat (nth e 1) : ℚ) : ℝ) < x (nth e 0) ∧ x (nth e 0) < ((ratOfNat (nth e 2) : ℚ) : ℝ)}

/-- The table of a profile: index `⟨i, ⟨code h, a⟩⟩` holds the coordinate `x_i(a | h)`.  Indices
are read through the total decoders, so every index holds some coordinate and the coordinate
`(i, h, a)` sits (at least) at `Nat.pair i (Nat.pair (codeHist h) a)`. -/
def profTable (G : Game) (x : Profile G) : ℕ → ℝ := fun m =>
  (x (G.decodePlayer m.unpair.1)).prob (G.decodeHist m.unpair.2.unpair.1)
    (G.decodeAct (G.decodePlayer m.unpair.1) m.unpair.2.unpair.2)

/-- U.4, effectiveness clause.  Codes `E` (enumerator) and `S` (search) such that for every input
`r = ε·p` with rational `0 ≤ ε ≤ e` and `p ∈ MAIN`, `E` computes a stream `e` whose entry `e k`
codes a triple `[i, code h, box]` with:

* soundness: every profile whose table lies in the box has gap `> ε` at player `i`, history `h`
  (so each enumerated entry is a finite violation witness in the sense of
  `UFiniteViolationStatement`: finitely many coordinates, rational open intervals);
* completeness: every profile outside `Sol_ε` lies in the box of some entry;
* effective search: from `r` and **any** name of a profile outside `Sol_ε`, `S` computes the index
  of an entry whose box contains it. -/
def UViolationEffectiveStatement : Prop :=
  ∃ E S : OCode, ∀ r ∈ (SolProblemU MAIN).dom, ∃ e : ℕ → ℕ, Realizes E r e ∧
    (∀ (k : ℕ) (y : Profile (decodeInstance (tailStream r)).G),
      profTable (decodeInstance (tailStream r)).G y ∈ hcOpen (nth (e k) 2) →
      ((((epsOf r : ℚ) : ℝ)) : EReal) < (decodeInstance (tailStream r)).d y
        ((decodeInstance (tailStream r)).G.decodePlayer (nth (e k) 0))
        ((decodeInstance (tailStream r)).G.decodeHist (nth (e k) 1))) ∧
    (∀ x : Profile (decodeInstance (tailStream r)).G,
      x ∉ (decodeInstance (tailStream r)).Sol (epsOf r) →
      (∃ k, profTable (decodeInstance (tailStream r)).G x ∈ hcOpen (nth (e k) 2)) ∧
      ∀ q : ℕ → ℕ, NamesProfile (decodeInstance (tailStream r)).G q x →
        ∃ k, Realizes S (pairStream r q) (fun _ => k) ∧
          profTable (decodeInstance (tailStream r)).G x ∈ hcOpen (nth (e k) 2))

/-- U.6, finite-computability clause.  (a) At every horizon `N` one pure continuation dominates
every behavioral continuation (the supremum over behavioral continuations of the truncated value
is a maximum over deterministic action plans).  (b) One oracle code computes that optimum: from an
instance name `p ∈ MAIN` and any name `q` of any profile `x`, entry `⟨i, ⟨code h, ⟨N, n⟩⟩⟩` of the
output is a rational within `2^{-n}` of the optimal `N`-step truncated value of player `i` at `h`
against `μ_i^x`.  (By `SOracleFiniteUseStatement` each entry reads finitely many entries of `p`
and `q`, hence finitely many coordinates of `x`.) -/
def UTruncatedOptimumStatement : Prop :=
  (∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (N : ℕ),
    ∃ π : Strategy I.G i, π.IsPure ∧ ∀ ρ : Strategy I.G i, I.VN x i ρ N h ≤ I.VN x i π N h) ∧
  ∃ c : OCode, ∀ p ∈ MAIN, ∀ (x : Profile (decodeInstance p).G) (q : ℕ → ℕ),
    NamesProfile (decodeInstance p).G q x →
    ∃ v : ℕ → ℕ, Realizes c (pairStream p q) v ∧
      ∀ (i : (decodeInstance p).G.Player) (h : (decodeInstance p).G.History) (N n : ℕ),
        ∃ π : Strategy (decodeInstance p).G i, π.IsPure ∧
          (∀ ρ : Strategy (decodeInstance p).G i,
            (decodeInstance p).VN x i ρ N h ≤ (decodeInstance p).VN x i π N h) ∧
          |((ratOfNat (v (Nat.pair i (Nat.pair (codeHist h) (Nat.pair N n)))) : ℚ) : ℝ)
            - (decodeInstance p).VN x i π N h| ≤ (1 / 2 : ℝ) ^ n

/-- Upper bound on every subdomain of MAIN at every fixed tolerance `ε ∈ [0, e]` (in particular on
the four cells `D_0`, `D_1` × `0`, `1/128`). -/
def USubdomainUpperStatement : Prop :=
  ∀ D : Set (ℕ → ℕ), D ⊆ MAIN → ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → SolProblem D ε ≤W WKL

/-- Row B.00.2 with calibration `Cal.wkl`: upper half of `BCellDegreeStatement 0 0 Cal.wkl`. -/
def BD0ZeroUpperStatement : Prop := SolProblem (D 0) 0 ≤W Cal.wkl.problem

/-- Row B.10.2 with calibration `Cal.wkl`: upper half of `BCellDegreeStatement 1 0 Cal.wkl`. -/
def BD1ZeroUpperStatement : Prop := SolProblem (D 1) 0 ≤W Cal.wkl.problem

/-- U.4 (effectiveness) ∧ U.6 (finite computability) ∧ U.3/U.10 ∧ U.2 ∧ U.14 (the last three
exactly as frozen in `P4.Targets`) ∧ the subdomain form ∧ B.00.2 ∧ B.10.2. -/
def UTreeStatement : Prop :=
  UViolationEffectiveStatement ∧ UTruncatedOptimumStatement ∧
  UTreeConstructionStatement ∧ UReductionStatement ∧ MainLeCalibrationStatement ∧
  USubdomainUpperStatement ∧ BD0ZeroUpperStatement ∧ BD1ZeroUpperStatement

namespace Proof

namespace Hilbert

/-- The closed subset of the Hilbert cube named by `p`: the cube `[0,1]^ℕ` minus the basic open
sets `hcOpen (p 0), hcOpen (p 1), …`. -/
def hcSet (p : ℕ → ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ n, 0 ≤ x n ∧ x n ≤ 1) ∧ ∀ k, x ∉ hcOpen (p k)}

def numerator (g : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => 2 * numerator g i h + (if g (Nat.pair i h) = 1 then 1 else 0)

theorem numerator_agrees {g g' : ℕ → ℕ} (i h : ℕ)
    (agree : ∀ t < h, g (Nat.pair i t) = g' (Nat.pair i t)) :
    numerator g i h = numerator g' i h := by
  induction h with
  | zero => rfl
  | succ h ih =>
      rw [numerator, numerator, ih (fun t ht => agree t (by omega)), agree h (by omega)]

noncomputable def lower (g : ℕ → ℕ) (i h : ℕ) : ℝ := numerator g i h / (2 : ℝ)^h
noncomputable def upper (g : ℕ → ℕ) (i h : ℕ) : ℝ := ((numerator g i h : ℝ) + 1) / (2 : ℝ)^h

theorem lower_zero (g : ℕ → ℕ) (i : ℕ) : lower g i 0 = 0 := by simp [lower, numerator]
theorem upper_zero (g : ℕ → ℕ) (i : ℕ) : upper g i 0 = 1 := by simp [upper, numerator]

theorem width (g : ℕ → ℕ) (i h : ℕ) : upper g i h - lower g i h = (1 / 2 : ℝ)^h := by
  rw [upper, lower, ← sub_div, add_sub_cancel_left, div_pow, one_pow]

theorem nested (g : ℕ → ℕ) (i h : ℕ) :
    lower g i h ≤ lower g i (h + 1) ∧ upper g i (h + 1) ≤ upper g i h := by
  unfold lower upper
  simp only [numerator, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  by_cases hb : g (Nat.pair i h) = 1 <;> simp only [hb, ite_true, ite_false, Nat.cast_one, Nat.cast_zero]
  all_goals
    constructor
    · rw [div_mul_eq_div_div,
        le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← mul_div_right_comm,
        div_le_div_iff_of_pos_right (by positivity)]
      linarith
    · rw [div_mul_eq_div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
        ← mul_div_right_comm, div_le_div_iff_of_pos_right (by positivity)]
      linarith

theorem lower_mono (g : ℕ → ℕ) (i : ℕ) : Monotone (lower g i) :=
  monotone_nat_of_le_succ (fun h => (nested g i h).1)

theorem upper_anti (g : ℕ → ℕ) (i : ℕ) : Antitone (upper g i) :=
  antitone_nat_of_succ_le (fun h => (nested g i h).2)

-- The supremum of the lower endpoints belongs to every nested interval.
noncomputable def point (g : ℕ → ℕ) (i : ℕ) : ℝ := sSup (Set.range (lower g i))

theorem point_bounds (g : ℕ → ℕ) (i h : ℕ) :
    lower g i h ≤ point g i ∧ point g i ≤ upper g i h := by
  have bound (j k : ℕ) : lower g i j ≤ upper g i k := by
    have mid : lower g i (max j k) ≤ upper g i (max j k) := by
      have hw := width g i (max j k)
      have hp : 0 ≤ (1 / 2 : ℝ) ^ max j k := by positivity
      linarith
    exact (lower_mono g i (le_max_left _ _)).trans (mid.trans (upper_anti g i (le_max_right _ _)))
  exact ⟨le_csSup ⟨upper g i 0, by rintro _ ⟨j, rfl⟩; exact bound j 0⟩ ⟨h, rfl⟩,
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact bound j h)⟩

-- Repeated bisection keeps the rescaled coordinate in [0,1], including at 1.
noncomputable def residual (x : ℝ) : ℕ → ℝ
  | 0 => x
  | h + 1 => if residual x h < 1 / 2 then 2 * residual x h else 2 * residual x h - 1

noncomputable def digit (x : ℕ → ℝ) (j : ℕ) : Bool :=
  if residual (x j.unpair.1) j.unpair.2 < 1 / 2 then false else true

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem residual_bounds {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (h : ℕ) :
    0 ≤ residual x h ∧ residual x h ≤ 1 := by
  induction h with
  | zero => exact hx
  | succ h ih =>
      rw [residual]
      split
      · constructor <;> linarith [ih.1]
      · rename_i hn
        have := le_of_not_gt hn
        constructor <;> linarith [ih.2]

theorem digit_spec (x : ℕ → ℝ) (i h : ℕ) :
    x i * 2^h = (numerator (bit ∘ digit x) i h : ℝ) + residual (x i) h := by
  induction h with
  | zero => simp [numerator, residual]
  | succ h ih =>
      simp only [pow_succ, ← mul_assoc, ih, numerator, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Function.comp_apply, digit, Nat.unpair_pair, residual]
      split <;> simp [bit, *] <;> ring

theorem digit_bounds {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i h : ℕ) :
    lower (bit ∘ digit x) i h ≤ x i ∧ x i ≤ upper (bit ∘ digit x) i h := by
  unfold lower upper
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), digit_spec]
  exact ⟨by linarith [(residual_bounds (hx i) h).1],
    by linarith [(residual_bounds (hx i) h).2]⟩

def pathPrefix (f : ℕ → Bool) (m : ℕ) : List Bool := List.ofFn (fun j : Fin m => f j)

def reads (σ : List Bool) (j : ℕ) : ℕ := bit (σ.getD j false)

theorem reads_path (f : ℕ → Bool) {m j : ℕ} (hj : j < m) :
    reads (pathPrefix f m) j = bit (f j) := by
  simp [reads, pathPrefix, hj]

-- At depth h, test a box only once the prefix has supplied its first h digits
-- for every coordinate mentioned in the box.
def kills (σ : List Bool) (c h : ℕ) : Prop :=
  ∀ e ∈ listOf c,
    Nat.pair (nth e 0) h < σ.length ∧
    ratOfNat (nth e 1) < (numerator (reads σ) (nth e 0) h : ℚ) / 2^h ∧
    ((numerator (reads σ) (nth e 0) h : ℚ) + 1) / 2^h < ratOfNat (nth e 2)

theorem kills_iff (σ : List Bool) (c h : ℕ) :
    kills σ c h ↔ ∀ e ∈ listOf c,
      Nat.pair (nth e 0) h < σ.length ∧
      (ratOfNat (nth e 1) : ℝ) < lower (reads σ) (nth e 0) h ∧
      upper (reads σ) (nth e 0) h < (ratOfNat (nth e 2) : ℝ) := by
  unfold kills lower upper
  refine forall_congr' fun e => imp_congr_right fun _ => ?_
  refine and_congr_right fun _ => and_congr ?_ ?_
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ) (p := ratOfNat (nth e 1))
        (q := (numerator (reads σ) (nth e 0) h : ℚ) / 2^h)).symm
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
        Rat.cast_add, Rat.cast_one] using
      (Rat.cast_lt (K := ℝ) (p := ((numerator (reads σ) (nth e 0) h : ℚ) + 1) / 2^h)
        (q := ratOfNat (nth e 2))).symm

def tree (p : ℕ → ℕ) : Set (List Bool) :=
  {σ | ∀ k < σ.length, ∀ h < σ.length, ¬ kills σ (p k) h}

theorem agrees_prefix {σ τ : List Bool} (hs : σ <+: τ) {j : ℕ} (hj : j < σ.length) :
    reads σ j = reads τ j := by
  obtain ⟨suffix, rfl⟩ := hs
  rw [reads, reads, List.getD_append _ _ _ _ hj]

theorem tree_prefix (p : ℕ → ℕ) (σ τ : List Bool) (hs : σ <+: τ) (ht : τ ∈ tree p) :
    σ ∈ tree p := by
  intro k hk h hh hkill
  apply ht k (hk.trans_le hs.length_le) h (hh.trans_le hs.length_le)
  intro e he
  obtain ⟨havail, hl, hu⟩ := hkill e he
  have hn := numerator_agrees (nth e 0) h (fun t ht =>
    agrees_prefix hs ((Nat.pair_lt_pair_right _ ht).trans havail))
  exact ⟨havail.trans_le hs.length_le, by simpa only [← hn] using hl,
    by simpa only [← hn] using hu⟩

theorem path_num {f : ℕ → Bool} {i h m : ℕ} (hm : Nat.pair i h < m) :
    numerator (reads (pathPrefix f m)) i h = numerator (bit ∘ f) i h :=
  numerator_agrees i h (fun _ ht => reads_path f ((Nat.pair_lt_pair_right _ ht).trans hm))

theorem witness_path {p : ℕ → ℕ} {x : ℕ → ℝ} (hx : x ∈ hcSet p) (m : ℕ) :
    pathPrefix (digit x) m ∈ tree p := by
  intro k _ h _ hkill
  apply hx.2 k
  intro e he
  obtain ⟨hm, hl, hu⟩ := (kills_iff _ _ _).mp hkill e he
  have hm' : Nat.pair (nth e 0) h < m := by simpa [pathPrefix] using hm
  have hn := path_num (f := digit x) hm'
  have hb := digit_bounds hx.1 (nth e 0) h
  exact ⟨(by simpa only [lower, hn] using hl : _ < lower (bit ∘ digit x) (nth e 0) h) |>.trans_le hb.1,
    hb.2.trans_lt (by simpa only [upper, hn] using hu)⟩

theorem eventually_kills {p : ℕ → ℕ} {f : ℕ → Bool} {k : ℕ}
    (hx : point (bit ∘ f) ∈ hcOpen (p k)) :
    ∃ m h, k < m ∧ h < m ∧ kills (pathPrefix f m) (p k) h := by
  let g := bit ∘ f
  have localDepth (e : ℕ) (he : e ∈ listOf (p k)) :
      ∃ h, (ratOfNat (nth e 1) : ℝ) < lower g (nth e 0) h ∧
        upper g (nth e 0) h < (ratOfNat (nth e 2) : ℝ) := by
    obtain ⟨hl, hu⟩ := hx e he
    obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one
      (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)) (by norm_num : (1 / 2 : ℝ) < 1)
    have h₁ := hh.trans_le (min_le_left _ _)
    have h₂ := hh.trans_le (min_le_right _ _)
    have hw := width g (nth e 0) h
    obtain ⟨hlo, hhi⟩ := point_bounds g (nth e 0) h
    change _ < point g _ at hl
    change point g _ < _ at hu
    change _ < point g _ - _ at h₁
    change _ < _ - point g _ at h₂
    exact ⟨h, by linarith, by linarith⟩
  classical
  let depths : ℕ → ℕ := fun e => if he : e ∈ listOf (p k) then (localDepth e he).choose else 0
  let entries := (listOf (p k)).toFinset
  let h := entries.sup depths
  let m := max (max k h) (entries.sup (fun e => Nat.pair (nth e 0) h)) + 1
  refine ⟨m, h, ?_, ?_, (kills_iff _ _ _).mpr ?_⟩
  · exact Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
  · exact Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
  · intro e he
    have hem : e ∈ entries := List.mem_toFinset.mpr he
    have hdh : depths e ≤ h := Finset.le_sup (f := depths) hem
    have hm : Nat.pair (nth e 0) h < m :=
      Nat.lt_succ_of_le ((Finset.le_sup (f := fun e => Nat.pair (nth e 0) h) hem).trans
        (le_max_right _ _))
    have hed := (localDepth e he).choose_spec
    simp only [depths, dite_eq_left he] at hdh
    have hn := path_num (f := f) hm
    refine ⟨by simpa only [pathPrefix, List.length_ofFn] using hm, ?_, ?_⟩
    · simpa only [lower, hn] using hed.1.trans_le (lower_mono g (nth e 0) hdh)
    · simpa only [upper, hn] using (upper_anti g (nth e 0) hdh).trans_lt hed.2

theorem path_point {p : ℕ → ℕ} {f : ℕ → Bool} (hf : ∀ m, pathPrefix f m ∈ tree p) :
    point (bit ∘ f) ∈ hcSet p := by
  refine ⟨fun i => ?_, fun k hx => ?_⟩
  · simpa only [lower_zero, upper_zero] using point_bounds (bit ∘ f) i 0
  · obtain ⟨m, h, hk, hh, hkill⟩ := eventually_kills hx
    exact hf m k (by simpa [pathPrefix] using hk) h (by simpa [pathPrefix] using hh) hkill

open P4.Representations.Proof (rat_even rat_odd_neg primLeft primRight)
open P4.OracleCodes (prefixOf)

theorem prim_bit : Primrec bit :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq (by intro b; cases b <;> rfl)

theorem prim_twoPow : Primrec (fun h : ℕ => (2 : ℕ)^h) := by
  apply (Primrec.nat_rec₁ 1
    ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂)).of_eq
  intro h
  induction h with
  | zero => rfl
  | succ h ih =>
      change 2 * Nat.rec 1 (fun _ z => 2 * z) h = 2^(h+1)
      rw [ih, pow_succ, Nat.mul_comm]

theorem prim_numerator {α : Type} [Primcodable α] {g : α → ℕ → ℕ}
    (hg : Primrec₂ g) : Primrec₂ (fun (v : α × ℕ) h => numerator (g v.1) v.2 h) := by
  let β := (α × ℕ) × (ℕ × ℕ)
  have read : Primrec (fun v : β => g v.1.1 (Nat.pair v.1.2 v.2.1)) :=
    hg.comp (Primrec.fst.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have step : Primrec (fun v : β => 2 * v.2.2 + (if g v.1.1 (Nat.pair v.1.2 v.2.1) = 1 then 1 else 0)) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
      (Primrec.ite (Primrec.eq.comp read (Primrec.const 1)) (Primrec.const 1) (Primrec.const 0))
  apply (Primrec.nat_rec (Primrec.const 0) step.to₂).of_eq
  intro v h
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (fun z => 2 * z + _) ih

theorem prim_nth {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) (j : ℕ) :
    Primrec (fun v => nth (f v) j) :=
  (Primrec.list_getD 0).comp ((Primrec.ofNat (List ℕ)).comp hf) (Primrec.const j)

def below (c a d : ℕ) : Prop :=
  c.unpair.1 % 2 ≠ 0 ∨ c.unpair.1 / 2 * d < a * (c.unpair.2 + 1)

def above (c a d : ℕ) : Prop :=
  c.unpair.1 % 2 = 0 ∧ a * (c.unpair.2 + 1) < c.unpair.1 / 2 * d

instance (c a d : ℕ) : Decidable (below c a d) := inferInstanceAs (Decidable (_ ∨ _))
instance (c a d : ℕ) : Decidable (above c a d) := inferInstanceAs (Decidable (_ ∧ _))

theorem below_iff (c a d : ℕ) (hd : 0 < d) :
    below c a d ↔ ratOfNat c < (a : ℚ) / d := by
  by_cases hc : c.unpair.1 % 2 = 0
  · rw [rat_even hc, div_lt_div_iff₀ (by positivity) (by exact_mod_cast hd)]
    simp only [below, hc, ne_eq, not_true, false_or]
    constructor <;> intro hh <;> exact_mod_cast hh
  · have hn := rat_odd_neg (v := c) (by omega)
    have hnonneg : 0 ≤ (a : ℚ) / d := div_nonneg (by positivity) (by positivity)
    exact iff_of_true (Or.inl hc) (hn.trans_le hnonneg)

theorem above_iff (c a d : ℕ) (hd : 0 < d) :
    above c a d ↔ (a : ℚ) / d < ratOfNat c := by
  by_cases hc : c.unpair.1 % 2 = 0
  · rw [rat_even hc, div_lt_div_iff₀ (by exact_mod_cast hd) (by positivity)]
    simp only [above, hc, true_and]
    constructor <;> intro hh <;> exact_mod_cast hh
  · have hn := rat_odd_neg (v := c) (by omega)
    have hnonneg : 0 ≤ (a : ℚ) / d := div_nonneg (by positivity) (by positivity)
    exact iff_of_false (fun hh => hc hh.1) (not_lt_of_ge (hn.le.trans hnonneg))

theorem prim_compare {α : Type} [Primcodable α] {c a d : α → ℕ}
    (hc : Primrec c) (ha : Primrec a) (hd : Primrec d) :
    PrimrecPred (fun v => below (c v) (a v) (d v)) ∧
    PrimrecPred (fun v => above (c v) (a v) (d v)) := by
  have pos := Primrec.eq.comp (Primrec.nat_mod.comp (primLeft.comp hc) (Primrec.const 2))
    (Primrec.const 0)
  have x := Primrec.nat_mul.comp (Primrec.nat_div.comp (primLeft.comp hc) (Primrec.const 2)) hd
  have y := Primrec.nat_mul.comp ha (Primrec.succ.comp (primRight.comp hc))
  exact ⟨pos.not.or (Primrec.nat_lt.comp x y), pos.and (Primrec.nat_lt.comp y x)⟩

def entryTest (v : List Bool × ℕ) (e : ℕ) : Bool :=
  let i := nth e 0
  let a := numerator (reads v.1) i v.2
  decide (Nat.pair i v.2 < v.1.length ∧ below (nth e 1) a (2^v.2) ∧
    above (nth e 2) (a + 1) (2^v.2))

theorem prim_entryTest : Primrec₂ entryTest := by
  apply Primrec₂.mk
  let α := (List Bool × ℕ) × ℕ
  have hσ : Primrec (fun v : α => v.1.1) := Primrec.fst.comp Primrec.fst
  have hh : Primrec (fun v : α => v.1.2) := Primrec.snd.comp Primrec.fst
  have hi := prim_nth (Primrec.snd : Primrec (fun v : α => v.2)) 0
  have hr : Primrec₂ reads := prim_bit.comp₂ (Primrec.list_getD false)
  have ha := (prim_numerator hr).comp (hσ.pair hi) hh
  have hd := prim_twoPow.comp hh
  have hlo := (prim_compare (prim_nth Primrec.snd 1) ha hd).1
  have hhi := (prim_compare (prim_nth Primrec.snd 2) (Primrec.succ.comp ha) hd).2
  exact ((Primrec.nat_lt.comp (Primrec₂.natPair.comp hi hh) (Primrec.list_length.comp hσ)).and
    (hlo.and hhi)).decide

def killTest (σ : List Bool) (c h : ℕ) : Bool :=
  (listOf c).all (entryTest (σ, h))

theorem killTest_iff (σ : List Bool) (c h : ℕ) : killTest σ c h = true ↔ kills σ c h := by
  simp only [killTest, List.all_eq_true, entryTest, decide_eq_true_eq, kills,
    below_iff _ _ _ (by positivity : 0 < (2 : ℕ)^h),
    above_iff _ _ _ (by positivity : 0 < (2 : ℕ)^h), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one]

theorem prim_killTest :
    Primrec (fun v : List Bool × ℕ × ℕ => killTest v.1 v.2.1 v.2.2) :=
  Primrec.list_all ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.snd))
    (prim_entryTest.comp₂ ((Primrec.fst.pair (Primrec.snd.comp Primrec.snd)).comp₂ Primrec₂.left)
      Primrec₂.right)

def depthTest (v : List Bool × ℕ) : Bool :=
  (List.range v.1.length).all (fun h => !(killTest v.1 v.2 h))

theorem prim_depthTest : Primrec depthTest :=
  Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.not.comp₂ (prim_killTest.comp₂
      (Primrec₂.pair.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
        (Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right))))

def passes (s : List ℕ) (σ : List Bool) : Bool :=
  (List.range σ.length).all (fun k => depthTest (σ, s.getD k 0))

theorem prim_passes : Primrec₂ passes := by
  apply Primrec₂.mk
  exact Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
    (prim_depthTest.comp₂ (Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.left)
      ((Primrec.list_getD 0).comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)))

theorem prefix_getD (p : ℕ → ℕ) {m k : ℕ} (hk : k < m) :
    (prefixOf p m).getD k 0 = p k := by
  have hk' : k < (prefixOf p m).length := by simpa [prefixOf]
  rw [List.getD_eq_getElem _ _ hk']
  simp [prefixOf]

theorem passes_iff (p : ℕ → ℕ) (σ : List Bool) {m : ℕ} (hm : σ.length ≤ m) :
    passes (prefixOf p m) σ = true ↔ σ ∈ tree p := by
  simp only [passes, depthTest, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.eq_false_iff, tree, Set.mem_ofPred_eq]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [prefix_getD p (hk.trans_le hm)]
  simp only [ne_eq, killTest_iff]

def prep (s : List ℕ) (n : ℕ) : Option ℕ :=
  match Encodable.decode (α := List Bool) n with
  | none => some 0
  | some σ => if σ.length ≤ s.length then some (bit (passes s σ)) else none

theorem prim_prep : Primrec₂ prep := by
  apply Primrec₂.mk
  let α := List ℕ × ℕ
  have hd : Primrec (fun v : α => Encodable.decode (α := List Bool) v.2) :=
    Primrec.decode.comp Primrec.snd
  have hσ : Primrec (fun v : α × List Bool => v.2) := Primrec.snd
  have hs : Primrec (fun v : α × List Bool => v.1.1) := Primrec.fst.comp Primrec.fst
  apply (Primrec.option_casesOn hd (Primrec.const (some 0)) (Primrec.to₂ <|
    Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp hσ) (Primrec.list_length.comp hs))
      (Primrec.option_some.comp (prim_bit.comp (prim_passes.comp hs hσ))) (Primrec.const none))).of_eq
  intro v
  cases he : Encodable.decode (α := List Bool) v.2 <;> simp [prep, he]

noncomputable def treeName (p : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact match Encodable.decode (α := List Bool) n with
    | none => 0
    | some σ => if σ ∈ tree p then 1 else 0

theorem prep_spec (p : ℕ → ℕ) (n m v : ℕ) (hv : prep (prefixOf p m) n = some v) :
    v = treeName p n := by
  classical
  cases hd : Encodable.decode (α := List Bool) n with
  | none => simpa [prep, treeName, hd] using hv.symm
  | some σ =>
      by_cases hm : σ.length ≤ m
      · have hb := passes_iff p σ hm
        have hval : bit (passes (prefixOf p m) σ) = treeName p n := by
          by_cases ht : σ ∈ tree p
          · simp [bit, treeName, hd, ht, hb.mpr ht]
          · have hf : passes (prefixOf p m) σ = false :=
              Bool.eq_false_iff.mpr (fun hh => ht (hb.mp hh))
            simp [bit, treeName, hd, ht, hf]
        have hl : (prefixOf p m).length = m := by simp [prefixOf]
        simpa only [prep, hd, hl, hm, ite_true, hval, Option.some.injEq] using hv.symm
      · simp [prep, hd, prefixOf, hm] at hv

theorem prep_defined (p : ℕ → ℕ) (n : ℕ) :
    ∃ m, prep (prefixOf p m) n = some (treeName p n) := by
  have hex : ∃ m v, prep (prefixOf p m) n = some v := by
    cases hd : Encodable.decode (α := List Bool) n with
    | none => exact ⟨0, 0, by simp [prep, hd]⟩
    | some σ => exact ⟨σ.length, bit (passes (prefixOf p σ.length) σ), by simp [prep, hd, prefixOf]⟩
  obtain ⟨m, v, hv⟩ := hex
  exact ⟨m, prep_spec p n m v hv ▸ hv⟩

theorem name_tree (p : ℕ → ℕ) : binTreeRep.names (treeName p) (tree p) := by
  classical
  change tree p = {σ | treeName p (Encodable.encode σ) = 1}
  ext σ
  by_cases h : σ ∈ tree p <;> simp [treeName, Encodable.encodek, h]

def output (q : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.pair (2 * numerator q n.unpair.1 (n.unpair.2 + 1)) (2^(n.unpair.2 + 1) - 1)

def oddIndex (j : ℕ) : ℕ := 2 * j + 1

def readOdd (s : List ℕ) (j : ℕ) : ℕ := s.getD (oddIndex j) 0

def post (s : List ℕ) (n : ℕ) : Option ℕ :=
  if oddIndex n < s.length then some (output (readOdd s) n)
  else none

theorem prim_oddIndex : Primrec oddIndex :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

theorem prim_post : Primrec₂ post := by
  apply Primrec₂.mk
  have hs : Primrec (fun v : List ℕ × ℕ => v.1) := Primrec.fst
  have hi := primLeft.comp (Primrec.snd : Primrec (fun v : List ℕ × ℕ => v.2))
  have hm := primRight.comp (Primrec.snd : Primrec (fun v : List ℕ × ℕ => v.2))
  have hr : Primrec₂ readOdd :=
    (Primrec.list_getD 0).comp₂ Primrec₂.left (prim_oddIndex.comp₂ Primrec₂.right)
  have hd := Primrec.succ.comp hm
  have ha := (prim_numerator hr).comp (hs.pair hi) hd
  exact Primrec.ite
    (Primrec.nat_lt.comp (prim_oddIndex.comp Primrec.snd) (Primrec.list_length.comp hs))
    (Primrec.option_some.comp (Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) ha)
      (Primrec.pred.comp (prim_twoPow.comp hd)))) (Primrec.const none)

def postOut (g : ℕ → ℕ) := output (fun j => g (oddIndex j))

theorem post_agrees (g : ℕ → ℕ) (n m : ℕ)
    (hm : oddIndex n < m) :
    output (readOdd (prefixOf g m)) n = postOut g n := by
  unfold output postOut
  congr 2
  apply numerator_agrees
  intro t ht
  have hj : Nat.pair n.unpair.1 t ≤ Nat.pair n.unpair.1 n.unpair.2 := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hl | he
    · exact (Nat.pair_lt_pair_right _ hl).le
    · rw [he]
  have ht' : oddIndex (Nat.pair n.unpair.1 t) < m := by
    rw [← Nat.pair_unpair n] at hm
    unfold oddIndex at *
    omega
  exact prefix_getD g ht'

theorem post_spec (g : ℕ → ℕ) (n m v : ℕ)
    (hv : post (prefixOf g m) n = some v) : v = postOut g n := by
  have hl : (prefixOf g m).length = m := by simp [prefixOf]
  by_cases hm : oddIndex n < m
  · simpa [post, hl, hm, post_agrees g n m hm] using hv.symm
  · simp [post, hl, hm] at hv

theorem post_defined (g : ℕ → ℕ) (n : ℕ) :
    ∃ m, post (prefixOf g m) n = some (postOut g n) := by
  let m := oddIndex n + 1
  have hm : oddIndex n < m := Nat.lt_succ_self _
  have hl : (prefixOf g m).length = m := by simp [prefixOf]
  exact ⟨m, by simp only [post, hl, hm, ite_true, post_agrees g n m hm]⟩

theorem output_names {q : ℕ → ℕ} {f : ℕ → Bool} (hq : cantorRep.names q f) :
    NamesTable (output q) (point (bit ∘ f)) := by
  have hq' : q = bit ∘ f := funext hq
  subst q
  intro i m
  let a := numerator (bit ∘ f) i (m + 1)
  have hd : 0 < (2 : ℕ) ^ (m + 1) := by positivity
  have he : ratOfNat (Nat.pair (2 * a) (2^(m+1) - 1)) = (a : ℚ) / 2^(m+1) := by
    have hden : 2^(m+1) - 1 + 1 = (2 : ℕ)^(m+1) := by omega
    rw [rat_even (by simp [Nat.unpair_pair])]
    simp only [Nat.unpair_pair]
    have hnum : 2 * a / 2 = a := by omega
    have hdenQ : (((2^(m+1) - 1 : ℕ) : ℚ) + 1) = 2^(m+1) := by exact_mod_cast hden
    rw [hnum, hdenQ]
  have hrat : (ratOfNat (output (bit ∘ f) (Nat.pair i m)) : ℝ) = lower (bit ∘ f) i (m + 1) := by
    unfold output
    rw [Nat.unpair_pair]
    change (ratOfNat (Nat.pair (2 * a) (2^(m+1) - 1)) : ℝ) = (a : ℝ) / 2^(m+1)
    rw [he]
    push_cast
    rfl
  rw [hrat]
  have hb := point_bounds (bit ∘ f) i (m + 1)
  rw [abs_of_nonpos (sub_nonpos.mpr hb.1), neg_sub]
  have hw := width (bit ∘ f) i (m + 1)
  calc
    _ ≤ upper (bit ∘ f) i (m + 1) - lower (bit ∘ f) i (m + 1) :=
      sub_le_sub_right hb.2 _
    _ = (1 / 2 : ℝ)^(m+1) := hw
    _ ≤ (1 / 2 : ℝ)^m := by
      rw [pow_succ]
      nlinarith [show 0 ≤ (1 / 2 : ℝ)^m by positivity]

theorem code_for {φ : List ℕ → ℕ → Option ℕ} (hφ : Primrec₂ φ)
    (out : (ℕ → ℕ) → ℕ → ℕ)
    (spec : ∀ g n m v, φ (prefixOf g m) n = some v → v = out g n)
    (defined : ∀ g n, ∃ m, φ (prefixOf g m) n = some (out g n)) :
    ∃ c : OCode, ∀ g, Realizes c g (out g) := by
  obtain ⟨c, hc⟩ := P4.OracleCodes.main_result.2.2 φ hφ.to_comp
  refine ⟨c, fun g n => ?_⟩
  apply (hc g n (fun m m' v v' hv hv' =>
    (spec g n m v hv).trans (spec g n m' v' hv').symm) (out g n)).mpr
  exact defined g n

end Hilbert

open P4.Existence.Proof (optimal optimal_attained vn_le_optimal optimal_bounds vstar_coe)

/-- The pure continuation can be chosen before quantifying over its competitors. -/
theorem pure_attains {I : Instance} (hv : I.Valid) (x : Profile I.G)
    (i : I.G.Player) (h : I.G.History) (N : ℕ) :
    ∃ π : Strategy I.G i, π.IsPure ∧ I.VN x i π N h = optimal x i N h ∧
      ∀ ρ : Strategy I.G i, I.VN x i ρ N h ≤ I.VN x i π N h := by
  obtain ⟨ρ, hρ⟩ := optimal_attained x i N h
  obtain ⟨π, hπ, hle⟩ := P4.Value.main_result.2.2 I hv x i h N ρ
  have heq : I.VN x i π N h = optimal x i N h :=
    le_antisymm (vn_le_optimal hv x i π N h) (hρ ▸ hle)
  exact ⟨π, hπ, heq, fun η => heq ▸ vn_le_optimal hv x i η N h⟩

theorem finite_gap_bounds {I : Instance} (hv : I.Valid) (x : Profile I.G)
    (i : I.G.Player) (h : I.G.History) (N : ℕ) :
    (((optimal x i N h - I.VN x i (x i) N h - (I.G.δ : ℝ)^N : ℝ)) : EReal) ≤ I.d x i h ∧
    I.d x i h ≤ (((optimal x i N h - I.VN x i (x i) N h + (I.G.δ : ℝ)^N : ℝ)) : EReal) := by
  obtain ⟨v, hvEq, _, _, htail⟩ := P4.Value.main_result.1 I hv x i (x i) h
  obtain ⟨hlo, hhi⟩ := optimal_bounds hv x i N h
  have hownLo := (htail N).2.1
  have hownHi := (htail N).2.2
  rw [Instance.d, ← vstar_coe hv, hvEq, ← EReal.coe_sub]
  rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact ⟨by linarith, by linarith⟩

def canonIdx {G : Game} (i : G.Player) (h : G.History) (a : G.Act i) :=
  Nat.pair i (Nat.pair (codeHist h) a)

@[simp] theorem decode_player_val (G : Game) (i : G.Player) : G.decodePlayer i = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

@[simp] theorem decode_act_val (G : Game) (i : G.Player) (a : G.Act i) :
    G.decodeAct i a = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

@[simp] theorem table_canon {G : Game} (x : Profile G)
    (i : G.Player) (h : G.History) (a : G.Act i) :
    profTable G x (canonIdx i h a) = (x i).prob h a := by
  unfold profTable canonIdx
  generalize he : (Nat.pair (i : ℕ) (Nat.pair (codeHist h) (a : ℕ))).unpair = w
  rw [Nat.unpair_pair] at he
  subst w
  simp only [Nat.unpair_pair, Game.decodeHist_codeHist]
  rw [decode_player_val G i, decode_act_val G i a]

theorem table_cube {G : Game} (x : Profile G) (j : ℕ) :
    0 ≤ profTable G x j ∧ profTable G x j ≤ 1 := by
  let i := G.decodePlayer j.unpair.1
  let h := G.decodeHist j.unpair.2.unpair.1
  let a := G.decodeAct i j.unpair.2.unpair.2
  change 0 ≤ (x i).prob h a ∧ (x i).prob h a ≤ 1
  refine ⟨(x i).nonneg h a, ?_⟩
  rw [← (x i).sum_one h]
  exact Finset.single_le_sum (fun b _ => (x i).nonneg h b) (Finset.mem_univ a)

theorem Hilbert.complete {p x} (hx : x ∈ Hilbert.hcSet p) :
    ∃ q ∈ WKL.sol (Hilbert.treeName p), NamesTable (Hilbert.output q) x := by
  let f := Hilbert.digit x
  let q := Hilbert.bit ∘ f
  have hq : cantorRep.names q f := fun _ => rfl
  have hpoint : Hilbert.point q = x := by
    funext i
    apply P4.Representations.Proof.approxUnique
      (a := fun n => (ratOfNat (Hilbert.output q (Nat.pair i n)) : ℝ))
    · exact Hilbert.output_names hq i
    · intro n
      have h := Hilbert.digit_bounds hx.1 i (n + 1)
      have hw := Hilbert.width q i (n + 1)
      have he :
          (ratOfNat (Hilbert.output q (Nat.pair i n)) : ℝ) = Hilbert.lower q i (n + 1) := by
        simp [Hilbert.output, Hilbert.lower, ratOfNat, Nat.unpair_pair, Nat.mul_mod_right]
      rw [he, abs_of_nonpos (sub_nonpos.mpr h.1)]
      have hp : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        nlinarith [show 0 ≤ (1 / 2 : ℝ)^n by positivity]
      linarith [h.2]
  refine ⟨q, ⟨Hilbert.tree p, f, Hilbert.name_tree p, ?_, hq, Hilbert.witness_path hx⟩, ?_⟩
  · refine ⟨Hilbert.tree_prefix p, ?_⟩
    apply Set.infinite_of_injective_forall_mem (f := Hilbert.pathPrefix f)
    · intro a b hab
      simpa [Hilbert.pathPrefix] using congrArg List.length hab
    · exact Hilbert.witness_path hx
  · rw [← hpoint]
    exact Hilbert.output_names hq

theorem Hilbert.sound {p q} (hq : q ∈ WKL.sol (Hilbert.treeName p)) :
    ∃ x ∈ Hilbert.hcSet p, NamesTable (Hilbert.output q) x := by
  obtain ⟨T, f, hT, _, hn, hf⟩ := hq
  have hEq : T = Hilbert.tree p := hT.trans (Hilbert.name_tree p).symm
  rw [hEq] at hf
  exact ⟨_, Hilbert.path_point hf, Hilbert.output_names hn⟩

open P4.WeihrauchPreorder.Proof (primitiveCode substitute realizes_substitute preorder)
open P4.OracleCodes.Proof (eval_comp eval_pair eval_oracle eval_zero)

theorem fixed_tolerance (hu : UReductionStatement) : USubdomainUpperStatement := by
  intro domain hD ε hε he
  obtain ⟨c, hc⟩ := P4.Representations.Proof.ratSurj ε
  have hred : SolProblem domain ε ≤W SolProblemU MAIN := by
    obtain ⟨index, hindex⟩ := primitiveCode (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
    obtain ⟨even, odd, _, _, hodd, _⟩ := P4.WeihrauchPreorder.Proof.streamCodes
    obtain ⟨assemble, hassemble⟩ := primitiveCode
      (f := fun w => if w.unpair.1 = 0 then c else w.unpair.2)
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
        (Primrec.const c) (Primrec.snd.comp Primrec.unpair))
    refine ⟨.comp assemble (.pair P4.OracleCodes.Proof.identity (.comp .oracle index)),
      odd, fun p hp => ?_⟩
    have htail : tailStream (consStream c p) = p := rfl
    have htolerance : epsOf (consStream c p) = ε := hc
    have hd : consStream c p ∈ (SolProblemU MAIN).dom := by
      change 0 ≤ epsOf _ ∧ epsOf _ ≤ eTol ∧ tailStream _ ∈ MAIN
      rw [htolerance, htail]
      exact ⟨hε, he, hD hp⟩
    have hsol : (SolProblemU MAIN).sol (consStream c p) = (SolProblem domain ε).sol p := by
      change (SolProblem MAIN (epsOf (consStream c p))).sol (tailStream (consStream c p)) = _
      rw [htolerance, htail]
      rfl
    refine ⟨consStream c p, ?_, hd, ?_, fun q hq => ⟨q, hodd p q, hsol ▸ hq⟩⟩
    · intro n
      rw [eval_comp, eval_pair, P4.OracleCodes.Proof.eval_identity, Part.bind_some,
        eval_comp, hindex, Part.bind_some, eval_oracle, Part.map_some, Part.bind_some,
        hassemble, Nat.unpair_pair]
      cases n <;> simp [consStream]
    · rw [hsol]
      exact P4.Existence.main_result.2.2.1 domain hD ε hε p hp
  exact preorder.2 _ _ _ hred hu

def tableQuery (n : ℕ) : ℕ :=
  Nat.pair (Nat.pair n.unpair.1 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2.unpair.1))
    n.unpair.2.unpair.2.unpair.2

theorem prim_tableQuery : Primrec tableQuery := by
  let l := P4.Representations.Proof.primLeft
  let r := P4.Representations.Proof.primRight
  have rr := r.comp r
  exact Primrec₂.natPair.comp (Primrec₂.natPair.comp l
    (Primrec₂.natPair.comp (l.comp r) (l.comp rr))) (r.comp rr)

theorem tableQuery_canon {G : Game} (i : G.Player) (h : G.History) (a : G.Act i) (n : ℕ) :
    tableQuery (queryCode i h a n) = Nat.pair (canonIdx i h a) n := by
  simp [tableQuery, queryCode, canonIdx, Nat.unpair_pair]

/-- Restrict a cube table to the canonical coordinates of a profile. -/
def RepresentsProfile {G : Game} (x : ℕ → ℝ) (y : Profile G) : Prop :=
  ∀ (i : G.Player) (h : G.History) (a : G.Act i), x (canonIdx i h a) = (y i).prob h a

theorem names_from_table {G : Game} {x : ℕ → ℝ} {y : Profile G} {q : ℕ → ℕ}
    (hy : RepresentsProfile x y) (hq : NamesTable q x) :
    NamesProfile G (q ∘ tableQuery) y := by
  intro i h a n
  simpa only [Function.comp_apply, tableQuery_canon, hy i h a] using hq (canonIdx i h a) n

theorem tree_from_boxes
    (E : OCode)
    (hE : ∀ r ∈ (SolProblemU MAIN).dom, ∃ b, Realizes E r b ∧
      (∀ x ∈ (decodeInstance (tailStream r)).Sol (epsOf r),
        profTable (decodeInstance (tailStream r)).G x ∈ Hilbert.hcSet b) ∧
      (∀ z ∈ Hilbert.hcSet b, ∃ x ∈ (decodeInstance (tailStream r)).Sol (epsOf r),
        RepresentsProfile z x)) :
    UTreeConstructionStatement := by
  obtain ⟨H, hH⟩ := Hilbert.code_for Hilbert.prim_prep Hilbert.treeName
    Hilbert.prep_spec Hilbert.prep_defined
  obtain ⟨K, hK⟩ := Hilbert.code_for Hilbert.prim_post Hilbert.postOut
    Hilbert.post_spec Hilbert.post_defined
  obtain ⟨J, hJ⟩ := primitiveCode prim_tableQuery
  have post (r q : ℕ → ℕ) : Realizes (.comp K J) (pairStream r q) (Hilbert.output q ∘ tableQuery) := by
    have hodd : (fun j => pairStream r q (Hilbert.oddIndex j)) = q := by
      funext j
      have hj : (2 * j + 1) / 2 = j := by omega
      simp [pairStream, Hilbert.oddIndex, hj]
    have heq : Hilbert.postOut (pairStream r q) = Hilbert.output q := congrArg Hilbert.output hodd
    intro n
    rw [eval_comp, hJ, Part.bind_some]
    simpa only [Function.comp_apply, ← heq] using hK (pairStream r q) (tableQuery n)
  refine ⟨substitute E H, .comp K J, ?_, ?_⟩
  · intro r hr
    obtain ⟨b, hb, hinto, hout⟩ := hE r hr
    obtain ⟨x, hx⟩ := P4.Existence.main_result.2.1 (tailStream r) hr.2.2
      (epsOf r) hr.1 hr.2.1
    let f := Hilbert.digit (profTable (decodeInstance (tailStream r)).G x)
    have hpaths := Hilbert.witness_path (hinto x hx)
    have hd : Hilbert.treeName b ∈ WKL.dom := by
      refine ⟨Hilbert.tree b, Hilbert.name_tree b, Hilbert.tree_prefix b, ?_⟩
      apply Set.infinite_of_injective_forall_mem (f := Hilbert.pathPrefix f)
      · intro a b hab
        simpa [Hilbert.pathPrefix] using congrArg List.length hab
      · exact hpaths
    refine ⟨Hilbert.treeName b, realizes_substitute hb (hH b), hd,
      P4.WeihrauchPreorder.Proof.wklTotal _ hd, fun q hq => ?_⟩
    obtain ⟨z, hz, hn⟩ := Hilbert.sound hq
    obtain ⟨y, hy, hrep⟩ := hout z hz
    exact ⟨_, post r q, y, hy, names_from_table hrep hn⟩
  · intro r hr t ht x hx
    obtain ⟨b, hb, hinto, _⟩ := hE r hr
    have he : t = Hilbert.treeName b := ht.unique (realizes_substitute hb (hH b))
    subst t
    obtain ⟨q, hq, hn⟩ := Hilbert.complete (hinto x hx)
    exact ⟨q, hq, _, post r q, names_from_table (table_canon x) hn⟩

theorem subdomain_consequences (h : UTreeConstructionStatement) :
    UReductionStatement ∧ MainLeCalibrationStatement ∧ USubdomainUpperStatement ∧
    BD0ZeroUpperStatement ∧ BD1ZeroUpperStatement := by
  have hu : UReductionStatement := by
    obtain ⟨H, K, hred, _⟩ := h
    exact ⟨H, K, hred⟩
  have hs := fixed_tolerance hu
  have he : 0 ≤ eTol := by norm_num [eTol]
  refine ⟨hu, hs MAIN (fun _ hx => hx), hs, ?_, ?_⟩
  · exact hs (D 0) (Dδ_subset_MAIN 0 _) 0 le_rfl he
  · exact hs (D 1) (Dδ_subset_MAIN 1 _) 0 le_rfl he

namespace Fraction

/-- An unreduced fraction with numerator stored as the difference of two natural numbers. -/
abbrev Q := ℕ × ℕ × ℕ

def den (a : Q) : ℕ := a.2.2 + 1
noncomputable def value (a : Q) : ℝ := ((a.1 : ℝ) - a.2.1) / den a
def zero : Q := (0, 0, 0)
def one : Q := (1, 0, 0)
def nat (n : ℕ) : Q := (n, 0, 0)
def neg (a : Q) : Q := (a.2.1, a.1, a.2.2)
def add (a b : Q) : Q :=
  (a.1 * den b + b.1 * den a, a.2.1 * den b + b.2.1 * den a, den a * den b - 1)
def mul (a b : Q) : Q :=
  (a.1 * b.1 + a.2.1 * b.2.1, a.1 * b.2.1 + a.2.1 * b.1, den a * den b - 1)
def inv (a : Q) : Q :=
  if a.2.1 < a.1 then (den a, 0, a.1 - a.2.1 - 1)
  else if a.1 < a.2.1 then (0, den a, a.2.1 - a.1 - 1)
  else zero
def less (a b : Q) : Prop :=
  a.1 * den b + b.2.1 * den a < b.1 * den a + a.2.1 * den b
instance (a b : Q) : Decidable (less a b) := inferInstanceAs (Decidable (_ < _))
def sub (a b : Q) : Q := add a (neg b)
def maxQ (a b : Q) : Q := if less a b then b else a
def minQ (a b : Q) : Q := if less a b then a else b

def unpack (n : ℕ) : Q :=
  if n.unpair.1 % 2 = 0 then (n.unpair.1 / 2, 0, n.unpair.2)
  else (0, (n.unpair.1 + 1) / 2, n.unpair.2)

def pack (a : Q) : ℕ :=
  Nat.pair (if a.1 < a.2.1 then 2 * (a.2.1 - a.1) - 1 else 2 * (a.1 - a.2.1)) a.2.2

@[simp] theorem value_zero : value zero = 0 := by norm_num [zero, value, den]
@[simp] theorem value_one : value one = 1 := by norm_num [one, value, den]
@[simp] theorem value_nat (n : ℕ) : value (nat n) = n := by simp [nat, value, den]
@[simp] theorem value_neg (a : Q) : value (neg a) = -value a := by
  simp only [neg, value, den, ← neg_div]
  congr 1
  ring

theorem den_pos (a : Q) : 0 < den a := Nat.succ_pos _
theorem den_add (a b : Q) : den (add a b) = den a * den b := by
  have hp := Nat.mul_pos (den_pos a) (den_pos b)
  simp only [den, add] at *
  omega
theorem den_mul (a b : Q) : den (mul a b) = den a * den b := den_add a b

@[simp] theorem value_add (a b : Q) : value (add a b) = value a + value b := by
  unfold value
  rw [den_add]
  simp only [add, Nat.cast_add, Nat.cast_mul]
  have ha : (den a : ℝ) ≠ 0 := by exact_mod_cast (den_pos a).ne'
  have hb : (den b : ℝ) ≠ 0 := by exact_mod_cast (den_pos b).ne'
  field_simp
  ring

@[simp] theorem value_mul (a b : Q) : value (mul a b) = value a * value b := by
  unfold value
  rw [den_mul, Nat.cast_mul, div_mul_div_comm]
  simp only [mul, Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

@[simp] theorem value_inv (a : Q) : value (inv a) = (value a)⁻¹ := by
  by_cases hp : a.2.1 < a.1
  · have hs : a.1 - a.2.1 - 1 + 1 = a.1 - a.2.1 := by omega
    simp [inv, hp, value, den, hs, Nat.cast_sub hp.le]
  · by_cases hn : a.1 < a.2.1
    · have hs : a.2.1 - a.1 - 1 + 1 = a.2.1 - a.1 := by omega
      simp only [inv, hp, hn, ite_false, ite_true, value, den, hs, Nat.cast_sub hn.le,
        Nat.cast_zero, zero_sub, inv_div, neg_div]
      rw [← div_neg]
      ring_nf
    · have he : a.1 = a.2.1 := by omega
      simp [inv, value, den, zero, he]

@[simp] theorem value_sub (a b : Q) : value (sub a b) = value a - value b := by
  simp [sub, sub_eq_add_neg]

theorem less_iff (a b : Q) : less a b ↔ value a < value b := by
  have ha : 0 < (den a : ℝ) := by exact_mod_cast den_pos a
  have hb : 0 < (den b : ℝ) := by exact_mod_cast den_pos b
  rw [value, value, div_lt_div_iff₀ ha hb]
  unfold less
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro hh <;> linarith

@[simp] theorem value_max (a b : Q) : value (maxQ a b) = max (value a) (value b) := by
  by_cases h : less a b
  · rw [maxQ, ite_eq_left h, max_eq_right ((less_iff _ _).mp h).le]
  · rw [maxQ, ite_eq_right h, max_eq_left (not_lt.mp (h ∘ (less_iff _ _).mpr))]

@[simp] theorem value_min (a b : Q) : value (minQ a b) = min (value a) (value b) := by
  by_cases h : less a b
  · rw [minQ, ite_eq_left h, min_eq_left ((less_iff _ _).mp h).le]
  · rw [minQ, ite_eq_right h, min_eq_right (not_lt.mp (h ∘ (less_iff _ _).mpr))]

@[simp] theorem value_unpack (n : ℕ) : value (unpack n) = (ratOfNat n : ℝ) := by
  by_cases h : n.unpair.1 % 2 = 0 <;> simp [unpack, ratOfNat, h, value, den]

@[simp] theorem value_pack (a : Q) : (ratOfNat (pack a) : ℝ) = value a := by
  rw [← value_unpack]
  unfold pack
  by_cases h : a.1 < a.2.1
  · rw [ite_eq_left h, unpack, Nat.unpair_pair]
    have hm : (2 * (a.2.1 - a.1) - 1) % 2 ≠ 0 := by omega
    have hu : (2 * (a.2.1 - a.1) - 1 + 1) / 2 = a.2.1 - a.1 := by omega
    rw [ite_eq_right hm, hu]
    simp [value, den, Nat.cast_sub h.le]
  · rw [ite_eq_right h, unpack, Nat.unpair_pair]
    have hm : 2 * (a.1 - a.2.1) % 2 = 0 := by omega
    have hu : 2 * (a.1 - a.2.1) / 2 = a.1 - a.2.1 := by omega
    rw [ite_eq_left hm, hu]
    simp [value, den, Nat.cast_sub (not_lt.mp h)]

theorem prim_den : Primrec den := Primrec.succ.comp (Primrec.snd.comp Primrec.snd)

theorem prim_neg : Primrec neg :=
  (Primrec.fst.comp Primrec.snd).pair (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))

theorem prim_nat : Primrec nat := Primrec.id.pair (Primrec.const (0, 0))

theorem prim_add : Primrec₂ add := by
  have d₁ : Primrec (fun v : Q × Q => den v.1) := prim_den.comp (Primrec.fst (β := Q))
  have d₂ : Primrec (fun v : Q × Q => den v.2) := prim_den.comp (Primrec.snd (α := Q))
  have p₁ : Primrec (fun v : Q × Q => v.1.1) := Primrec.fst.comp (Primrec.fst (β := Q))
  have p₂ : Primrec (fun v : Q × Q => v.2.1) := Primrec.fst.comp (Primrec.snd (α := Q))
  have n₁ : Primrec (fun v : Q × Q => v.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst (β := Q)))
  have n₂ : Primrec (fun v : Q × Q => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := Q)))
  exact Primrec₂.mk ((Primrec.nat_add.comp (Primrec.nat_mul.comp p₁ d₂)
    (Primrec.nat_mul.comp p₂ d₁)).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp n₁ d₂) (Primrec.nat_mul.comp n₂ d₁)).pair
    (Primrec.pred.comp (Primrec.nat_mul.comp d₁ d₂))))

theorem prim_mul : Primrec₂ mul := by
  have d₁ : Primrec (fun v : Q × Q => den v.1) := prim_den.comp (Primrec.fst (β := Q))
  have d₂ : Primrec (fun v : Q × Q => den v.2) := prim_den.comp (Primrec.snd (α := Q))
  have p₁ : Primrec (fun v : Q × Q => v.1.1) := Primrec.fst.comp (Primrec.fst (β := Q))
  have p₂ : Primrec (fun v : Q × Q => v.2.1) := Primrec.fst.comp (Primrec.snd (α := Q))
  have n₁ : Primrec (fun v : Q × Q => v.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst (β := Q)))
  have n₂ : Primrec (fun v : Q × Q => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := Q)))
  exact Primrec₂.mk ((Primrec.nat_add.comp (Primrec.nat_mul.comp p₁ p₂)
    (Primrec.nat_mul.comp n₁ n₂)).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp p₁ n₂) (Primrec.nat_mul.comp n₁ p₂)).pair
    (Primrec.pred.comp (Primrec.nat_mul.comp d₁ d₂))))

theorem prim_inv : Primrec inv := by
  have p : Primrec (fun a : Q => a.1) := Primrec.fst
  have n : Primrec (fun a : Q => a.2.1) := Primrec.fst.comp Primrec.snd
  have hp : Primrec (fun a : Q => a.1 - a.2.1 - 1) :=
    Primrec.nat_sub.comp (Primrec.nat_sub.comp p n) (Primrec.const 1)
  have hn : Primrec (fun a : Q => a.2.1 - a.1 - 1) :=
    Primrec.nat_sub.comp (Primrec.nat_sub.comp n p) (Primrec.const 1)
  exact Primrec.ite (Primrec.nat_lt.comp n p)
    (prim_den.pair ((Primrec.const 0).pair hp))
    (Primrec.ite (Primrec.nat_lt.comp p n)
      ((Primrec.const 0).pair (prim_den.pair hn)) (Primrec.const zero))

theorem prim_less : PrimrecRel less := by
  have d₁ : Primrec (fun v : Q × Q => den v.1) := prim_den.comp (Primrec.fst (β := Q))
  have d₂ : Primrec (fun v : Q × Q => den v.2) := prim_den.comp (Primrec.snd (α := Q))
  have p₁ : Primrec (fun v : Q × Q => v.1.1) := Primrec.fst.comp (Primrec.fst (β := Q))
  have p₂ : Primrec (fun v : Q × Q => v.2.1) := Primrec.fst.comp (Primrec.snd (α := Q))
  have n₁ : Primrec (fun v : Q × Q => v.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst (β := Q)))
  have n₂ : Primrec (fun v : Q × Q => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := Q)))
  exact Primrec.nat_lt.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p₁ d₂) (Primrec.nat_mul.comp n₂ d₁))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p₂ d₁) (Primrec.nat_mul.comp n₁ d₂))

theorem prim_sub : Primrec₂ sub := prim_add.comp Primrec.fst (prim_neg.comp Primrec.snd)

theorem prim_max : Primrec₂ maxQ := Primrec₂.mk (Primrec.ite prim_less Primrec.snd Primrec.fst)
theorem prim_min : Primrec₂ minQ := Primrec₂.mk (Primrec.ite prim_less Primrec.fst Primrec.snd)

theorem prim_unpack : Primrec unpack := by
  let p := P4.Representations.Proof.primLeft
  let q := P4.Representations.Proof.primRight
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp p (Primrec.const 2)) (Primrec.const 0))
    ((Primrec.nat_div.comp p (Primrec.const 2)).pair ((Primrec.const 0).pair q))
    ((Primrec.const 0).pair
      ((Primrec.nat_div.comp (Primrec.succ.comp p) (Primrec.const 2)).pair q))

theorem prim_pack : Primrec pack := by
  have p : Primrec (fun a : Q => a.1) := Primrec.fst
  have n : Primrec (fun a : Q => a.2.1) := Primrec.fst.comp Primrec.snd
  have d : Primrec (fun a : Q => a.2.2) := Primrec.snd.comp Primrec.snd
  let twice := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  exact Primrec₂.natPair.comp (Primrec.ite (Primrec.nat_lt.comp p n)
    (Primrec.pred.comp (twice.comp (Primrec.nat_sub.comp n p)))
    (twice.comp (Primrec.nat_sub.comp p n))) d

def err (n : ℕ) : Q := (1, 0, 2^n - 1)

@[simp] theorem value_err (n : ℕ) : value (err n) = (1 / 2 : ℝ)^n := by
  have h : 2^n - 1 + 1 = (2 : ℕ)^n := by
    have : 0 < (2 : ℕ)^n := by positivity
    omega
  simp [err, value, den, h]

theorem prim_err : Primrec err :=
  (Primrec.const 1).pair ((Primrec.const 0).pair (Primrec.pred.comp Hilbert.prim_twoPow))

end Fraction

namespace Program

open Encodable (encode decode)

def Runs {α β : Type} [Primcodable α] [Primcodable β] (f : (ℕ → ℕ) → α → β) : Prop :=
  ∃ c : OCode, ∀ g a, c.eval g (encode a) = Part.some (encode (f g a))

theorem pure {α β : Type} [Primcodable α] [Primcodable β] {f : α → β} (h : Primrec f) :
    Runs (fun _ => f) := by
  obtain ⟨c, hc⟩ := primitiveCode
    ((Primrec.option_getD.comp (Primrec.option_map₁ (Primrec.encode.comp h) |>.comp Primrec.decode)
      (Primrec.const 0)) : Primrec (fun n => ((decode (α := α) n).map (encode ∘ f)).getD 0))
  exact ⟨c, fun g a => by rw [hc]; simp⟩

theorem read : Runs (fun g (n : ℕ) => g n) := ⟨.oracle, fun _ _ => rfl⟩

theorem comp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : (ℕ → ℕ) → β → γ} {h : (ℕ → ℕ) → α → β} (hf : Runs f) (hh : Runs h) :
    Runs (fun g a => f g (h g a)) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hh
  exact ⟨.comp c d, fun g a => by rw [eval_comp, hd, Part.bind_some, hc]⟩

theorem pair {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : (ℕ → ℕ) → α → β} {h : (ℕ → ℕ) → α → γ} (hf : Runs f) (hh : Runs h) :
    Runs (fun g a => (f g a, h g a)) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hh
  exact ⟨.pair c d, fun g a => by rw [eval_pair, hc, hd, Part.bind_some, Part.map_some]; rfl⟩

theorem recNat {α β : Type} [Primcodable α] [Primcodable β]
    {f : (ℕ → ℕ) → α → β} {s : (ℕ → ℕ) → α × ℕ × β → β}
    (hf : Runs f) (hs : Runs s) :
    Runs (fun g (a : α × ℕ) => Nat.rec (motive := fun _ => β) (f g a.1) (fun n ih => s g (a.1, n, ih)) a.2) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hs
  refine ⟨.prec c d, fun g ⟨a, k⟩ => ?_⟩
  change (OCode.prec c d).eval g (Nat.pair (encode a) k) =
    Part.some (encode (Nat.rec (motive := fun _ => β) (f g a) (fun n ih => s g (a, n, ih)) k))
  induction k with
  | zero =>
    rw [P4.OracleCodes.Proof.eval_prec_zero]
    exact hc g a
  | succ k ih =>
    rw [P4.OracleCodes.Proof.eval_prec_succ, ih, Part.bind_some]
    exact hd g (a, k, _)

theorem fold {α β γ : Type} [Primcodable α] [Primcodable β] [Inhabited β] [Primcodable γ]
    {items : (ℕ → ℕ) → α → List β} {init : (ℕ → ℕ) → α → γ}
    {step : (ℕ → ℕ) → α × γ × β → γ}
    (hl : Runs items) (hi : Runs init) (hs : Runs step) :
    Runs (fun g a => (items g a).foldl (fun acc b => step g (a, acc, b)) (init g a)) := by
  let f (g : ℕ → ℕ) (u : (α × List β) × ℕ × γ) :=
    step g (u.1.1, u.2.2, u.1.2.getD u.2.1 default)
  have hidx : Primrec (fun u : (α × List β) × ℕ × γ => u.1.2.getD u.2.1 default) :=
    (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hf : Runs f := comp hs (pure ((Primrec.fst.comp Primrec.fst).pair
    ((Primrec.snd.comp Primrec.snd).pair hidx)))
  have h := comp (recNat (comp hi (pure Primrec.fst)) hf)
    (pair (pair (pure Primrec.id) hl) (comp (pure Primrec.list_length) hl))
  convert h using 3
  rename_i g a
  let l := items g a
  let s := fun (acc : γ) (b : β) => step g (a, acc, b)
  suffices hh : ∀ k ≤ l.length,
      (l.take k).foldl s (init g a) =
        Nat.rec (motive := fun _ => γ) (init g a) (fun n ih => s ih (l.getD n default)) k by simpa [l, s, f] using hh l.length le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < l.length := by omega
    rw [List.take_succ_eq_append_getElem hk', List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (by omega)]
    change s _ l[k] = s _ (l.getD k default)
    rw [List.getD_eq_getElem _ _ hk']

theorem find {pred : (ℕ → ℕ) → ℕ × ℕ → ℕ} (h : Runs pred) :
    ∃ c : OCode, ∀ g n, (c.eval g n) =
      Nat.rfind (fun m => Part.some (decide (pred g (n, m) = 0))) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨.comp (.rfind' d) (.pair P4.OracleCodes.Proof.identity .zero), fun g n => ?_⟩
  rw [eval_comp, eval_pair, P4.OracleCodes.Proof.eval_identity, eval_zero, Part.bind_some,
    Part.map_some, Part.bind_some, P4.OracleCodes.Proof.eval_rfind_zero]
  congr 1
  funext m
  have he := hd g (n, m)
  change d.eval g (Nat.pair n m) = Part.some (pred g (n, m)) at he
  rw [he]
  rfl

theorem map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {u : (ℕ → ℕ) → α → β} (hf : Primrec f) (hu : Runs u) :
    Runs (fun g a => f (u g a)) :=
  comp (pure hf) hu

theorem map₂ {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable δ] {f : β → γ → δ} {u : (ℕ → ℕ) → α → β} {v : (ℕ → ℕ) → α → γ}
    (hf : Primrec₂ f) (hu : Runs u) (hv : Runs v) :
    Runs (fun g a => f (u g a) (v g a)) :=
  map hf (pair hu hv)

theorem foldr {α β γ : Type} [Primcodable α] [Primcodable β] [Inhabited β] [Primcodable γ]
    {items : (ℕ → ℕ) → α → List β} {init : (ℕ → ℕ) → α → γ}
    {step : (ℕ → ℕ) → α × γ × β → γ}
    (hl : Runs items) (hi : Runs init) (hs : Runs step) :
    Runs (fun g a => (items g a).foldr (fun b acc => step g (a, acc, b)) (init g a)) := by
  simpa only [List.foldl_reverse] using fold (map Primrec.list_reverse hl) hi hs

theorem changeOracle {α β : Type} [Primcodable α] [Primcodable β]
    {f : (ℕ → ℕ) → α → β} {reader : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Runs f) (hr : Runs reader) : Runs (fun g a => f (reader g) a) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hr
  refine ⟨P4.WeihrauchPreorder.Proof.substitute d c, fun g a => ?_⟩
  rw [P4.WeihrauchPreorder.Proof.eval_substitute c
    (show Realizes d g (reader g) from fun n => Part.eq_some_iff.mp (hd g n))]
  exact hc _ _

theorem listMap {α β γ : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    [Primcodable γ] {items : (ℕ → ℕ) → α → List β}
    {f : (ℕ → ℕ) → α × β → γ} (hi : Runs items) (hf : Runs f) :
    Runs (fun g a => (items g a).map fun b => f g (a, b)) := by
  have hs := map₂ Primrec.list_cons
    (comp hf (pure (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))))
    (pure (Primrec.fst.comp Primrec.snd))
  have hr := foldr hi (pure (Primrec.const ([] : List γ))) hs
  convert hr using 3
  exact List.map_eq_foldr

theorem constant {α β : Type} [Primcodable α] [Primcodable β] (b : β) :
    Runs (fun _ (_ : α) => b) := pure (Primrec.const b)

theorem readAt {α : Type} [Primcodable α] {reader : (ℕ → ℕ) → ℕ → ℕ}
    {key : α → ℕ} (hr : Runs reader) (hk : Primrec key) :
    Runs (fun g a => reader g (key a)) :=
  comp hr (pure hk)

theorem listFlatMap {α β γ : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    [Primcodable γ] {items : (ℕ → ℕ) → α → List β}
    {f : (ℕ → ℕ) → α × β → List γ} (hi : Runs items) (hf : Runs f) :
    Runs (fun g a => (items g a).flatMap fun b => f g (a, b)) :=
  map Primrec.list_flatten (listMap hi hf)

section Layered

variable {α β : Type} [Primcodable α] [DecidableEq α] [Inhabited α]
  [Primcodable β] [Inhabited β]

/-- Expand the requested roots to the given depth, retaining each preceding layer
in the order needed to evaluate it from its children. -/
def layers (children : α → List α) (roots : List α) :
    ℕ → List α × List (List α)
  | 0 => (roots, [])
  | n + 1 => layers children (roots.flatMap children) n |>.map id (· ++ [roots])

omit [DecidableEq α] in
theorem runs_layers {children : (ℕ → ℕ) → α → List α} (hc : Runs children) :
    Runs (fun g (v : List α × ℕ) => layers (children g) v.1 v.2) := by
  let State := List α × List (List α)
  let step (g : ℕ → ℕ) (s : State) : State :=
    (s.1.flatMap (children g), s.1 :: s.2)
  have he : Runs step := by
    apply pair
    · exact listFlatMap (pure Primrec.fst) (comp hc (pure Primrec.snd))
    · exact pure (Primrec.list_cons.comp Primrec.fst Primrec.snd)
  have hi : Primrec (fun l : List α => (l, ([] : List (List α)))) :=
    Primrec.id.pair (Primrec.const [])
  have hr := recNat (pure hi) (comp he (pure (Primrec.snd.comp Primrec.snd)))
  have shift (g : ℕ → ℕ) (roots : List α) (n : ℕ) (rest : List (List α)) :
      Nat.rec (motive := fun _ => State) (roots, rest) (fun _ s => step g s) n =
        (layers (children g) roots n).map id (· ++ rest) := by
    induction n generalizing roots rest with
    | zero => rfl
    | succ n ih =>
      have unfoldFirst (s : State) (k : ℕ) :
          Nat.rec (motive := fun _ => State) s (fun _ z => step g z) (k + 1) =
            Nat.rec (motive := fun _ => State) (step g s) (fun _ z => step g z) k := by
        induction k with
        | zero => rfl
        | succ k hk =>
          exact congrArg (step g) hk
      rw [unfoldFirst, ih]
      simp only [layers, Prod.map, id_eq, List.append_assoc, List.singleton_append]
  convert hr using 3
  rename_i g v
  simpa only [Prod.map, id_eq, List.append_nil, Prod.mk.eta] using
    (shift g v.1 v.2 []).symm

def fetch (a : α) (table : List (α × β)) : β := (table.lookup a).getD default

omit [Inhabited α] in
theorem primFetch : Primrec₂ (fetch : α → List (α × β) → β) :=
  Primrec₂.mk (Primrec.option_getD.comp Primrec.listLookup (Primrec.const default))

/-- Evaluate the deepest layer with the base case, then use each resulting table
to evaluate its parent layer. -/
def layered (children : α → List α) (base : α → β)
    (step : α → List (α × β) → β) (n : ℕ) (root : α) : β :=
  let levels := layers children [root] n
  let table := levels.2.foldl
    (fun table l => l.map fun a => (a, step a table))
    (levels.1.map fun a => (a, base a))
  fetch root table

theorem runs_layered {children : (ℕ → ℕ) → α → List α}
    {base : (ℕ → ℕ) → α → β} {step : (ℕ → ℕ) → α × List (α × β) → β}
    (hc : Runs children) (hb : Runs base) (hs : Runs step) :
    Runs (fun g (v : ℕ × α) => layered (children g) (base g) (fun a l => step g (a, l)) v.1 v.2) := by
  let State := (ℕ × α) × List (α × β) × List α
  have hl := comp (runs_layers hc)
    (pure ((Primrec.list_cons.comp Primrec.snd (Primrec.const [])).pair Primrec.fst))
  have hi := listMap (map Primrec.fst hl)
    (pair (pure Primrec.snd) (comp hb (pure Primrec.snd)))
  have hstep : Runs (fun g (v : State) => v.2.2.map fun a => (a, step g (a, v.2.1))) := by
    refine listMap (f := fun g (w : State × α) => (w.2, step g (w.2, w.1.2.1)))
      (pure (Primrec.snd.comp Primrec.snd)) ?_
    exact pair (pure Primrec.snd) (comp hs (pure
      (Primrec.snd.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
  exact map₂ primFetch (pure Primrec.snd) (fold (map Primrec.snd hl) hi hstep)

omit [Primcodable α] [Inhabited α] [Primcodable β] in
theorem layered_correct (children : α → List α) (base : α → β)
    (step : α → List (α × β) → β) (f : ℕ → α → β) (R : α → β → β → Prop)
    (hbase : ∀ a, R a (base a) (f 0 a))
    (hstep : ∀ n a table, (∀ b ∈ children a, R b (fetch b table) (f n b)) →
      R a (step a table) (f (n + 1) a)) (n : ℕ) (a : α) :
    R a (layered children base step n a) (f n a) := by
  let result (roots : List α) (n : ℕ) :=
    let levels := layers children roots n
    levels.2.foldl (fun table l => l.map fun a => (a, step a table))
      (levels.1.map fun a => (a, base a))
  have hresult : ∀ n roots b, b ∈ roots → R b (fetch b (result roots n)) (f n b) := by
    intro n
    induction n with
    | zero =>
      intro roots b hb
      change R b (fetch b (roots.map fun a => (a, base a))) (f 0 b)
      rw [fetch, List.lookup_graph _ hb]
      exact hbase b
    | succ n ih =>
      intro roots b hb
      have he : result roots (n + 1) = roots.map (fun a =>
          (a, step a (result (roots.flatMap children) n))) := by
        simp [result, layers, List.foldl_append]
      rw [he, fetch, List.lookup_graph _ hb]
      apply hstep
      intro c hc
      exact ih _ _ (List.mem_flatMap.mpr ⟨b, hb, hc⟩)
  exact hresult n [a] a (by simp)

end Layered

theorem choose {α β : Type} [Primcodable α] [Primcodable β]
    {test : (ℕ → ℕ) → α → Bool} {yes no : (ℕ → ℕ) → α → β}
    (ht : Runs test) (hy : Runs yes) (hn : Runs no) :
    Runs (fun g a => bif test g a then yes g a else no g a) :=
  map (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)) (pair ht (pair hy hn))

end Program

def CanonicalBox (G : Game) (c : ℕ) : Prop :=
  ∀ e ∈ listOf c, ∃ (i : G.Player) (h : G.History) (a : G.Act i), nth e 0 = canonIdx i h a

theorem canonical_box_transfer {G : Game} {z : ℕ → ℝ} {x : Profile G} {c : ℕ}
    (hc : CanonicalBox G c) (hx : RepresentsProfile z x) :
    z ∈ hcOpen c ↔ profTable G x ∈ hcOpen c := by
  have he (e) (hm : e ∈ listOf c) : z (nth e 0) = profTable G x (nth e 0) := by
    obtain ⟨i, h, a, he⟩ := hc e hm
    rw [he, hx i h a, table_canon]
  exact ⟨fun hz e hm => he e hm ▸ hz e hm, fun hp e hm => (he e hm).symm ▸ hp e hm⟩

namespace BoxSearch

open Fraction (Q unpack add sub err less value)
open Program (Runs)

def reindex (j m : ℕ) : ℕ :=
  Nat.pair j.unpair.1 (Nat.pair j.unpair.2.unpair.1 (Nat.pair j.unpair.2.unpair.2 m))

theorem prim_reindex : Primrec₂ reindex := by
  let l := P4.Representations.Proof.primLeft
  let r := P4.Representations.Proof.primRight
  have hl := l.comp (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
  have hr := r.comp (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
  exact Primrec₂.mk (Primrec₂.natPair.comp hl (Primrec₂.natPair.comp (l.comp hr)
    (Primrec₂.natPair.comp (r.comp hr) Primrec.snd)))

@[simp] theorem reindex_canon {G : Game} (i : G.Player) (h : G.History) (a : G.Act i) (m : ℕ) :
    reindex (canonIdx i h a) m = queryCode i h a m := by
  simp [reindex, canonIdx, queryCode, Nat.unpair_pair]

def checkAmounts (v : ℕ × Q × ℕ) : Bool :=
  decide (less (unpack (nth v.1 1)) (sub v.2.1 (err v.2.2)) ∧
    less (add v.2.1 (err v.2.2)) (unpack (nth v.1 2)))

def check (q : ℕ → ℕ) (e m : ℕ) : Bool :=
  checkAmounts (e, unpack (q (reindex (nth e 0) m)), m)

theorem check_iff (q : ℕ → ℕ) (e m : ℕ) :
    check q e m = true ↔
      (ratOfNat (nth e 1) : ℝ) < (ratOfNat (q (reindex (nth e 0) m)) : ℝ) - (1 / 2 : ℝ)^m ∧
      (ratOfNat (q (reindex (nth e 0) m)) : ℝ) + (1 / 2 : ℝ)^m < (ratOfNat (nth e 2) : ℝ) := by
  simp [check, checkAmounts, Fraction.less_iff]

def test (q : ℕ → ℕ) (c m : ℕ) : Bool := (listOf c).all (fun e => check q e m)

theorem check_sound {G : Game} {q : ℕ → ℕ} {x : Profile G} (hq : NamesProfile G q x)
    {c m} (hc : CanonicalBox G c) (ht : test q c m = true) : profTable G x ∈ hcOpen c := by
  intro e he
  have hh := (check_iff q e m).mp ((List.all_eq_true.mp ht) e he)
  obtain ⟨i, h, a, hj⟩ := hc e he
  rw [hj, reindex_canon] at hh
  rw [hj, table_canon]
  have hbound := abs_le.mp (hq i h a m)
  exact ⟨by linarith [hh.1, hbound.2], by linarith [hh.2, hbound.1]⟩

theorem list_eventually {α : Type} (P : α → ℕ → Prop) (l : List α)
    (h : ∀ a ∈ l, ∃ m, ∀ n ≥ m, P a n) :
    ∃ m, ∀ n ≥ m, ∀ a ∈ l, P a n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨m₁, hm₁⟩ := h a (by simp)
    obtain ⟨m₂, hm₂⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨max m₁ m₂, fun n hn b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hm₁ n ((le_max_left _ _).trans hn)
    · exact hm₂ n ((le_max_right _ _).trans hn) b hb

theorem check_complete {G : Game} {q : ℕ → ℕ} {x : Profile G} (hq : NamesProfile G q x)
    {c} (hc : CanonicalBox G c) (hx : profTable G x ∈ hcOpen c) : ∃ m, test q c m = true := by
  have hs : ∀ e ∈ listOf c, ∃ m, ∀ n ≥ m, check q e n = true := by
    intro e he
    obtain ⟨i, h, a, hj⟩ := hc e he
    obtain ⟨hl, hu⟩ := hx e he
    rw [hj, table_canon] at hl hu
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
      (lt_min (half_pos (sub_pos.mpr hl)) (half_pos (sub_pos.mpr hu))) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => (check_iff q e n).mpr ?_⟩
    rw [hj, reindex_canon]
    have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hn
    have hbound := abs_le.mp (hq i h a n)
    exact ⟨by linarith [hN.trans_le (min_le_left _ _), hbound.1],
      by linarith [hN.trans_le (min_le_right _ _), hbound.2]⟩
  obtain ⟨m, hm⟩ := list_eventually (fun e n => check q e n = true) (listOf c) hs
  exact ⟨m, List.all_eq_true.mpr (hm m le_rfl)⟩

theorem prim_check : Primrec checkAmounts := by
  unfold checkAmounts
  have he : Primrec (fun v : ℕ × Q × ℕ => v.1) := Primrec.fst
  have hq : Primrec (fun v : ℕ × Q × ℕ => v.2.1) := Primrec.fst.comp Primrec.snd
  have hm := Fraction.prim_err.comp (Primrec.snd.comp (Primrec.snd :
    Primrec (Prod.snd : ℕ × Q × ℕ → Q × ℕ)))
  have hlo := Fraction.prim_unpack.comp (Hilbert.prim_nth he 1)
  have hhi := Fraction.prim_unpack.comp (Hilbert.prim_nth he 2)
  exact ((Fraction.prim_less.comp hlo (Fraction.prim_sub.comp hq hm)).and
    (Fraction.prim_less.comp (Fraction.prim_add.comp hq hm) hhi)).decide

abbrev CheckState := (ℕ × ℕ) × Bool × ℕ

theorem runs_check : Runs (fun g (u : CheckState) =>
    check (fun j => g (2 * j + 1)) u.2.2 u.1.2) := by
  have e : Primrec (fun u : CheckState => u.2.2) := Primrec.snd.comp Primrec.snd
  have m : Primrec (fun u : CheckState => u.1.2) := Primrec.snd.comp Primrec.fst
  have idx : Primrec (fun u : CheckState => 2 * reindex (nth u.2.2 0) u.1.2 + 1) :=
    Hilbert.prim_oddIndex.comp (prim_reindex.comp (Hilbert.prim_nth e 0) m)
  have readVal : Runs (fun g (u : CheckState) => unpack (g (2 * reindex (nth u.2.2 0) u.1.2 + 1))) :=
    Program.comp (Program.pure Fraction.prim_unpack) (Program.comp Program.read (Program.pure idx))
  have readAll : Runs (fun g (u : CheckState) =>
      (u.2.2, unpack (g (2 * reindex (nth u.2.2 0) u.1.2 + 1)), u.1.2)) :=
    Program.pair (Program.pure e) (Program.pair readVal (Program.pure m))
  unfold check
  exact Program.comp (f := fun _ => checkAmounts) (Program.pure prim_check) readAll

theorem runs_test : Runs (fun g (v : ℕ × ℕ) => test (fun j => g (2 * j + 1)) v.1 v.2) := by
  have tl : Primrec (fun a : ℕ × ℕ => listOf a.1) := (Primrec.ofNat (List ℕ)).comp Primrec.fst
  have acc : Primrec (fun u : CheckState => u.2.1) := Primrec.fst.comp Primrec.snd
  have both : Primrec (fun b : Bool × Bool => b.1 && b.2) := Primrec.and
  have step : Runs (fun g (u : CheckState) => u.2.1 && check (fun j => g (2 * j + 1)) u.2.2 u.1.2) :=
    Program.comp (Program.pure both) (Program.pair (Program.pure acc) runs_check)
  have ht := Program.fold (Program.pure tl) (Program.pure (Primrec.const true)) step
  obtain ⟨code, hcode⟩ := ht
  refine ⟨code, fun g v => ?_⟩
  rw [hcode]
  congr 2
  unfold test
  let l := listOf v.1
  have he (b : Bool) : l.foldl (fun u e => u && check (fun j => g (2 * j + 1)) e v.2) b =
      (b && l.all (fun e => check (fun j => g (2 * j + 1)) e v.2)) := by
    induction l generalizing b with
    | nil => simp
    | cons e l ih => simp [ih, Bool.and_assoc]
  simpa [l] using he true

def candidate (g : ℕ → ℕ) (v : ℕ × ℕ) : ℕ :=
  if test (fun j => g (2 * j + 1)) (nth (g (2 * v.2.unpair.1)) 2) v.2.unpair.2 then 0 else 1

theorem runs_candidate : Runs candidate := by
  have h : Primrec (fun v : ℕ × ℕ => v.2.unpair.1) :=
    P4.Representations.Proof.primLeft.comp Primrec.snd
  have hm : Primrec (fun v : ℕ × ℕ => v.2.unpair.2) :=
    P4.Representations.Proof.primRight.comp Primrec.snd
  have hcond : Primrec (fun b : Bool => if b then (0 : ℕ) else 1) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true)) (Primrec.const 0) (Primrec.const 1)
  unfold candidate
  exact Program.comp (Program.pure hcond) (Program.comp runs_test
      (Program.pair (Program.comp (Program.pure (Hilbert.prim_nth Primrec.id 2))
        (Program.comp Program.read
          (Program.pure (Primrec.nat_mul.comp (Primrec.const 2) h)))) (Program.pure hm)))

theorem search :
    ∃ S : OCode, ∀ e q : ℕ → ℕ,
      (∃ k m, test q (nth (e k) 2) m = true) →
      ∃ k m, Realizes S (pairStream e q) (fun _ => k) ∧ test q (nth (e k) 2) m = true := by
  obtain ⟨c, hc⟩ := Program.find runs_candidate
  obtain ⟨project, hleft⟩ := primitiveCode P4.Representations.Proof.primLeft
  refine ⟨.comp project (.comp c .zero), fun e q ⟨k, m, hm⟩ => ?_⟩
  let g := pairStream e q
  have he (v : ℕ) : g (2 * v) = e v := by
    have hh : (2 * v) / 2 = v := by omega
    simp [g, pairStream, hh]
  have hq (v : ℕ) : g (2 * v + 1) = q v := by
    have hh : (2 * v + 1) / 2 = v := by omega
    simp [g, pairStream, hh]
  have hs (v : ℕ) : candidate g (0, v) = 0 ↔
      test q (nth (e v.unpair.1) 2) v.unpair.2 = true := by
    simp [candidate, he, funext hq]
  have hh := (hs (Nat.pair k m)).mpr (by simpa only [Nat.unpair_pair] using hm)
  let accept := fun v => decide (candidate g (0, v) = 0)
  have ht : accept (Nat.pair k m) = true := decide_eq_true hh
  obtain ⟨v, hv, _⟩ := Nat.rfind_min' (p := accept) ht
  have hfound : candidate g (0, v) = 0 := by
    have hw := Nat.rfind_spec hv
    change true ∈ Part.some (accept v) at hw
    exact of_decide_eq_true (Part.mem_some_iff.mp hw).symm
  refine ⟨v.unpair.1, v.unpair.2, fun _ => ?_, (hs v).mp hfound⟩
  rw [eval_comp, eval_comp, eval_zero, Part.bind_some, hc]
  exact Part.mem_bind_iff.mpr ⟨v, hv, by rw [hleft]; exact Part.mem_some _⟩

end BoxSearch

namespace SimplexBoxes

open Fraction (Q unpack add less value)

def empty : ℕ := Encodable.encode ([0] : List ℕ)

theorem empty_spec (x : ℕ → ℝ) : x ∉ hcOpen empty := by
  intro h
  have hh := h 0 (by simp [empty, listOf])
  have hh0 : ∀ i, nth 0 i = 0 := by
    intro i
    have hnil : listOf 0 = [] := by simp [listOf]
    simp [nth, hnil]
  simp only [hh0] at hh
  exact lt_asymm hh.1 hh.2

def entry (i h a l u : ℕ) : ℕ :=
  Encodable.encode [Nat.pair i (Nat.pair h a), l, u]

@[simp] theorem nth_entry (i h a l u : ℕ) :
    nth (entry i h a l u) 0 = Nat.pair i (Nat.pair h a) ∧
    nth (entry i h a l u) 1 = l ∧ nth (entry i h a l u) 2 = u := by
  simp [entry, nth, listOf]

def progSum (l : List ℕ) (j : ℕ) : Q :=
  l.foldl (fun b e => add b (unpack (nth e j))) Fraction.zero

@[simp] theorem value_progSum (l : List ℕ) (j : ℕ) :
    value (progSum l j) = (l.map (fun e => (ratOfNat (nth e j) : ℝ))).sum := by
  have h (a : Q) : value (l.foldl (fun b e => add b (unpack (nth e j))) a) =
      value a + (l.map (fun e => (ratOfNat (nth e j) : ℝ))).sum := by
    induction l generalizing a with
    | nil => simp
    | cons e l ih => simp [ih, add_assoc]
  simp [progSum, h]

def entries (i h n c : ℕ) : List ℕ :=
  (List.range n).map fun a =>
    let b := nth c a
    entry i h a b.unpair.1 b.unpair.2

theorem entries_eq (i h n c : ℕ) :
    entries i h n c = List.ofFn (fun a : Fin n =>
      entry i h a (nth c a).unpair.1 (nth c a).unpair.2) := by
  apply List.ext_getElem
  · simp [entries]
  · intro j h₁ h₂
    simp [entries]

def select (i h n c : ℕ) : ℕ :=
  let l := entries i h n c
  if less Fraction.one (progSum l 1) ∨ less (progSum l 2) Fraction.one then
    Encodable.encode l
  else empty

theorem cert_iff (i h n c : ℕ) :
    (less Fraction.one (progSum (entries i h n c) 1) ∨
      less (progSum (entries i h n c) 2) Fraction.one) ↔
      (1 < ∑ a : Fin n, (ratOfNat (nth c a).unpair.1 : ℝ)) ∨
        (∑ a : Fin n, (ratOfNat (nth c a).unpair.2 : ℝ)) < 1 := by
  simp [Fraction.less_iff, entries_eq, List.map_ofFn, List.sum_ofFn, (nth_entry _ _ _ _ _).2.1,
    (nth_entry _ _ _ _ _).2.2]

theorem member_iff (i h n c : ℕ) (z : ℕ → ℝ) :
    z ∈ hcOpen (Encodable.encode (entries i h n c)) ↔
      ∀ a : Fin n, (ratOfNat (nth c a).unpair.1 : ℝ) < z (Nat.pair i (Nat.pair h a)) ∧
        z (Nat.pair i (Nat.pair h a)) < (ratOfNat (nth c a).unpair.2 : ℝ) := by
  change (∀ e ∈ listOf _, _) ↔ _
  simp [listOf, entries_eq, List.mem_ofFn, (nth_entry _ _ _ _ _).1, (nth_entry _ _ _ _ _).2]

theorem select_sound {G : Game} (x : Profile G) (i : G.Player) (h c : ℕ) :
    profTable G x ∉ hcOpen (select i h (G.nA i) c) := by
  simp only [select]
  split
  · rename_i hcert
    intro hx
    have hh := (member_iff i h (G.nA i) c (profTable G x)).mp hx
    have ht (a : G.Act i) :
        profTable G x (Nat.pair i (Nat.pair h a)) = (x i).prob (G.decodeHist h) a := by
      unfold profTable
      generalize he : (Nat.pair (i : ℕ) (Nat.pair h (a : ℕ))).unpair = w
      rw [Nat.unpair_pair] at he
      subst w
      simp only [Nat.unpair_pair]
      rw [decode_player_val G i, decode_act_val G i a]
    simp_rw [ht] at hh
    rcases (cert_iff _ _ _ _).mp hcert with hlo | hhi
    · have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => (hh a).1.le)
      rw [(x i).sum_one] at hsum
      exact hlo.not_ge hsum
    · have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => (hh a).2.le)
      rw [(x i).sum_one] at hsum
      exact hhi.not_ge hsum
  · exact empty_spec _

theorem select_complete (i h : ℕ) {n : ℕ} (hn : 0 < n) (z : ℕ → ℝ)
    (hz : (∑ a : Fin n, z (Nat.pair i (Nat.pair h a))) ≠ 1) :
    ∃ c, z ∈ hcOpen (select i h n c) := by
  let f (a : Fin n) := z (Nat.pair i (Nat.pair h a))
  let η := |(∑ a, f a) - 1| / (2 * n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hη : 0 < η := div_pos (abs_pos.mpr (sub_ne_zero.mpr hz)) (by positivity)
  have hlow (a : Fin n) :
      ∃ l : ℕ, f a - η < (ratOfNat l : ℝ) ∧ (ratOfNat l : ℝ) < f a := by
    obtain ⟨l, hl, hr⟩ := exists_rat_btwn (show f a - η < f a by linarith)
    obtain ⟨c, rfl⟩ := P4.Representations.Proof.ratSurj l
    exact ⟨c, hl, hr⟩
  have hupp (a : Fin n) :
      ∃ u : ℕ, f a < (ratOfNat u : ℝ) ∧ (ratOfNat u : ℝ) < f a + η := by
    obtain ⟨u, hl, hr⟩ := exists_rat_btwn (show f a < f a + η by linarith)
    obtain ⟨c, rfl⟩ := P4.Representations.Proof.ratSurj u
    exact ⟨c, hl, hr⟩
  choose l hl using hlow
  choose u hu using hupp
  let c := Encodable.encode (List.ofFn fun a : Fin n => Nat.pair (l a) (u a))
  have hc (a : Fin n) : nth c a = Nat.pair (l a) (u a) := by
    simp [c, nth, listOf, a.isLt]
  have hcert := cert_iff i h n c
  have hηeq : (n : ℝ) * η = |(∑ a, f a) - 1| / 2 := by
    dsimp [η]
    field_simp
  have hcert' : (1 < ∑ a : Fin n, (ratOfNat (l a) : ℝ)) ∨
      (∑ a : Fin n, (ratOfNat (u a) : ℝ)) < 1 := by
    rcases lt_or_gt_of_ne hz with hs | hs
    · right
      have hh := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => (hu a).2.le)
      rw [Finset.sum_add_distrib] at hh
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      change (∑ a, f a) < 1 at hs
      rw [abs_of_neg (sub_neg.mpr hs)] at hηeq
      linarith
    · left
      have hh := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => (hl a).1.le)
      rw [Finset.sum_sub_distrib] at hh
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      change 1 < ∑ a, f a at hs
      rw [abs_of_pos (sub_pos.mpr hs)] at hηeq
      linarith
  refine ⟨c, ?_⟩
  rw [select, ite_eq_left (hcert.mpr (by simpa only [hc, Nat.unpair_pair] using hcert'))]
  apply (member_iff i h n c z).mpr
  intro a
  simpa only [hc, Nat.unpair_pair] using And.intro (hl a).2 (hu a).1

def simplex (r : ℕ → ℕ) (k : ℕ) : ℕ :=
  let i := k.unpair.1
  let h := k.unpair.2.unpair.1
  let c := k.unpair.2.unpair.2
  if i < r (Nat.pair 0 0 + 1) + 2 then
    select i h (r (Nat.pair 1 i + 1) + 2) c
  else empty

theorem simplex_sound (r : ℕ → ℕ) (k : ℕ)
    (x : Profile (decodeInstance (tailStream r)).G) :
    profTable _ x ∉ hcOpen (simplex r k) := by
  simp only [simplex]
  split
  · rename_i hi
    let i : (decodeInstance (tailStream r)).G.Player := ⟨k.unpair.1, hi⟩
    exact select_sound x i _ _
  · exact empty_spec _

theorem simplex_complete (r : ℕ → ℕ) (z : ℕ → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (hs : ∀ k, z ∉ hcOpen (simplex r k)) :
    ∃ x : Profile (decodeInstance (tailStream r)).G, RepresentsProfile z x := by
  classical
  let G := (decodeInstance (tailStream r)).G
  have sums (i : G.Player) (h : G.History) : ∑ a : G.Act i, z (canonIdx i h a) = 1 := by
    by_contra hn
    obtain ⟨c, hc⟩ := select_complete i (codeHist h) (by have := G.two_le_nA i; omega) z hn
    have he : simplex r (Nat.pair i (Nat.pair (codeHist h) c)) =
        select i (codeHist h) (G.nA i) c := by
      have hi : (i : ℕ) < r (Nat.pair 0 0 + 1) + 2 := i.isLt
      simp [simplex, Nat.unpair_pair, hi, G, decodeInstance, tailStream, gameOf]
    exact hs _ (he.symm ▸ hc)
  let x : Profile G := fun i =>
    { prob := fun h a => z (canonIdx i h a)
      nonneg := fun h a => (hz (canonIdx i h a)).1
      sum_one := sums i }
  exact ⟨x, fun _ _ _ => rfl⟩

theorem prim_entry :
    Primrec (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => entry v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  let α := ℕ × ℕ × ℕ × ℕ × ℕ
  have i : Primrec (fun v : α => v.1) := Primrec.fst
  have h : Primrec (fun v : α => v.2.1) := Primrec.fst.comp Primrec.snd
  have a : Primrec (fun v : α => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have l : Primrec (fun v : α => v.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have u : Primrec (fun v : α => v.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.encode.comp (Primrec.list_cons.comp (Primrec₂.natPair.comp i
    (Primrec₂.natPair.comp h a)) (Primrec.list_cons.comp l (Primrec.list_cons.comp u (Primrec.const []))))

theorem prim_entries :
    Primrec (fun v : ℕ × ℕ × ℕ × ℕ => entries v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  let α := ℕ × ℕ × ℕ × ℕ
  have n : Primrec (fun v : α => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have c : Primrec (fun v : α × ℕ => v.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have b := (Primrec.list_getD 0).comp ((Primrec.ofNat (List ℕ)).comp c) Primrec.snd
  have h : Primrec (fun v : α × ℕ => v.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.list_map (Primrec.list_range.comp n) (Primrec₂.mk
    (prim_entry.comp ((Primrec.fst.comp Primrec.fst).pair (h.pair (Primrec.snd.pair
      ((P4.Representations.Proof.primLeft.comp b).pair
        (P4.Representations.Proof.primRight.comp b)))))))

theorem prim_progSum (j : ℕ) : Primrec (fun l => progSum l j) := by
  let α := List ℕ × Q × ℕ
  have a : Primrec (fun v : α => v.2.1) := Primrec.fst.comp Primrec.snd
  have e : Primrec (fun v : α => v.2.2) := Primrec.snd.comp Primrec.snd
  have step : Primrec (fun v : α => add v.2.1 (unpack (nth v.2.2 j))) :=
    Fraction.prim_add.comp a (Fraction.prim_unpack.comp (Hilbert.prim_nth e j))
  have hc : Primrec₂ (fun (_ : List ℕ) (u : Q × ℕ) => add u.1 (unpack (nth u.2 j))) :=
    Primrec₂.mk step
  exact Primrec.list_foldl (Primrec.id (α := List ℕ)) (Primrec.const Fraction.zero) hc

theorem prim_select :
    Primrec (fun v : ℕ × ℕ × ℕ × ℕ => select v.1 v.2.1 v.2.2.1 v.2.2.2) :=
  Primrec.ite ((Fraction.prim_less.comp (Primrec.const Fraction.one)
    ((prim_progSum 1).comp prim_entries)).or
      (Fraction.prim_less.comp ((prim_progSum 2).comp prim_entries)
        (Primrec.const Fraction.one)))
    (Primrec.encode.comp prim_entries) (Primrec.const empty)

theorem runs_simplex : Program.Runs simplex := by
  let l := P4.Representations.Proof.primLeft
  let rr := P4.Representations.Proof.primRight
  have i := l
  have h := l.comp rr
  have c := rr.comp rr
  have add2 : Primrec (fun n : ℕ => n + 2) :=
    Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  have key : Primrec (fun k : ℕ => Nat.pair 1 k.unpair.1 + 1) :=
    Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) i)
  have nA := Program.comp (Program.pure add2) (Program.comp Program.read (Program.pure key))
  have readK : Program.Runs (fun g (_ : ℕ) => g (Nat.pair 0 0 + 1)) :=
    Program.comp Program.read (Program.pure (Primrec.const (Nat.pair 0 0 + 1)))
  have k : Program.Runs (fun g (_ : ℕ) => g (Nat.pair 0 0 + 1) + 2) :=
    Program.comp (f := fun _ n => n + 2) (Program.pure add2) readK
  have lookup := Program.comp (Program.pure prim_select)
    (Program.pair (Program.pure i) (Program.pair (Program.pure h)
      (Program.pair nA (Program.pure c))))
  have selectFinal : Primrec (fun v : ℕ × ℕ × ℕ =>
      if v.1 < v.2.1 then v.2.2 else empty) :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) (Primrec.const empty)
  unfold simplex
  exact Program.comp (Program.pure selectFinal) (Program.pair (Program.pure i) (Program.pair k lookup))

end SimplexBoxes

/-- Conditions on one uniform stream of finite violation certificates. -/
def CertifiedBoxes (E : OCode) : Prop :=
  ∀ r ∈ (SolProblemU MAIN).dom, ∃ e, Realizes E r e ∧
    (∀ k, CanonicalBox (decodeInstance (tailStream r)).G (nth (e k) 2)) ∧
    (∀ (k : ℕ) (y : Profile (decodeInstance (tailStream r)).G),
      profTable _ y ∈ hcOpen (nth (e k) 2) →
      ((epsOf r : ℝ) : EReal) < (decodeInstance (tailStream r)).d y
        ((decodeInstance (tailStream r)).G.decodePlayer (nth (e k) 0))
        ((decodeInstance (tailStream r)).G.decodeHist (nth (e k) 1))) ∧
    (∀ x : Profile (decodeInstance (tailStream r)).G,
      x ∉ (decodeInstance (tailStream r)).Sol (epsOf r) →
      ∃ k, profTable _ x ∈ hcOpen (nth (e k) 2))

theorem violation_from_boxes {E : OCode} (hE : CertifiedBoxes E) : UViolationEffectiveStatement := by
  obtain ⟨S, hS⟩ := BoxSearch.search
  obtain ⟨even, odd, join, heven, hodd, hj⟩ := P4.WeihrauchPreorder.Proof.streamCodes
  refine ⟨E, substitute (join (substitute even E) odd) S, fun r hr => ?_⟩
  obtain ⟨e, he, hc, hsound, hcover⟩ := hE r hr
  refine ⟨e, he, hsound, fun x hx => ⟨hcover x hx, fun q hq => ?_⟩⟩
  obtain ⟨k, hk⟩ := hcover x hx
  obtain ⟨m, hm⟩ := BoxSearch.check_complete hq (hc k) hk
  obtain ⟨v, _, hSv, hv⟩ := hS e q ⟨k, m, hm⟩
  have hj' := hj (realizes_substitute (heven r q) he) (hodd r q)
  exact ⟨v, realizes_substitute hj' hSv, BoxSearch.check_sound hq (hc v) hv⟩

theorem tree_from_certified {E : OCode} (hE : CertifiedBoxes E) : UTreeConstructionStatement := by
  obtain ⟨simplexCode, hsimplex⟩ := SimplexBoxes.runs_simplex
  obtain ⟨getBox, hget⟩ := primitiveCode (Hilbert.prim_nth Primrec.id 2)
  obtain ⟨_, _, join, _, _, hj⟩ := P4.WeihrauchPreorder.Proof.streamCodes
  refine tree_from_boxes (join (.comp getBox E) simplexCode) (fun r hr => ?_)
  obtain ⟨e, he, hc, hsound, hcover⟩ := hE r hr
  let b := pairStream (fun k => nth (e k) 2) (SimplexBoxes.simplex r)
  have hb₀ : Realizes (.comp getBox E) r (fun k => nth (e k) 2) := fun k => by
    rw [eval_comp, Part.eq_some_iff.mpr (he k), Part.bind_some, hget]
    exact Part.mem_some _
  have hb₁ : Realizes simplexCode r (SimplexBoxes.simplex r) := fun k => Part.eq_some_iff.mp (hsimplex r k)
  have hEven (k : ℕ) : b (2 * k) = nth (e k) 2 := by
    have hh : (2 * k) / 2 = k := by omega
    simp [b, pairStream, hh]
  have hOdd (k : ℕ) : b (2 * k + 1) = SimplexBoxes.simplex r k := by
    have hh : (2 * k + 1) / 2 = k := by omega
    simp [b, pairStream, hh]
  refine ⟨b, hj hb₀ hb₁, ?_, ?_⟩
  · intro x hx
    refine ⟨table_cube x, fun k hk => ?_⟩
    by_cases h : k % 2 = 0
    · have heq : k = 2 * (k / 2) := by omega
      have hh : profTable _ x ∈ hcOpen (nth (e (k / 2)) 2) := by
        rwa [← hEven, ← heq]
      exact (hsound _ x hh).not_ge (hx _ _)
    · have heq : k = 2 * (k / 2) + 1 := by omega
      apply SimplexBoxes.simplex_sound r (k / 2) x
      rwa [← hOdd, ← heq]
  · intro z hz
    obtain ⟨x, hx⟩ := SimplexBoxes.simplex_complete r z hz.1 (fun k => hOdd k ▸ hz.2 (2 * k + 1))
    refine ⟨x, ?_, hx⟩
    by_contra hn
    obtain ⟨k, hk⟩ := hcover x hn
    apply hz.2 (2 * k)
    rw [hEven]
    exact (canonical_box_transfer (hc k) hx).mpr hk

namespace Enclosure

open scoped BigOperators
open Fraction (Q value)

abbrev Bounds := Q × Q

def exactBound (q : Q) : Bounds := (q, q)
def plus (a b : Bounds) : Bounds := (Fraction.add a.1 b.1, Fraction.add a.2 b.2)
def times (a b : Bounds) : Bounds := (Fraction.mul a.1 b.1, Fraction.mul a.2 b.2)
def maximum (a b : Bounds) : Bounds := (Fraction.maxQ a.1 b.1, Fraction.maxQ a.2 b.2)
def widen (a : Bounds) (b : Q) : Bounds := (a.1, Fraction.add a.2 b)
def ratio (a b : Bounds) (floor : Q) : Bounds :=
  (Fraction.mul a.1 (Fraction.inv (Fraction.maxQ floor b.2)),
    Fraction.mul a.2 (Fraction.inv (Fraction.maxQ floor b.1)))

def Contains (a : Bounds) (x : ℝ) : Prop := 0 ≤ value a.1 ∧ value a.1 ≤ x ∧ x ≤ value a.2

theorem contains_exact {a : Q} (h : 0 ≤ value a) : Contains (exactBound a) (value a) :=
  ⟨h, le_rfl, le_rfl⟩

theorem contains_plus {a b : Bounds} {x y : ℝ} (ha : Contains a x) (hb : Contains b y) :
    Contains (plus a b) (x + y) := by
  obtain ⟨a₀, al, au⟩ := ha
  obtain ⟨b₀, bl, bu⟩ := hb
  simpa only [Contains, plus, Fraction.value_add] using
    And.intro (add_nonneg a₀ b₀) (And.intro (add_le_add al bl) (add_le_add au bu))

theorem contains_times {a b : Bounds} {x y : ℝ} (ha : Contains a x) (hb : Contains b y) :
    Contains (times a b) (x * y) := by
  obtain ⟨a₀, al, au⟩ := ha
  obtain ⟨b₀, bl, bu⟩ := hb
  simpa only [Contains, times, Fraction.value_mul] using
    And.intro (mul_nonneg a₀ b₀)
      (And.intro (mul_le_mul al bl b₀ (a₀.trans al))
        (mul_le_mul au bu (b₀.trans bl) (a₀.trans (al.trans au))))

theorem contains_max {a b : Bounds} {x y : ℝ} (ha : Contains a x) (hb : Contains b y) :
    Contains (maximum a b) (max x y) := by
  obtain ⟨a₀, al, au⟩ := ha
  obtain ⟨_, bl, bu⟩ := hb
  simpa only [Contains, maximum, Fraction.value_max] using
    And.intro (a₀.trans (le_max_left _ _)) (And.intro (max_le_max al bl) (max_le_max au bu))

theorem contains_widen {a : Bounds} {b : Q} {x y : ℝ} (ha : Contains a x)
    (hl : 0 ≤ y - x) (hu : y - x ≤ value b) : Contains (widen a b) y := by
  obtain ⟨a₀, al, au⟩ := ha
  simp only [Contains, widen, Fraction.value_add]
  exact ⟨a₀, by linarith, by linarith⟩

theorem contains_ratio {a b : Bounds} {x y : ℝ} {floor : Q} (ha : Contains a x)
    (hb : Contains b y) (hf : 0 < value floor) (hfy : value floor ≤ y) :
    Contains (ratio a b floor) (x / y) := by
  obtain ⟨a₀, al, au⟩ := ha
  obtain ⟨_, bl, bu⟩ := hb
  have hp : 0 < y := hf.trans_le hfy
  have h₁ : 0 < max (value floor) (value b.1) := hf.trans_le (le_max_left _ _)
  have h₂ : 0 < max (value floor) (value b.2) := hf.trans_le (le_max_left _ _)
  simp only [Contains, ratio, Fraction.value_mul, Fraction.value_inv,
    Fraction.value_max, ← div_eq_mul_inv]
  refine ⟨div_nonneg a₀ h₂.le, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_right al h₂.le).trans
      (div_le_div_of_nonneg_left (a₀.trans al) hp (bu.trans (le_max_right _ _)))
  · exact (div_le_div_of_nonneg_right au hp.le).trans
      (div_le_div_of_nonneg_left (a₀.trans (al.trans au)) h₁ (max_le hfy bl))

def sum (l : List Bounds) : Bounds := l.foldr plus (exactBound Fraction.zero)
def prod (l : List Bounds) : Bounds := l.foldr times (exactBound Fraction.one)
def maxAll (l : List Bounds) : Bounds := l.foldr maximum (exactBound Fraction.zero)

theorem contains_sum {α : Type} (l : List α) (B : α → Bounds) (f : α → ℝ)
    (h : ∀ a ∈ l, Contains (B a) (f a)) : Contains (sum (l.map B)) (l.map f).sum := by
  induction l with
  | nil => simpa [sum] using contains_exact (a := Fraction.zero) (by simp)
  | cons a l ih =>
    exact contains_plus (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem contains_prod {α : Type} (l : List α) (B : α → Bounds) (f : α → ℝ)
    (h : ∀ a ∈ l, Contains (B a) (f a)) : Contains (prod (l.map B)) (l.map f).prod := by
  induction l with
  | nil => simpa [prod] using contains_exact (a := Fraction.one) (by simp)
  | cons a l ih =>
    exact contains_times (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem contains_maxAll {α : Type} (l : List α) (B : α → Bounds) (f : α → ℝ)
    (h : ∀ a ∈ l, Contains (B a) (f a)) (x : ℝ) (hx : 0 ≤ x)
    (hu : ∀ a ∈ l, f a ≤ x) (hl : ∃ a ∈ l, f a = x) : Contains (maxAll (l.map B)) x := by
  have h₁ : 0 ≤ value (maxAll (l.map B)).1 ∧ value (maxAll (l.map B)).1 ≤ x := by
    clear hl
    induction l with
    | nil => simpa [maxAll, exactBound] using hx
    | cons a l ih =>
      have ha := h a (by simp)
      have ht := ih (fun b hb => h b (by simp [hb])) (fun b hb => hu b (by simp [hb]))
      change 0 ≤ value (maximum (B a) (maxAll (l.map B))).1 ∧
        value (maximum (B a) (maxAll (l.map B))).1 ≤ x
      simp only [maximum, Fraction.value_max]
      exact ⟨ha.1.trans (le_max_left _ _), max_le (ha.2.1.trans (hu a (by simp))) ht.2⟩
  have h₂ (a : α) (ha : a ∈ l) : f a ≤ value (maxAll (l.map B)).2 := by
    clear hl h₁
    induction l with
    | nil => exact False.elim (List.not_mem_nil ha)
    | cons b l ih =>
      change f a ≤ value (maximum (B b) (maxAll (l.map B))).2
      simp only [maximum, Fraction.value_max]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (h a (by simp)).2.2.trans (le_max_left _ _)
      · exact (ih (fun c hc => h c (by simp [hc])) (fun c hc => hu c (by simp [hc])) ha).trans
          (le_max_right _ _)
  obtain ⟨a, ha, rfl⟩ := hl
  exact ⟨h₁.1, h₁.2, h₂ a ha⟩

/-- Rational enclosure for each coordinate of a table name. -/
def point (q : ℕ → ℕ) (j m : ℕ) : Bounds :=
  let v := Fraction.unpack (q (BoxSearch.reindex j m))
  (Fraction.maxQ Fraction.zero (Fraction.sub v (Fraction.err m)),
    Fraction.minQ Fraction.one (Fraction.add v (Fraction.err m)))

theorem point_sound {G : Game} {q : ℕ → ℕ} {x : Profile G} (hq : NamesProfile G q x)
    (i : G.Player) (h : G.History) (a : G.Act i) (m : ℕ) :
    Contains (point q (canonIdx i h a) m) ((x i).prob h a) := by
  have hcube := table_cube x (canonIdx i h a)
  rw [table_canon] at hcube
  have hb := abs_le.mp (hq i h a m)
  simp only [point, BoxSearch.reindex_canon, Contains, Fraction.value_max, Fraction.value_min,
    Fraction.value_zero, Fraction.value_one, Fraction.value_sub, Fraction.value_add,
    Fraction.value_unpack, Fraction.value_err]
  exact ⟨le_max_left _ _, max_le hcube.1 (by linarith [hb.2]),
    le_min hcube.2 (by linarith [hb.1])⟩

theorem point_width {G : Game} (q : ℕ → ℕ)
    (i : G.Player) (h : G.History) (a : G.Act i) (m : ℕ) :
    value (point q (canonIdx i h a) m).2 - value (point q (canonIdx i h a) m).1 ≤
      2 * (1 / 2 : ℝ)^m := by
  simp only [point, Fraction.value_max, Fraction.value_min, Fraction.value_zero,
    Fraction.value_one, Fraction.value_sub, Fraction.value_add, Fraction.value_err]
  linarith [min_le_right (1 : ℝ)
    (value (Fraction.unpack (q (BoxSearch.reindex (canonIdx i h a) m))) + (1 / 2 : ℝ)^m),
    le_max_right (0 : ℝ)
      (value (Fraction.unpack (q (BoxSearch.reindex (canonIdx i h a) m))) - (1 / 2 : ℝ)^m)]

/-- Encode a rational without reducing its numerator and denominator again. -/
def ofRat (r : ℚ) : Q := (r.num.toNat, (-r.num).toNat, r.den - 1)

@[simp] theorem value_ofRat (r : ℚ) : value (ofRat r) = (r : ℝ) := by
  have h : r.den - 1 + 1 = r.den := by have := r.den_pos; omega
  have hn : (r.num.toNat : ℝ) - ((-r.num).toNat : ℝ) = (r.num : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg r.num
  rw [value, Fraction.den]
  change ((r.num.toNat : ℝ) - ((-r.num).toNat : ℝ)) / ((r.den - 1 + 1 : ℕ) : ℝ) = _
  rw [hn, h]
  exact (Rat.cast_def r).symm

noncomputable def finiteSum {α : Type} (s : Finset α) (B : α → Bounds) : Bounds :=
  sum (s.toList.map B)

noncomputable def finiteProd {α : Type} (s : Finset α) (B : α → Bounds) : Bounds :=
  prod (s.toList.map B)

theorem contains_finSum {α : Type} (s : Finset α) (B : α → Bounds) (f : α → ℝ)
    (h : ∀ a ∈ s, Contains (B a) (f a)) : Contains (finiteSum s B) (∑ a ∈ s, f a) := by
  classical
  simpa only [finiteSum, Finset.sum_map_toList] using
    contains_sum s.toList B f (fun a ha => h a (Finset.mem_toList.mp ha))

theorem contains_finProd {α : Type} (s : Finset α) (B : α → Bounds) (f : α → ℝ)
    (h : ∀ a ∈ s, Contains (B a) (f a)) : Contains (finiteProd s B) (∏ a ∈ s, f a) := by
  classical
  simpa only [finiteProd, Finset.prod_map_toList] using
    contains_prod s.toList B f (fun a ha => h a (Finset.mem_toList.mp ha))

variable {G : Game}

def CoordinatesSound (C : ℕ → Bounds) (x : Profile G) : Prop :=
  ∀ (i : G.Player) (h : G.History) (a : G.Act i),
    Contains (C (canonIdx i h a)) ((x i).prob h a)

noncomputable def tree (C : ℕ → Bounds) {i : G.Player} (b : G.OppAction i) :
    DTree G i → Bounds
  | .leaf b' => by classical exact exactBound (if b = b' then Fraction.one else Fraction.zero)
  | .coin q _ lo hi =>
    plus (times (exactBound (ofRat (1 - q))) (tree C b lo))
      (times (exactBound (ofRat q)) (tree C b hi))
  | .sample j g kids =>
    finiteSum Finset.univ (fun a => times (C (canonIdx j g a)) (tree C b (kids a)))

theorem tree_sound {C : ℕ → Bounds} {x : Profile G} (hC : CoordinatesSound C x)
    {i : G.Player} (b : G.OppAction i) (T : DTree G i) :
    Contains (tree C b T) (T.eval x b) := by
  classical
  induction T with
  | leaf a =>
    by_cases h : b = a
    · simpa only [tree, DTree.eval, h, ite_true, Fraction.value_one] using
        contains_exact (a := Fraction.one) (by simp)
    · simpa only [tree, DTree.eval, h, ite_false, Fraction.value_zero] using
        contains_exact (a := Fraction.zero) (by simp)
  | coin q hq lo hi hlo hhi =>
    unfold tree DTree.eval
    have hl : 0 ≤ value (ofRat (1 - q)) := by
      rw [value_ofRat]
      exact_mod_cast sub_nonneg.mpr hq.2
    have hu : 0 ≤ value (ofRat q) := by
      rw [value_ofRat]
      exact_mod_cast hq.1
    simpa only [value_ofRat, Rat.cast_sub, Rat.cast_one] using
      contains_plus (contains_times (contains_exact hl) hlo) (contains_times (contains_exact hu) hhi)
  | sample j g kids ih =>
    unfold tree DTree.eval
    apply contains_finSum
    intro a _
    exact contains_times (hC j g a) (ih a)

noncomputable def kernel {I : Instance} (C : ℕ → Bounds) (i : I.G.Player) :
    ℕ → I.G.History → I.G.OppAction i → Bounds
  | 0, h, b => finiteProd Finset.univ fun j => C (canonIdx j.1 h (b j))
  | 1, _, _ => exactBound (Fraction.inv (Fraction.nat (Fintype.card (I.G.OppAction i))))
  | n + 2, h, b => tree C b (I.tree i n h)

theorem kernel_sound {I : Instance} {C : ℕ → Bounds} {x : Profile I.G}
    (hC : CoordinatesSound C x) (i : I.G.Player) (t : ℕ) (h : I.G.History)
    (b : I.G.OppAction i) : Contains (kernel C i t h b) (I.kernel x i t h b) := by
  cases t with
  | zero =>
    apply contains_finProd
    intro j _
    exact hC j.1 h (b j)
  | succ t =>
    cases t with
    | zero =>
      have hw : 0 ≤ value (Fraction.inv (Fraction.nat (Fintype.card (I.G.OppAction i)))) := by
        simp only [Fraction.value_inv, Fraction.value_nat]
        positivity
      simpa only [kernel, Instance.kernel, Fraction.value_inv, Fraction.value_nat] using contains_exact hw
    | succ t => exact tree_sound hC b (I.tree i t h)

noncomputable def lik {I : Instance} (C : ℕ → Bounds) (i : I.G.Player) (t : ℕ) (h : I.G.History) :
    Bounds :=
  finiteProd Finset.univ fun s : Fin h.length => kernel C i t (h.take s) (I.G.opp i (h.get s))

theorem lik_sound {I : Instance} {C : ℕ → Bounds} {x : Profile I.G} (hC : CoordinatesSound C x)
    (i : I.G.Player) (t : ℕ) (h : I.G.History) : Contains (lik C i t h) (I.lik x i t h) := by
  apply contains_finProd
  intro s _
  exact kernel_sound hC i t (h.take s) (I.G.opp i (h.get s))

noncomputable def evidence {I : Instance} (C : ℕ → Bounds) (i : I.G.Player) (m : ℕ)
    (h : I.G.History) : Bounds :=
  widen (finiteSum (Finset.range (I.tailMod i m)) fun t =>
    times (exactBound (ofRat (I.w i t))) (lik C i t h)) (Fraction.err m)

theorem evidence_sound {I : Instance} {C : ℕ → Bounds} {x : Profile I.G}
    (hv : I.Valid) (hC : CoordinatesSound C x) (i : I.G.Player) (m : ℕ) (h : I.G.History) :
    Contains (evidence C i m h) (I.Z x i h) := by
  obtain ⟨hl, hu, _⟩ := P4.Continuity.type_truncation_avail I hv x i h m
  unfold evidence
  refine contains_widen (contains_finSum _ _ (fun t => (I.w i t : ℝ) * I.lik x i t h) ?_) hl
    (by simpa only [Fraction.value_err] using hu)
  intro t _
  have hw : 0 ≤ value (ofRat (I.w i t)) := by
    rw [value_ofRat]
    exact_mod_cast hv.w_nonneg i t
  simpa only [value_ofRat] using contains_times (contains_exact hw) (lik_sound hC i t h)

open P4.Existence.Proof (actionValue actions_nonempty)

noncomputable def evidenceFloor (I : Instance) (i : I.G.Player) (h : I.G.History) : Q :=
  ofRat ((1 / 16 : ℚ) * ((Fintype.card (I.G.OppAction i) : ℚ)⁻¹) ^ h.length)

theorem evidenceFloor_le {I : Instance} (hv : I.Valid) (x : Profile I.G)
    (i : I.G.Player) (h : I.G.History) : value (evidenceFloor I i h) ≤ I.Z x i h := by
  simpa only [evidenceFloor, value_ofRat, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    P4.BayesSpine.main_result.1 I hv x i h

theorem evidenceFloor_pos (I : Instance) (i : I.G.Player) (h : I.G.History) :
    0 < value (evidenceFloor I i h) := by
  have hn : 0 < (Fintype.card (I.G.OppAction i) : ℝ) := by positivity
  simp only [evidenceFloor, value_ofRat, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact mul_pos (by norm_num) (pow_pos (inv_pos.mpr hn) _)

/-- Multiply the Bellman recursion by evidence. The chain rule cancels the predictive
denominator at every step, so the final enclosure makes only one division. -/
noncomputable def action {I : Instance} (C : ℕ → Bounds) (i : I.G.Player) (m : ℕ)
    (h : I.G.History) (F : I.G.History → Bounds) (a : I.G.Act i) : Bounds :=
  finiteSum Finset.univ fun b =>
    let j := I.G.join i a b
    let g := h ++ [j]
    plus (times (exactBound (ofRat ((1 - I.G.δ) * I.G.u i j))) (evidence C i m g))
      (times (exactBound (ofRat I.G.δ)) (F g))

theorem action_sound {I : Instance} {C : ℕ → Bounds} {x : Profile I.G} (hv : I.Valid)
    (hC : CoordinatesSound C x) (i : I.G.Player) (m : ℕ) (h : I.G.History)
    (F : I.G.History → Bounds) (f : I.G.History → ℝ)
    (hf : ∀ g, Contains (F g) (I.Z x i g * f g)) (a : I.G.Act i) :
    Contains (action C i m h F a) (I.Z x i h * actionValue x i h f a) := by
  unfold action actionValue
  rw [Finset.mul_sum]
  apply contains_finSum
  intro b _
  dsimp only
  let j := I.G.join i a b
  let g := h ++ [j]
  have hr : 0 ≤ value (ofRat ((1 - I.G.δ) * I.G.u i j)) :=
    Rat.cast_nonneg.mpr (mul_nonneg (sub_nonneg.mpr I.G.δ_lt_one.le) (I.G.u_nonneg i j)) |>.trans_eq
      (value_ofRat _).symm
  have hd : 0 ≤ value (ofRat I.G.δ) := (Rat.cast_nonneg.mpr I.G.δ_nonneg).trans_eq (value_ofRat _).symm
  have hz : I.Z x i g = I.Z x i h * I.pred x i h b :=
    P4.BayesSpine.main_result.2.2.2.2 I hv x i h a b
  have hEq : value (ofRat ((1 - I.G.δ) * I.G.u i j)) * I.Z x i g +
      value (ofRat I.G.δ) * (I.Z x i g * f g) =
      I.Z x i h * (I.pred x i h b *
        ((1 - (I.G.δ : ℝ)) * (I.G.u i j : ℝ) + (I.G.δ : ℝ) * f g)) := by
    rw [hz]
    push_cast [value_ofRat]
    ring
  exact hEq ▸ contains_plus (contains_times (contains_exact hr) (evidence_sound hv hC i m g))
    (contains_times (contains_exact hd) (hf g))

noncomputable def ownScaled {I : Instance} (C : ℕ → Bounds) (i : I.G.Player) (m : ℕ) :
    ℕ → I.G.History → Bounds
  | 0, _ => exactBound Fraction.zero
  | n + 1, h => finiteSum Finset.univ fun a =>
      times (C (canonIdx i h a)) (action C i m h (ownScaled C i m n) a)

noncomputable def optScaled {I : Instance} (C : ℕ → Bounds) (i : I.G.Player) (m : ℕ) :
    ℕ → I.G.History → Bounds
  | 0, _ => exactBound Fraction.zero
  | n + 1, h => maxAll ((Finset.univ : Finset (I.G.Act i)).toList.map
      (action C i m h (optScaled C i m n)))

theorem ownScaled_sound {I : Instance} {C : ℕ → Bounds} {x : Profile I.G} (hv : I.Valid)
    (hC : CoordinatesSound C x) (i : I.G.Player) (m n : ℕ) (h : I.G.History) :
    Contains (ownScaled C i m n h) (I.Z x i h * I.VN x i (x i) n h) := by
  induction n generalizing h with
  | zero =>
    simpa only [ownScaled, Instance.VN, mul_zero, Fraction.value_zero] using
      contains_exact (a := Fraction.zero) (by simp)
  | succ n ih =>
    change Contains (ownScaled C i m (n + 1) h)
      (I.Z x i h * ∑ a, (x i).prob h a * actionValue x i h (I.VN x i (x i) n) a)
    rw [Finset.mul_sum]
    apply contains_finSum
    intro a _
    rw [mul_left_comm (I.Z x i h)]
    exact contains_times (hC i h a) (action_sound hv hC i m h _ _ ih a)

theorem optScaled_sound {I : Instance} {C : ℕ → Bounds} {x : Profile I.G} (hv : I.Valid)
    (hC : CoordinatesSound C x) (i : I.G.Player) (m n : ℕ) (h : I.G.History) :
    Contains (optScaled C i m n h) (I.Z x i h * optimal x i n h) := by
  induction n generalizing h with
  | zero =>
    simpa only [optScaled, optimal, mul_zero, Fraction.value_zero] using
      contains_exact (a := Fraction.zero) (by simp)
  | succ n ih =>
    let F := actionValue x i h (optimal x i n)
    have hZ := (evidenceFloor_pos I i h).le.trans (evidenceFloor_le hv x i h)
    have ha (a : I.G.Act i) := action_sound hv hC i m h _ _ ih a
    obtain ⟨a, haMem, haOpt⟩ := Finset.exists_mem_eq_sup' (actions_nonempty i) F
    have haOpt' : optimal x i (n + 1) h = F a := haOpt
    have hx : 0 ≤ I.Z x i h * optimal x i (n + 1) h := by
      rw [haOpt']
      exact (ha a).1.trans (ha a).2.1
    unfold optScaled
    refine contains_maxAll _ _ (fun b => I.Z x i h * F b) (fun b _ => ha b) _ hx ?_ ?_
    · intro b hb
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' F (Finset.mem_toList.mp hb)) hZ
    · exact ⟨a, Finset.mem_toList.mpr haMem, by rw [haOpt']⟩

noncomputable def own {I : Instance} (C : ℕ → Bounds) (i : I.G.Player) (m n : ℕ)
    (h : I.G.History) : Bounds :=
  ratio (ownScaled C i m n h) (evidence C i m h) (evidenceFloor I i h)

noncomputable def opt {I : Instance} (C : ℕ → Bounds) (i : I.G.Player) (m n : ℕ)
    (h : I.G.History) : Bounds :=
  ratio (optScaled C i m n h) (evidence C i m h) (evidenceFloor I i h)

theorem own_sound {I : Instance} {C : ℕ → Bounds} {x : Profile I.G} (hv : I.Valid)
    (hC : CoordinatesSound C x) (i : I.G.Player) (m n : ℕ) (h : I.G.History) :
    Contains (own C i m n h) (I.VN x i (x i) n h) := by
  have hf := evidenceFloor_pos I i h
  have hz := evidenceFloor_le hv x i h
  have hh := contains_ratio (ownScaled_sound hv hC i m n h) (evidence_sound hv hC i m h) hf hz
  simpa only [own, mul_comm (I.Z x i h), mul_div_cancel_right₀ _ (hf.trans_le hz).ne'] using hh

theorem opt_sound {I : Instance} {C : ℕ → Bounds} {x : Profile I.G} (hv : I.Valid)
    (hC : CoordinatesSound C x) (i : I.G.Player) (m n : ℕ) (h : I.G.History) :
    Contains (opt C i m n h) (optimal x i n h) := by
  have hf := evidenceFloor_pos I i h
  have hz := evidenceFloor_le hv x i h
  have hh := contains_ratio (optScaled_sound hv hC i m n h) (evidence_sound hv hC i m h) hf hz
  simpa only [opt, mul_comm (I.Z x i h), mul_div_cancel_right₀ _ (hf.trans_le hz).ne'] using hh

open Filter Topology

def Approaches {α : Type} (l : Filter α) (B : α → Bounds) (x : ℝ) : Prop :=
  Tendsto (fun u => value (B u).1) l (𝓝 x) ∧ Tendsto (fun u => value (B u).2) l (𝓝 x)

variable {α : Type} {L : Filter α}

theorem tends_exact (a : Q) : Approaches L (fun _ => exactBound a) (value a) :=
  ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem tends_plus {A B : α → Bounds} {a b : ℝ}
    (hA : Approaches L A a) (hB : Approaches L B b) :
    Approaches L (fun u => plus (A u) (B u)) (a + b) := by
  exact ⟨by simpa only [plus, Fraction.value_add] using hA.1.add hB.1,
    by simpa only [plus, Fraction.value_add] using hA.2.add hB.2⟩

theorem tends_times {A B : α → Bounds} {a b : ℝ}
    (hA : Approaches L A a) (hB : Approaches L B b) :
    Approaches L (fun u => times (A u) (B u)) (a * b) := by
  exact ⟨by simpa only [times, Fraction.value_mul] using hA.1.mul hB.1,
    by simpa only [times, Fraction.value_mul] using hA.2.mul hB.2⟩

theorem tends_max {A B : α → Bounds} {a b : ℝ}
    (hA : Approaches L A a) (hB : Approaches L B b) :
    Approaches L (fun u => maximum (A u) (B u)) (max a b) := by
  exact ⟨by simpa only [maximum, Fraction.value_max] using hA.1.max hB.1,
    by simpa only [maximum, Fraction.value_max] using hA.2.max hB.2⟩

theorem tends_ratio {A B : α → Bounds} {a b : ℝ} {floor : Q}
    (hA : Approaches L A a) (hB : Approaches L B b) (h₀ : 0 < value floor)
    (hb : value floor ≤ b) : Approaches L (fun u => ratio (A u) (B u) floor) (a / b) := by
  have hb₀ : b ≠ 0 := (h₀.trans_le hb).ne'
  obtain ⟨hl, hh⟩ := hB
  have hl' : Tendsto (fun u => max (value floor) (value (B u).1)) L (𝓝 b) := by
    simpa only [max_eq_right hb] using (tendsto_const_nhds (x := value floor)).max hl
  have hh' : Tendsto (fun u => max (value floor) (value (B u).2)) L (𝓝 b) := by
    simpa only [max_eq_right hb] using (tendsto_const_nhds (x := value floor)).max hh
  simp only [Approaches, ratio, Fraction.value_mul, Fraction.value_inv,
    Fraction.value_max, ← div_eq_mul_inv]
  exact ⟨hA.1.div hh' hb₀, hA.2.div hl' hb₀⟩

theorem tends_sum {β : Type} (l : List β) (B : α → β → Bounds) (f : β → ℝ)
    (h : ∀ a ∈ l, Approaches L (fun u => B u a) (f a)) :
    Approaches L (fun u => sum (l.map (B u))) (l.map f).sum := by
  induction l with
  | nil => simpa [sum] using (tends_exact (L := L) Fraction.zero)
  | cons a l ih =>
    exact tends_plus (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem tends_prod {β : Type} (l : List β) (B : α → β → Bounds) (f : β → ℝ)
    (h : ∀ a ∈ l, Approaches L (fun u => B u a) (f a)) :
    Approaches L (fun u => prod (l.map (B u))) (l.map f).prod := by
  induction l with
  | nil => simpa [prod] using (tends_exact (L := L) Fraction.one)
  | cons a l ih =>
    exact tends_times (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem tends_maxAll {β : Type} (l : List β) (B : α → β → Bounds) (f : β → ℝ)
    (h : ∀ a ∈ l, Approaches L (fun u => B u a) (f a)) :
    Approaches L (fun u => maxAll (l.map (B u))) (l.foldr (fun a z => max (f a) z) 0) := by
  induction l with
  | nil => simpa [maxAll] using (tends_exact (L := L) Fraction.zero)
  | cons a l ih =>
    exact tends_max (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem maxAll_limit_eq {β : Type} (l : List β) (f : β → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hub : ∀ a ∈ l, f a ≤ v) (hlb : ∃ a ∈ l, f a = v) :
    l.foldr (fun a z => max (f a) z) 0 = v := by
  apply le_antisymm
  · clear hlb
    induction l with
    | nil => exact hv
    | cons a l ih => exact max_le (hub a (by simp)) (ih (fun b hb => hub b (by simp [hb])))
  · clear hub
    obtain ⟨a, ha, rfl⟩ := hlb
    clear hv
    induction l with
    | nil => exact (List.not_mem_nil ha).elim
    | cons b l ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_max_left _ _
      · exact (ih ha).trans (le_max_right _ _)

theorem tends_finSum {β : Type} (s : Finset β) (B : α → β → Bounds) (f : β → ℝ)
    (h : ∀ a ∈ s, Approaches L (fun u => B u a) (f a)) :
    Approaches L (fun u => finiteSum s (B u)) (∑ a ∈ s, f a) := by
  classical
  simpa only [finiteSum, Finset.sum_map_toList] using
    tends_sum s.toList B f (fun a ha => h a (Finset.mem_toList.mp ha))

theorem tends_finProd {β : Type} (s : Finset β) (B : α → β → Bounds) (f : β → ℝ)
    (h : ∀ a ∈ s, Approaches L (fun u => B u a) (f a)) :
    Approaches L (fun u => finiteProd s (B u)) (∏ a ∈ s, f a) := by
  classical
  simpa only [finiteProd, Finset.prod_map_toList] using
    tends_prod s.toList B f (fun a ha => h a (Finset.mem_toList.mp ha))

def CoordinatesConverge (L : Filter α) (C : α → ℕ → Bounds) (x : Profile G) : Prop :=
  ∀ (i : G.Player) (h : G.History) (a : G.Act i),
    Approaches L (fun u => C u (canonIdx i h a)) ((x i).prob h a)

theorem tree_tends {C : α → ℕ → Bounds} {x : Profile G} (hC : CoordinatesConverge L C x)
    {i : G.Player} (b : G.OppAction i) (T : DTree G i) :
    Approaches L (fun u => tree (C u) b T) (T.eval x b) := by
  classical
  induction T with
  | leaf a =>
    by_cases h : b = a
    · simpa only [tree, DTree.eval, h, ite_true, Fraction.value_one] using
        (tends_exact (L := L) Fraction.one)
    · simpa only [tree, DTree.eval, h, ite_false, Fraction.value_zero] using
        (tends_exact (L := L) Fraction.zero)
  | coin q _ lo hi hlo hhi =>
    simp only [tree, DTree.eval]
    simpa only [value_ofRat, Rat.cast_sub, Rat.cast_one] using
      tends_plus (tends_times (tends_exact (ofRat (1 - q))) hlo)
        (tends_times (tends_exact (ofRat q)) hhi)
  | sample j g kids ih =>
    simp only [tree, DTree.eval]
    exact tends_finSum _ _ _ (fun a _ => tends_times (hC j g a) (ih a))

theorem kernel_tends {I : Instance} {C : α → ℕ → Bounds} {x : Profile I.G}
    (hC : CoordinatesConverge L C x) (i : I.G.Player) (t : ℕ) (h : I.G.History)
    (b : I.G.OppAction i) : Approaches L (fun u => kernel (C u) i t h b) (I.kernel x i t h b) := by
  cases t with
  | zero => exact tends_finProd _ _ _ (fun j _ => hC j.1 h (b j))
  | succ t =>
    cases t with
    | zero =>
      simpa only [kernel, Instance.kernel, Fraction.value_inv, Fraction.value_nat] using
        (tends_exact (L := L) (Fraction.inv (Fraction.nat (Fintype.card (I.G.OppAction i)))))
    | succ t => exact tree_tends hC b (I.tree i t h)

theorem lik_tends {I : Instance} {C : α → ℕ → Bounds} {x : Profile I.G}
    (hC : CoordinatesConverge L C x) (i : I.G.Player) (t : ℕ) (h : I.G.History) :
    Approaches L (fun u => lik (C u) i t h) (I.lik x i t h) :=
  tends_finProd _ _ _ (fun s _ => kernel_tends hC i t (h.take s) (I.G.opp i (h.get s)))

/-- Limits use the type precision outside the coordinate precision. For each fixed
type cutoff the finite computations therefore need only pointwise coordinate convergence. -/
def refinement : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

theorem refinement_tendsto {f : ℕ × ℕ → ℝ} {g : ℕ → ℝ} {x : ℝ}
    (h₁ : ∀ m, Tendsto (fun k => f (m, k)) atTop (𝓝 (g m)))
    (h₂ : Tendsto g atTop (𝓝 x)) : Tendsto f refinement (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply Filter.eventually_curry_iff.mpr
  filter_upwards [Metric.tendsto_nhds.mp h₂ (ε / 2) (half_pos hε)] with m hm
  filter_upwards [Metric.tendsto_nhds.mp (h₁ m) (ε / 2) (half_pos hε)] with k hk
  linarith [dist_triangle (f (m, k)) (g m) x]

theorem coordinate_refinement {I : Instance} {C : ℕ → ℕ → Bounds} {x : Profile I.G}
    (hC : CoordinatesConverge atTop C x) :
    CoordinatesConverge refinement (fun v => C v.2) x := by
  intro i h a
  exact ⟨refinement_tendsto (fun _ => (hC i h a).1) tendsto_const_nhds,
    refinement_tendsto (fun _ => (hC i h a).2) tendsto_const_nhds⟩

theorem evidence_tends {I : Instance} {C : ℕ → ℕ → Bounds} {x : Profile I.G}
    (hv : I.Valid) (hC : CoordinatesConverge atTop C x) (i : I.G.Player) (h : I.G.History) :
    Approaches refinement (fun v => evidence (C v.2) i v.1 h) (I.Z x i h) := by
  let z (m : ℕ) := ∑ t ∈ Finset.range (I.tailMod i m), (I.w i t : ℝ) * I.lik x i t h
  let E (m : ℕ) (k : ℕ) := finiteSum (Finset.range (I.tailMod i m)) fun t =>
    times (exactBound (ofRat (I.w i t))) (lik (C k) i t h)
  have hE (m : ℕ) : Approaches atTop (E m) (z m) := by
    refine tends_finSum _ _ _ (fun t _ => ?_)
    simpa only [value_ofRat] using tends_times (tends_exact (ofRat (I.w i t))) (lik_tends hC i t h)
  have htail (m : ℕ) :
      0 ≤ I.Z x i h - z m ∧ I.Z x i h - z m ≤ (1 / 2 : ℝ)^m :=
    let ht := P4.Continuity.type_truncation_avail I hv x i h m
    ⟨ht.1, ht.2.1⟩
  have hs : Tendsto (fun m : ℕ => (1 / 2 : ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : Tendsto z atTop (𝓝 (I.Z x i h)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hs ε hε] with m hm
    rw [Real.dist_eq, abs_of_nonpos (by linarith [(htail m).1]), neg_sub]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
    exact (htail m).2.trans_lt hm
  constructor
  · exact refinement_tendsto (fun m => (hE m).1) hz
  · apply refinement_tendsto (g := fun m => z m + (1 / 2 : ℝ)^m)
    · intro m
      simpa only [evidence, widen, E, Fraction.value_add, Fraction.value_err] using
        (hE m).2.add tendsto_const_nhds
    · simpa only [add_zero] using hz.add hs

theorem action_tends {I : Instance} {C : ℕ → ℕ → Bounds} {x : Profile I.G} (hv : I.Valid)
    (hC : CoordinatesConverge atTop C x) (i : I.G.Player) (h : I.G.History)
    (F : ℕ × ℕ → I.G.History → Bounds) (f : I.G.History → ℝ)
    (hf : ∀ g, Approaches refinement (fun v => F v g) (I.Z x i g * f g)) (a : I.G.Act i) :
    Approaches refinement (fun v => action (C v.2) i v.1 h (F v) a)
      (I.Z x i h * actionValue x i h f a) := by
  unfold action actionValue
  rw [Finset.mul_sum]
  apply tends_finSum
  intro b _
  dsimp only
  let j := I.G.join i a b
  let g := h ++ [j]
  have hz : I.Z x i g = I.Z x i h * I.pred x i h b :=
    P4.BayesSpine.main_result.2.2.2.2 I hv x i h a b
  have he : value (ofRat ((1 - I.G.δ) * I.G.u i j)) * I.Z x i g +
      value (ofRat I.G.δ) * (I.Z x i g * f g) =
      I.Z x i h * (I.pred x i h b *
        ((1 - (I.G.δ : ℝ)) * (I.G.u i j : ℝ) + (I.G.δ : ℝ) * f g)) := by
    rw [hz]
    push_cast [value_ofRat]
    ring
  exact he ▸ tends_plus (tends_times (tends_exact _) (evidence_tends hv hC i g))
    (tends_times (tends_exact _) (hf g))

theorem ownScaled_tends {I : Instance} {C : ℕ → ℕ → Bounds} {x : Profile I.G} (hv : I.Valid)
    (hC : CoordinatesConverge atTop C x) (i : I.G.Player) (n : ℕ) (h : I.G.History) :
    Approaches refinement (fun v => ownScaled (C v.2) i v.1 n h) (I.Z x i h * I.VN x i (x i) n h) := by
  induction n generalizing h with
  | zero =>
    simpa only [ownScaled, Instance.VN, mul_zero, Fraction.value_zero] using
      (tends_exact (L := refinement) Fraction.zero)
  | succ n ih =>
    change Approaches refinement (fun v => ownScaled (C v.2) i v.1 (n + 1) h)
      (I.Z x i h * ∑ a, (x i).prob h a * actionValue x i h (I.VN x i (x i) n) a)
    rw [Finset.mul_sum]
    apply tends_finSum
    intro a _
    rw [mul_left_comm (I.Z x i h)]
    exact tends_times (coordinate_refinement hC i h a) (action_tends hv hC i h _ _ ih a)

theorem optScaled_tends {I : Instance} {C : ℕ → ℕ → Bounds} {x : Profile I.G} (hv : I.Valid)
    (hC : CoordinatesConverge atTop C x) (hS : CoordinatesSound (C 0) x)
    (i : I.G.Player) (n : ℕ) (h : I.G.History) :
    Approaches refinement (fun v => optScaled (C v.2) i v.1 n h) (I.Z x i h * optimal x i n h) := by
  induction n generalizing h with
  | zero =>
    simpa only [optScaled, optimal, mul_zero, Fraction.value_zero] using
      (tends_exact (L := refinement) Fraction.zero)
  | succ n ih =>
    let F := actionValue x i h (optimal x i n)
    let l := (Finset.univ : Finset (I.G.Act i)).toList
    let f := fun a => I.Z x i h * F a
    have hZ := (evidenceFloor_pos I i h).le.trans (evidenceFloor_le hv x i h)
    obtain ⟨a, haMem, haOpt⟩ := Finset.exists_mem_eq_sup' (actions_nonempty i) F
    have haOpt' : optimal x i (n + 1) h = F a := haOpt
    have hc := optScaled_sound hv hS i 0 (n + 1) h
    have hx : 0 ≤ I.Z x i h * optimal x i (n + 1) h := hc.1.trans hc.2.1
    have he : l.foldr (fun a z => max (f a) z) 0 = I.Z x i h * optimal x i (n + 1) h :=
      maxAll_limit_eq l f hx
        (fun b hb => mul_le_mul_of_nonneg_left (Finset.le_sup' F (Finset.mem_toList.mp hb)) hZ)
        ⟨a, Finset.mem_toList.mpr haMem, by rw [haOpt']⟩
    let B (v : ℕ × ℕ) (b : I.G.Act i) :=
      action (C v.2) i v.1 h (optScaled (C v.2) i v.1 n) b
    have hB (b : I.G.Act i) : Approaches refinement (fun v => B v b) (f b) :=
      action_tends hv hC i h _ _ ih b
    have hh := tends_maxAll l B f (fun b _ => hB b)
    rw [he] at hh
    exact hh

theorem own_tends {I : Instance} {C : ℕ → ℕ → Bounds} {x : Profile I.G} (hv : I.Valid)
    (hC : CoordinatesConverge atTop C x) (i : I.G.Player) (n : ℕ) (h : I.G.History) :
    Approaches refinement (fun v => own (C v.2) i v.1 n h) (I.VN x i (x i) n h) := by
  have hf := evidenceFloor_pos I i h
  have hz := evidenceFloor_le hv x i h
  have hh := tends_ratio (ownScaled_tends hv hC i n h) (evidence_tends hv hC i h) hf hz
  simpa only [own, mul_comm (I.Z x i h), mul_div_cancel_right₀ _ (hf.trans_le hz).ne'] using hh

theorem opt_tends {I : Instance} {C : ℕ → ℕ → Bounds} {x : Profile I.G} (hv : I.Valid)
    (hC : CoordinatesConverge atTop C x) (hS : CoordinatesSound (C 0) x)
    (i : I.G.Player) (n : ℕ) (h : I.G.History) :
    Approaches refinement (fun v => opt (C v.2) i v.1 n h) (optimal x i n h) := by
  have hf := evidenceFloor_pos I i h
  have hz := evidenceFloor_le hv x i h
  have hh := tends_ratio (optScaled_tends hv hC hS i n h) (evidence_tends hv hC i h) hf hz
  simpa only [opt, mul_comm (I.Z x i h), mul_div_cancel_right₀ _ (hf.trans_le hz).ne'] using hh

theorem tends_of_width {B : ℕ → Bounds} {x : ℝ} (h : ∀ m, Contains (B m) x)
    (c : ℝ) (hc : 0 ≤ c) (hw : ∀ m, value (B m).2 - value (B m).1 ≤ c * (1 / 2 : ℝ)^m) :
    Approaches atTop B x := by
  have ht := (tendsto_const_nhds (x := c)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  rw [mul_zero] at ht
  have hh (η : ℝ) (hη : 0 < η) : ∀ᶠ m : ℕ in atTop, c * (1 / 2 : ℝ)^m < η := by
    filter_upwards [Metric.tendsto_nhds.mp ht η hη] with m hm
    have hp : 0 ≤ c * (1 / 2 : ℝ)^m := mul_nonneg hc (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hp] at hm
    exact hm
  constructor <;> apply Metric.tendsto_nhds.mpr <;> intro η hη <;>
    filter_upwards [hh η hη] with m hm
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (h m).2.1)]
    linarith [hw m, (h m).2.2]
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h m).2.2)]
    linarith [hw m, (h m).2.1]

theorem point_tends {G : Game} {q : ℕ → ℕ} {x : Profile G} (hq : NamesProfile G q x) :
    CoordinatesConverge atTop (fun m j => point q j m) x := by
  intro i h a
  exact tends_of_width (point_sound hq i h a) 2 (by norm_num) (point_width q i h a)

def full : Bounds := (Fraction.zero, Fraction.one)

def clip (a : Bounds) : Bounds :=
  (Fraction.maxQ Fraction.zero a.1, Fraction.minQ Fraction.one a.2)

theorem clip_sound {a : Bounds} {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1)
    (h' : value a.1 ≤ x ∧ x ≤ value a.2) : Contains (clip a) x := by
  simp only [clip, Contains, Fraction.value_max, Fraction.value_min,
    Fraction.value_zero, Fraction.value_one]
  exact ⟨le_max_left _ _, max_le h.1 h'.1, le_min h.2 h'.2⟩

def box (c j : ℕ) : Bounds :=
  match (listOf c).find? (fun e => nth e 0 == j) with
  | none => full
  | some e => clip (Fraction.unpack (nth e 1), Fraction.unpack (nth e 2))

theorem box_sound {G : Game} {x : Profile G} {c : ℕ} (h : profTable G x ∈ hcOpen c) :
    CoordinatesSound (box c) x := by
  intro i g a
  let j := canonIdx i g a
  have hc := table_cube x j
  change Contains (box c j) ((x i).prob g a)
  rw [← table_canon x i g a]
  unfold box
  split
  · simpa only [full, Contains, Fraction.value_zero, Fraction.value_one, j, table_canon, le_refl, true_and] using hc
  · rename_i e he
    have hm := List.mem_of_find?_eq_some he
    have ht : (nth e 0 == j) = true := List.find?_some (p := fun b => nth b 0 == j) he
    have hj := beq_iff_eq.mp ht
    have hh := h e hm
    rw [hj] at hh
    apply clip_sound hc
    simpa only [Fraction.value_unpack] using And.intro hh.1.le hh.2.le

def canonicalIndex (G : Game) (j : ℕ) : ℕ :=
  let i := G.decodePlayer j.unpair.1
  canonIdx i (G.decodeHist j.unpair.2.unpair.1) (G.decodeAct i j.unpair.2.unpair.2)

theorem canonicalIndex_canon {G : Game} (i : G.Player) (h : G.History) (a : G.Act i) :
    canonicalIndex G (canonIdx i h a) = canonIdx i h a := by
  unfold canonicalIndex canonIdx
  generalize he : (Nat.pair (i : ℕ) (Nat.pair (codeHist h) (a : ℕ))).unpair = w
  rw [Nat.unpair_pair] at he
  subst w
  simp only [Nat.unpair_pair, Game.decodeHist_codeHist]
  rw [decode_player_val G i, decode_act_val G i a]

def around (q : ℕ → ℕ) (j m : ℕ) : Bounds :=
  let v := Fraction.unpack (q (BoxSearch.reindex j m))
  let radius := Fraction.add (Fraction.err m) (Fraction.err m)
  (Fraction.sub v radius, Fraction.add v radius)

def boxEntry (q : ℕ → ℕ) (m j : ℕ) : ℕ :=
  Encodable.encode [j, Fraction.pack (around q j m).1, Fraction.pack (around q j m).2]

theorem boxEntry_nth (q : ℕ → ℕ) (m j : ℕ) :
    nth (boxEntry q m j) 0 = j ∧
      nth (boxEntry q m j) 1 = Fraction.pack (around q j m).1 ∧
      nth (boxEntry q m j) 2 = Fraction.pack (around q j m).2 := by
  simp [boxEntry, nth, listOf]

def aroundBox (G : Game) (q : ℕ → ℕ) (m : ℕ) : ℕ :=
  Encodable.encode (((List.range (m + 1)).filter fun j => canonicalIndex G j == j).map (boxEntry q m))

theorem list_aroundBox (G : Game) (q : ℕ → ℕ) (m : ℕ) :
    listOf (aroundBox G q m) =
      ((List.range (m + 1)).filter fun j => canonicalIndex G j == j).map (boxEntry q m) := by
  simp [aroundBox, listOf]

theorem aroundBox_canonical (G : Game) (q : ℕ → ℕ) (m : ℕ) :
    CanonicalBox G (aroundBox G q m) := by
  intro e he
  rw [list_aroundBox] at he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have hk := beq_iff_eq.mp (List.mem_filter.mp hj).2
  exact ⟨_, _, _, (boxEntry_nth q m j).1.trans hk.symm⟩

theorem aroundBox_member {G : Game} {q : ℕ → ℕ} {x : Profile G} (hq : NamesProfile G q x)
    (m : ℕ) : profTable G x ∈ hcOpen (aroundBox G q m) := by
  intro e he
  obtain ⟨i, h, a, hi⟩ := aroundBox_canonical G q m e he
  rw [list_aroundBox] at he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  rw [(boxEntry_nth q m j).1] at hi
  rw [(boxEntry_nth q m j).1, (boxEntry_nth q m j).2.1, (boxEntry_nth q m j).2.2, hi,
    table_canon, Fraction.value_pack, Fraction.value_pack]
  simp only [around, BoxSearch.reindex_canon, Fraction.value_sub, Fraction.value_add,
    Fraction.value_err, Fraction.value_unpack]
  have hb := abs_le.mp (hq i h a m)
  have he : 0 < (1 / 2 : ℝ)^m := by positivity
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

theorem box_found {G : Game} (q : ℕ → ℕ) (m : ℕ) (i : G.Player) (h : G.History)
    (a : G.Act i) (hm : canonIdx i h a ≤ m) :
    ∃ e, ((listOf (aroundBox G q m)).find? (fun e => nth e 0 == canonIdx i h a)) = some e ∧
      e = boxEntry q m (canonIdx i h a) := by
  let j := canonIdx i h a
  let l := listOf (aroundBox G q m)
  have hl : l = ((List.range (m + 1)).filter fun k => canonicalIndex G k == k).map (boxEntry q m) := by
    simp [l, aroundBox, listOf]
  have hj : boxEntry q m j ∈ l := by
    rw [hl]
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le hm), beq_iff_eq.mpr (canonicalIndex_canon i h a)⟩, rfl⟩
  have hsome : (l.find? fun e => nth e 0 == j).isSome := by
    rw [List.find?_isSome]
    have hb : (nth (boxEntry q m j) 0 == j) = true := beq_iff_eq.mpr (boxEntry_nth q m j).1
    exact ⟨boxEntry q m j, hj, hb⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
  have hmem := List.mem_of_find?_eq_some he
  rw [hl] at hmem
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmem
  have ht : (nth (boxEntry q m k) 0 == j) = true := List.find?_some (p := fun b => nth b 0 == j) he
  have heq := beq_iff_eq.mp ht
  rw [(boxEntry_nth q m k).1] at heq
  exact ⟨_, he, congrArg (boxEntry q m) heq⟩

theorem aroundBox_tends {G : Game} {q : ℕ → ℕ} {x : Profile G} (hq : NamesProfile G q x) :
    CoordinatesConverge atTop (fun m => box (aroundBox G q m)) x := by
  intro i h a
  let j := canonIdx i h a
  have hv : Approaches atTop (fun m => clip (around q j m)) ((x i).prob h a) := by
    apply tends_of_width (c := 4)
    · intro m
      have hc := table_cube x j
      rw [table_canon] at hc
      have hb := abs_le.mp (hq i h a m)
      refine clip_sound hc ?_
      simp only [around, Fraction.value_add, Fraction.value_sub, Fraction.value_err,
        Fraction.value_unpack, j, BoxSearch.reindex_canon]
      have hp : 0 ≤ (1 / 2 : ℝ)^m := by positivity
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    · norm_num
    · intro m
      let v := value (Fraction.unpack (q (BoxSearch.reindex j m)))
      let e := (1 / 2 : ℝ)^m
      change value (clip (around q j m)).2 - value (clip (around q j m)).1 ≤ _
      simp only [clip, around, Fraction.value_min, Fraction.value_max, Fraction.value_zero,
        Fraction.value_one, Fraction.value_add, Fraction.value_sub, Fraction.value_err]
      linarith [min_le_right (1 : ℝ) (v + (e + e)), le_max_right (0 : ℝ) (v - (e + e))]
  have hl : ∀ᶠ m : ℕ in atTop,
      value (box (aroundBox G q m) j).1 = value (clip (around q j m)).1 ∧
      value (box (aroundBox G q m) j).2 = value (clip (around q j m)).2 := by
    filter_upwards [eventually_ge_atTop j] with m hm
    obtain ⟨e, he, rfl⟩ := box_found q m i h a hm
    change (listOf (aroundBox G q m)).find? (fun e => nth e 0 == j) = some (boxEntry q m j) at he
    simp only [box, he, clip, (boxEntry_nth q m j).2.1, (boxEntry_nth q m j).2.2,
      Fraction.value_max, Fraction.value_min, Fraction.value_unpack, Fraction.value_pack, and_self]
  exact ⟨hv.1.congr' (hl.mono (fun _ hm => hm.1.symm)),
    hv.2.congr' (hl.mono (fun _ hm => hm.2.symm))⟩

theorem exists_refinement {p : ℕ × ℕ → Prop} (hp : ∀ᶠ u in refinement, p u) :
    ∃ m k, p (m, k) := by
  obtain ⟨m, hm⟩ := (Filter.eventually_curry_iff.mp hp).exists
  obtain ⟨k, hk⟩ := hm.exists
  exact ⟨m, k, hk⟩

def certificate (i h b : ℕ) : ℕ := Encodable.encode [i, h, b]

@[simp] theorem nth_certificate (i h b : ℕ) :
    nth (certificate i h b) 0 = i ∧ nth (certificate i h b) 1 = h ∧ nth (certificate i h b) 2 = b := by
  simp [certificate, nth, listOf]

def checkCanonical (G : Game) (b : ℕ) : Bool :=
  (listOf b).all fun e => canonicalIndex G (nth e 0) == nth e 0

theorem checkCanonical_iff (G : Game) (b : ℕ) :
    checkCanonical G b = true ↔ CanonicalBox G b := by
  constructor
  · intro h e he
    have hE := beq_iff_eq.mp (List.all_eq_true.mp h e he)
    exact ⟨_, _, _, hE.symm⟩
  · intro h
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨i, g, a, hE⟩ := h e he
    rw [hE, canonicalIndex_canon, beq_self_eq_true]

theorem empty_canonical (G : Game) : CanonicalBox G SimplexBoxes.empty := by
  intro e he
  have he' : e = 0 := by simpa [SimplexBoxes.empty, listOf] using he
  subst e
  let i : G.Player := G.decodePlayer 0
  let a : G.Act i := G.decodeAct i 0
  refine ⟨i, [], a, ?_⟩
  have hnil : listOf 0 = [] := by simp [listOf]
  simp [canonIdx, nth, hnil, i, a, Game.decodePlayer, Game.decodeAct, codeHist, Nat.pair]

noncomputable def lowerGap {I : Instance} (i : I.G.Player) (h : I.G.History) (N m b : ℕ) : Q :=
  Fraction.sub (Fraction.sub (opt (box b) i m N h).1 (own (box b) i m N h).2)
    (ofRat (I.G.δ ^ N))

noncomputable def enumerate (r : ℕ → ℕ) (k : ℕ) : ℕ :=
  let I := decodeInstance (tailStream r)
  let i := k.unpair.1
  let h := k.unpair.2.unpair.1
  let N := k.unpair.2.unpair.2.unpair.1
  let m := k.unpair.2.unpair.2.unpair.2.unpair.1
  let b := k.unpair.2.unpair.2.unpair.2.unpair.2
  if checkCanonical I.G b = true ∧
      Fraction.less (Fraction.unpack (r 0))
        (lowerGap (I.G.decodePlayer i) (I.G.decodeHist h) N m b) then
    certificate i h b
  else certificate 0 0 SimplexBoxes.empty

theorem enumerate_canonical (r : ℕ → ℕ) (k : ℕ) :
    CanonicalBox (decodeInstance (tailStream r)).G (nth (enumerate r k) 2) := by
  simp only [enumerate]
  split
  · rename_i h
    rw [(nth_certificate _ _ _).2.2]
    exact (checkCanonical_iff _ _).mp h.1
  · rw [(nth_certificate _ _ _).2.2]
    exact empty_canonical _

theorem enumerate_sound (r : ℕ → ℕ) (hr : r ∈ (SolProblemU MAIN).dom)
    (k : ℕ) (x : Profile (decodeInstance (tailStream r)).G)
    (hx : profTable _ x ∈ hcOpen (nth (enumerate r k) 2)) :
    ((epsOf r : ℝ) : EReal) < (decodeInstance (tailStream r)).d x
      ((decodeInstance (tailStream r)).G.decodePlayer (nth (enumerate r k) 0))
      ((decodeInstance (tailStream r)).G.decodeHist (nth (enumerate r k) 1)) := by
  unfold enumerate at hx ⊢
  simp only [] at hx ⊢
  split at hx
  · rename_i h
    rw [ite_eq_left h, (nth_certificate _ _ _).1, (nth_certificate _ _ _).2.1]
    rw [(nth_certificate _ _ _).2.2] at hx
    have hC := box_sound hx
    have hv : (decodeInstance (tailStream r)).Valid := hr.2.2
    let G := (decodeInstance (tailStream r)).G
    let i := G.decodePlayer k.unpair.1
    let g := G.decodeHist k.unpair.2.unpair.1
    let N := k.unpair.2.unpair.2.unpair.1
    let m := k.unpair.2.unpair.2.unpair.2.unpair.1
    have ho := opt_sound hv hC i m N g
    have hw := own_sound hv hC i m N g
    have he := (Fraction.less_iff _ _).mp h.2
    simp only [Fraction.value_unpack, lowerGap, Fraction.value_sub, value_ofRat, Rat.cast_pow] at he
    apply lt_of_lt_of_le _ (finite_gap_bounds hv x _ _ k.unpair.2.unpair.2.unpair.1).1
    rw [EReal.coe_lt_coe_iff]
    exact he.trans_le (sub_le_sub_right (sub_le_sub ho.2.1 hw.2.2) _)
  · rw [(nth_certificate _ _ _).2.2] at hx
    exact (SimplexBoxes.empty_spec _ hx).elim

theorem enumerate_complete (r : ℕ → ℕ) (hr : r ∈ (SolProblemU MAIN).dom)
    (x : Profile (decodeInstance (tailStream r)).G)
    (hx : x ∉ (decodeInstance (tailStream r)).Sol (epsOf r)) :
    ∃ k, profTable _ x ∈ hcOpen (nth (enumerate r k) 2) := by
  let I := decodeInstance (tailStream r)
  have hv : I.Valid := hr.2.2
  change ¬∀ i h, I.d x i h ≤ ((epsOf r : ℝ) : EReal) at hx
  push Not at hx
  obtain ⟨i, h, hg⟩ := hx
  obtain ⟨v, hvEq, _, _⟩ := (P4.Value.main_result.2.1 I hv x i h).1
  rw [hvEq, EReal.coe_lt_coe_iff] at hg
  have hδ : (I.G.δ : ℝ) < 1 := by exact_mod_cast I.G.δ_lt_one
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.mpr hg)) hδ
  have hhi := (finite_gap_bounds hv x i h N).2
  rw [hvEq, EReal.coe_le_coe_iff] at hhi
  have hstrict : (epsOf r : ℝ) < optimal x i N h - I.VN x i (x i) N h - (I.G.δ : ℝ)^N := by
    linarith
  obtain ⟨q, hq⟩ := P4.Representations.Proof.profileSurj I.G x
  let C := fun m => box (aroundBox I.G q m)
  have hC : CoordinatesConverge atTop C x := aroundBox_tends hq
  have hS : CoordinatesSound (C 0) x := box_sound (aroundBox_member hq 0)
  have ht := ((opt_tends hv hC hS i N h).1.sub (own_tends hv hC i N h).2).sub
    (tendsto_const_nhds (x := (I.G.δ : ℝ)^N))
  obtain ⟨m, k, hk⟩ := exists_refinement (ht.eventually_const_lt hstrict)
  let b := aroundBox I.G q k
  let j := Nat.pair (i : ℕ) (Nat.pair (codeHist h) (Nat.pair N (Nat.pair m b)))
  have hb : checkCanonical I.G b = true := (checkCanonical_iff _ _).mpr (aroundBox_canonical _ _ _)
  have hk' : Fraction.less (Fraction.unpack (r 0)) (lowerGap i h N m b) := by
    apply (Fraction.less_iff _ _).mpr
    simpa only [Fraction.value_unpack, lowerGap, Fraction.value_sub, value_ofRat, Rat.cast_pow, epsOf]
      using hk
  have hj : enumerate r j = certificate i (codeHist h) b := by
    simp only [enumerate, j, Nat.unpair_pair]
    rw [decode_player_val I.G i, Game.decodeHist_codeHist, ite_eq_left ⟨hb, hk'⟩]
  exact ⟨j, by rw [hj, (nth_certificate _ _ _).2.2]; exact aroundBox_member hq k⟩

theorem certified_of_program (h : Program.Runs enumerate) : ∃ E, CertifiedBoxes E := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun r hr => ⟨enumerate r, fun k => Part.eq_some_iff.mp (hE r k),
    enumerate_canonical r, enumerate_sound r hr, enumerate_complete r hr⟩⟩

def evenPart (g : ℕ → ℕ) (k : ℕ) := g (2 * k)
def oddPart (g : ℕ → ℕ) (k : ℕ) := g (2 * k + 1)

@[simp] theorem even_pair (p q : ℕ → ℕ) : evenPart (pairStream p q) = p := by
  funext k
  have hn : (2 * k) / 2 = k := by omega
  simp [evenPart, pairStream, hn]

@[simp] theorem odd_pair (p q : ℕ → ℕ) : oddPart (pairStream p q) = q := by
  funext k
  have hn : (2 * k + 1) / 2 = k := by omega
  simp [oddPart, pairStream, hn]

noncomputable def pointBounds (g : ℕ → ℕ) (v : ℕ × ℕ) : Bounds :=
  let I := decodeInstance (evenPart g)
  let i := I.G.decodePlayer v.1.unpair.1
  let h := I.G.decodeHist v.1.unpair.2.unpair.1
  let N := v.1.unpair.2.unpair.2.unpair.1
  opt (fun j => point (oddPart g) j v.2.unpair.2) i v.2.unpair.1 N h

def rejects (B : Bounds) (n : ℕ) : ℕ :=
  if Fraction.less (Fraction.add B.1 (Fraction.err n)) B.2 then 1 else 0

theorem rejects_iff (B : Bounds) (n : ℕ) :
    rejects B n = 0 ↔ value B.2 - value B.1 ≤ (1 / 2 : ℝ)^n := by
  have h : Fraction.less (Fraction.add B.1 (Fraction.err n)) B.2 ↔
      value B.1 + (1 / 2 : ℝ)^n < value B.2 := by simp [Fraction.less_iff]
  unfold rejects
  split
  · rename_i hyes
    simp only [Nat.one_ne_zero, false_iff]
    linarith [h.mp hyes]
  · rename_i hno
    simp only [true_iff]
    linarith [not_lt.mp (hno ∘ h.mpr)]

theorem prim_rejects : Primrec₂ rejects := by
  have hB : Primrec (fun v : Bounds × ℕ => v.1.1) := Primrec.fst.comp Primrec.fst
  have hH : Primrec (fun v : Bounds × ℕ => v.1.2) := Primrec.snd.comp Primrec.fst
  have hn := Fraction.prim_err.comp (Primrec.snd (α := Bounds))
  exact Primrec₂.mk (Primrec.ite (Fraction.prim_less.comp (Fraction.prim_add.comp hB hn) hH)
    (Primrec.const 1) (Primrec.const 0))

def precision (j : ℕ) : ℕ := j.unpair.2.unpair.2.unpair.2

noncomputable def needsMore (g : ℕ → ℕ) (v : ℕ × ℕ) : ℕ :=
  rejects (pointBounds g v) (precision v.1)

theorem prim_query_precision : Primrec (fun v : ℕ × ℕ => precision v.1) := by
  let r := P4.Representations.Proof.primRight
  exact r.comp (r.comp (r.comp Primrec.fst))

theorem runs_reject {B : (ℕ → ℕ) → ℕ × ℕ → Bounds} (h : Program.Runs B) :
    Program.Runs (fun g v => rejects (B g v) (precision v.1)) := by
  let f : Bounds × ℕ → ℕ := fun v => rejects v.1 v.2
  have hf : Primrec f := prim_rejects
  obtain ⟨cb, hb⟩ := h
  obtain ⟨cp, hp⟩ := Program.pure prim_query_precision
  obtain ⟨cr, hr⟩ := Program.pure hf
  refine ⟨.comp cr (.pair cb cp), fun g v => ?_⟩
  rw [eval_comp, eval_pair, hb g v, hp g v, Part.bind_some, Part.map_some, Part.bind_some]
  exact hr g (B g v, precision v.1)

theorem needsMore_runs (h : Program.Runs pointBounds) : Program.Runs needsMore := runs_reject h

theorem pointBounds_pair (p q : ℕ → ℕ) (j k : ℕ) :
    pointBounds (pairStream p q) (j, k) =
      let I := decodeInstance p
      opt (fun t => point q t k.unpair.2) (I.G.decodePlayer j.unpair.1) k.unpair.1
        j.unpair.2.unpair.2.unpair.1 (I.G.decodeHist j.unpair.2.unpair.1) := by
  unfold pointBounds
  generalize he : evenPart (pairStream p q) = z
  rw [even_pair] at he
  subst z
  rw [odd_pair]

theorem pointBounds_canon (p q : ℕ → ℕ) (i : (decodeInstance p).G.Player)
    (h : (decodeInstance p).G.History) (N n k : ℕ) :
    pointBounds (pairStream p q) (Nat.pair i (Nat.pair (codeHist h) (Nat.pair N n)), k) =
      opt (fun t => point q t k.unpair.2) i k.unpair.1 N h := by
  rw [pointBounds_pair]
  simp only [Nat.unpair_pair]
  rw [decode_player_val _ i, Game.decodeHist_codeHist]

theorem point_terminates {p q : ℕ → ℕ} (hp : p ∈ MAIN) {x : Profile (decodeInstance p).G}
    (hq : NamesProfile (decodeInstance p).G q x) (j : ℕ) :
    ∃ k, needsMore (pairStream p q) (j, k) = 0 := by
  let I := decodeInstance p
  let i := I.G.decodePlayer j.unpair.1
  let h := I.G.decodeHist j.unpair.2.unpair.1
  let N := j.unpair.2.unpair.2.unpair.1
  have hC : CoordinatesSound (fun k => point q k 0) x := fun i h a => point_sound hq i h a 0
  have hT := opt_tends hp (point_tends hq) hC i N h
  have he := hT.2.sub hT.1
  rw [sub_self] at he
  have hpos : 0 < (1 / 2 : ℝ) ^ precision j := by positivity
  obtain ⟨m, k, hk⟩ := exists_refinement (he.eventually_lt_const hpos)
  refine ⟨Nat.pair m k, (rejects_iff _ _).mpr ?_⟩
  rw [pointBounds_pair]
  simpa only [Nat.unpair_pair] using hk.le

theorem point_result {p q : ℕ → ℕ} (hp : p ∈ MAIN) {x : Profile (decodeInstance p).G}
    (hq : NamesProfile (decodeInstance p).G q x)
    (i : (decodeInstance p).G.Player) (h : (decodeInstance p).G.History) (N n k : ℕ)
    (hk : needsMore (pairStream p q) (Nat.pair i (Nat.pair (codeHist h) (Nat.pair N n)), k) = 0) :
    |(ratOfNat (Fraction.pack
      (pointBounds (pairStream p q) (Nat.pair i (Nat.pair (codeHist h) (Nat.pair N n)), k)).1) : ℝ) -
        optimal x i N h| ≤ (1 / 2 : ℝ)^n := by
  have hh := opt_sound hp (C := fun j => point q j k.unpair.2)
    (fun i h a => point_sound hq i h a _) i k.unpair.1 N h
  have hw := (rejects_iff _ _).mp hk
  rw [pointBounds_canon] at hw ⊢
  simp only [precision, Nat.unpair_pair] at hw
  rw [Fraction.value_pack, abs_of_nonpos (sub_nonpos.mpr hh.2.1)]
  linarith [hh.2.2]

/-- Equality of endpoints, allowing different unreduced representations. -/
def Same (a b : Bounds) : Prop := value a.1 = value b.1 ∧ value a.2 = value b.2

theorem point_realizer {B : (ℕ → ℕ) → ℕ × ℕ → Bounds}
    (h : Program.Runs B) (hB : ∀ g v, Same (B g v) (pointBounds g v)) :
    ∃ c : OCode, ∀ g : ℕ → ℕ, (∀ j, ∃ k, needsMore g (j, k) = 0) →
      ∃ v, Realizes c g v ∧ ∀ j, ∃ k, needsMore g (j, k) = 0 ∧
        (ratOfNat (v j) : ℝ) = value (pointBounds g (j, k)).1 := by
  classical
  have htestRun := runs_reject h
  have he (g : ℕ → ℕ) (u : ℕ × ℕ) :
      rejects (B g u) (precision u.1) = 0 ↔ needsMore g u = 0 := by
    unfold needsMore
    rw [rejects_iff, rejects_iff, (hB g u).1, (hB g u).2]
  obtain ⟨search, hsearch⟩ := Program.find htestRun
  let project : Bounds → ℕ := fun B => Fraction.pack B.1
  have hproject : Primrec project := Fraction.prim_pack.comp Primrec.fst
  have hr : Program.Runs (fun g v => project (B g v)) :=
    Program.comp (f := fun _ => project) (Program.pure hproject) h
  obtain ⟨read, hread⟩ := hr
  refine ⟨.comp read (.pair P4.OracleCodes.Proof.identity search), fun g ht => ?_⟩
  let pred (j k : ℕ) := decide (rejects (B g (j, k)) (precision j) = 0)
  have hex (j : ℕ) : ∃ k, k ∈ search.eval g j := by
    obtain ⟨k, hk⟩ := ht j
    have hh : pred j k = true := decide_eq_true ((he g (j, k)).mpr hk)
    obtain ⟨v, hv, _⟩ := Nat.rfind_min' (p := pred j) hh
    exact ⟨v, by rw [hsearch]; exact hv⟩
  choose v hv using hex
  have htest (j : ℕ) : needsMore g (j, v j) = 0 := by
    have hh := hv j
    rw [hsearch] at hh
    have hyes := Nat.rfind_spec hh
    exact (he g (j, v j)).mp (of_decide_eq_true (Part.mem_some_iff.mp hyes).symm)
  refine ⟨fun j => Fraction.pack (B g (j, v j)).1, ?_, fun j => ⟨v j, htest j, ?_⟩⟩
  · intro j
    rw [eval_comp, eval_pair, P4.OracleCodes.Proof.eval_identity, Part.bind_some,
      Part.eq_some_iff.mpr (hv j), Part.map_some, Part.bind_some]
    exact Part.eq_some_iff.mp (hread g (j, v j))
  · rw [Fraction.value_pack]
    exact (hB g (j, v j)).1

theorem truncated_of_program {B : (ℕ → ℕ) → ℕ × ℕ → Bounds}
    (h : Program.Runs B) (hB : ∀ g v, Same (B g v) (pointBounds g v)) :
    UTruncatedOptimumStatement := by
  constructor
  · intro I hv x i h N
    obtain ⟨π, hπ, _, hdom⟩ := pure_attains hv x i h N
    exact ⟨π, hπ, hdom⟩
  obtain ⟨c, hc⟩ := point_realizer h hB
  refine ⟨c, fun p hp x q hq => ?_⟩
  obtain ⟨v, hcv, h⟩ := hc (pairStream p q) (point_terminates hp hq)
  refine ⟨v, hcv, fun i h' N n => ?_⟩
  obtain ⟨π, hπ, he, hdom⟩ := pure_attains hp x i h' N
  refine ⟨π, hπ, hdom, ?_⟩
  obtain ⟨k, hk, hEq⟩ := h (Nat.pair i (Nat.pair (codeHist h') (Nat.pair N n)))
  rw [he, hEq]
  simpa only [Fraction.value_pack] using point_result hp hq i h' N n k hk

end Enclosure

theorem assemble (hE : Program.Runs Enclosure.enumerate) {B : (ℕ → ℕ) → ℕ × ℕ → Enclosure.Bounds}
    (hC : Program.Runs B) (hB : ∀ g v, Enclosure.Same (B g v) (Enclosure.pointBounds g v)) :
    UTreeStatement := by
  obtain ⟨E, h⟩ := Enclosure.certified_of_program hE
  have ht := tree_from_certified h
  obtain ⟨hu, hm, hs, h₀, h₁⟩ := subdomain_consequences ht
  exact ⟨violation_from_boxes h, Enclosure.truncated_of_program hC hB, ht, hu, hm, hs, h₀, h₁⟩

namespace Enclosure

open Fraction (Q value)
open Program (Runs)
open P4.Representations.Proof (primLeft primRight)

theorem prim_clip : Primrec clip :=
  (Fraction.prim_max.comp (Primrec.const Fraction.zero) Primrec.fst).pair
    (Fraction.prim_min.comp (Primrec.const Fraction.one) Primrec.snd)

theorem prim_listOf : Primrec listOf := Primrec.ofNat _

theorem prim_nth_pair : Primrec₂ nth :=
  Primrec₂.mk ((Primrec.list_getD 0).comp (prim_listOf.comp Primrec.fst) Primrec.snd)

theorem prim_findFirst {α β : Type} [Primcodable α] [Primcodable β]
    {items : α → List β} {test : α → β → Bool} (hl : Primrec items) (ht : Primrec₂ test) :
    Primrec (fun a => (items a).find? (test a)) := by
  let step (a : α) (v : β × Option β) := bif test a v.1 then some v.1 else v.2
  have hs : Primrec₂ step := Primrec₂.mk (Primrec.cond
    (ht.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.option_some_iff.mpr (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_foldr hl (Primrec.const none) hs).of_eq
  intro a
  induction items a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons]
    cases h : test a b
    · change (bif test a b then some b else _) = _
      rw [h]
      simpa only [List.find?, h, Bool.cond_false] using ih
    · change (bif test a b then some b else _) = _
      simp only [List.find?, h, Bool.cond_true]

theorem prim_box : Primrec₂ box := by
  let test (v : ℕ × ℕ) (e : ℕ) := nth e 0 == v.2
  have ht : Primrec₂ test := Primrec₂.mk (by
    simp only [test, beq_eq_decide]
    exact (Primrec.eq.comp (Hilbert.prim_nth Primrec.snd 0) (Primrec.snd.comp Primrec.fst)).decide)
  have he := prim_findFirst (prim_listOf.comp (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))) ht
  have hb : Primrec (fun e => clip (Fraction.unpack (nth e 1), Fraction.unpack (nth e 2))) :=
    prim_clip.comp ((Fraction.prim_unpack.comp (Hilbert.prim_nth Primrec.id 1)).pair
      (Fraction.prim_unpack.comp (Hilbert.prim_nth Primrec.id 2)))
  apply Primrec₂.mk
  apply (Primrec.option_getD.comp (Primrec.option_map₁ hb |>.comp he) (Primrec.const full)).of_eq
  intro v
  unfold box
  change _ = (match (listOf v.1).find? (test v) with | none => full | some e => _)
  cases h : (listOf v.1).find? (test v) <;> rfl

theorem prim_pointBoundsFromValue :
    Primrec (fun v : ℕ × ℕ =>
      let q := Fraction.unpack v.1
      clip (Fraction.sub q (Fraction.err v.2), Fraction.add q (Fraction.err v.2))) :=
  prim_clip.comp
    ((Fraction.prim_sub.comp (Fraction.prim_unpack.comp Primrec.fst)
      (Fraction.prim_err.comp Primrec.snd)).pair
      (Fraction.prim_add.comp (Fraction.prim_unpack.comp Primrec.fst)
        (Fraction.prim_err.comp Primrec.snd)))

theorem runs_point : Runs (fun g (v : ℕ × ℕ) => point (oddPart g) v.1 v.2) := by
  have hk : Primrec (fun v : ℕ × ℕ => 2 * BoxSearch.reindex v.1 v.2 + 1) :=
    Hilbert.prim_oddIndex.comp BoxSearch.prim_reindex
  have hr : Runs (fun g (v : ℕ × ℕ) => g (2 * BoxSearch.reindex v.1 v.2 + 1)) :=
    Program.comp Program.read (Program.pure hk)
  have hv : Runs (fun g (v : ℕ × ℕ) => (g (2 * BoxSearch.reindex v.1 v.2 + 1), v.2)) :=
    Program.pair hr (Program.pure Primrec.snd)
  have he := Program.map prim_pointBoundsFromValue hv
  convert he using 3
  rfl

def actionCounts (p : ℕ → ℕ) : List ℕ :=
  (List.range (p (Nat.pair 0 0) + 2)).map (fun j => p (Nat.pair 1 j) + 2)

theorem actionCounts_length (p : ℕ → ℕ) : (actionCounts p).length = (gameOf p).k := by
  simp [actionCounts, gameOf]

theorem actionCounts_getD (p : ℕ → ℕ) (j : (gameOf p).Player) :
    (actionCounts p).getD j 0 = (gameOf p).nA j := by
  rw [List.getD_eq_getElem _ _ (by rw [actionCounts_length]; exact j.isLt)]
  simp [actionCounts, gameOf]

theorem runs_actionCounts_tail : Runs (fun r (_ : ℕ) => actionCounts (tailStream r)) := by
  have addTwo : Primrec (fun n : ℕ => n + 2) :=
    Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  have rg : Runs (fun r (_ : ℕ) => r (Nat.pair 0 0 + 1)) :=
    Program.comp Program.read
      (Program.pure (Primrec.const (α := ℕ) (Nat.pair 0 0 + 1)))
  have hk : Runs (fun r (_ : ℕ) => r (Nat.pair 0 0 + 1) + 2) := Program.map (f := fun n : ℕ => n + 2) addTwo rg
  let State := ℕ × List ℕ × ℕ
  have key : Primrec (fun v : State => Nat.pair 1 v.2.2 + 1) :=
    Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd))
  have readAct : Runs (fun r (v : State) => r (Nat.pair 1 v.2.2 + 1)) :=
    Program.comp Program.read (Program.pure key)
  have hs : Runs (fun r (v : State) => (r (Nat.pair 1 v.2.2 + 1) + 2) :: v.2.1) :=
    Program.map₂ Primrec.list_cons (Program.map (f := fun n : ℕ => n + 2) addTwo readAct)
      (Program.pure (Primrec.fst.comp Primrec.snd))
  have h := Program.foldr (Program.map Primrec.list_range hk)
    (Program.pure (Primrec.const ([] : List ℕ))) hs
  convert h using 3
  rename_i g k
  unfold actionCounts tailStream
  induction List.range (g (Nat.pair 0 0 + 1) + 2) with
  | nil => rfl
  | cons j l ih => simp only [List.map_cons, List.foldr_cons, ih]

def jointCode (sizes : List ℕ) (c : ℕ) : ℕ :=
  Encodable.encode ((List.range sizes.length).map fun j => nth c j % sizes.getD j 0)

def historyCode (sizes : List ℕ) (c : ℕ) : ℕ :=
  Encodable.encode ((listOf c).map (jointCode sizes))

theorem jointCode_spec (p : ℕ → ℕ) (c : ℕ) :
    jointCode (actionCounts p) c = codeJoint ((gameOf p).decodeJoint c) := by
  unfold jointCode codeJoint
  congr 1
  rw [actionCounts_length]
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simpa [Game.decodeJoint, Game.decodeAct] using congrArg (fun n => nth c j % n)
      (actionCounts_getD p (⟨j, by simpa using h₁⟩ : (gameOf p).Player))

theorem historyCode_spec (p : ℕ → ℕ) (c : ℕ) :
    historyCode (actionCounts p) c = codeHist ((gameOf p).decodeHist c) := by
  simp [historyCode, codeHist, Game.decodeHist, List.map_map, Function.comp_def, jointCode_spec]

theorem prim_jointCode : Primrec₂ jointCode := by
  let α := List ℕ × ℕ
  have hs : Primrec (fun v : α × ℕ => v.1.1) := Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun v : α × ℕ => v.1.2) := Primrec.snd.comp Primrec.fst
  exact Primrec₂.mk (Primrec.encode.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (Primrec₂.mk (Primrec.nat_mod.comp (prim_nth_pair.comp hc Primrec.snd)
        ((Primrec.list_getD 0).comp hs Primrec.snd)))))

theorem prim_historyCode : Primrec₂ historyCode :=
  Primrec₂.mk (Primrec.encode.comp (Primrec.list_map (prim_listOf.comp Primrec.snd)
    (Primrec₂.mk (prim_jointCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))))

def canonicalIndexCode (sizes : List ℕ) (j : ℕ) : ℕ :=
  let i := j.unpair.1 % sizes.length
  Nat.pair i (Nat.pair (historyCode sizes j.unpair.2.unpair.1)
    (j.unpair.2.unpair.2 % sizes.getD i 0))

theorem canonicalIndexCode_spec (p : ℕ → ℕ) (j : ℕ) :
    canonicalIndexCode (actionCounts p) j = canonicalIndex (gameOf p) j := by
  unfold canonicalIndexCode canonicalIndex canonIdx
  rw [actionCounts_length, historyCode_spec]
  rw [show j.unpair.1 % (gameOf p).k = ((gameOf p).decodePlayer j.unpair.1 : ℕ) from rfl,
]
  simp only [actionCounts_getD]
  rfl

theorem prim_canonicalIndexCode : Primrec₂ canonicalIndexCode := by
  have hs : Primrec (Prod.fst : List ℕ × ℕ → List ℕ) := Primrec.fst
  have hl := primLeft.comp (Primrec.snd : Primrec (Prod.snd : List ℕ × ℕ → ℕ))
  have hr := primRight.comp (primRight.comp (Primrec.snd : Primrec (Prod.snd : List ℕ × ℕ → ℕ)))
  have hi := Primrec.nat_mod.comp hl (Primrec.list_length.comp hs)
  exact Primrec₂.mk (Primrec₂.natPair.comp hi (Primrec₂.natPair.comp
    (prim_historyCode.comp hs (primLeft.comp (primRight.comp Primrec.snd)))
    (Primrec.nat_mod.comp hr ((Primrec.list_getD 0).comp hs hi))))

theorem prim_checkCanonicalCode :
    Primrec (fun v : List ℕ × ℕ => (listOf v.2).all
      (fun e => canonicalIndexCode v.1 (nth e 0) == nth e 0)) := by
  have he : Primrec (fun v : (List ℕ × ℕ) × ℕ => nth v.2 0) := Hilbert.prim_nth Primrec.snd 0
  exact Primrec.list_all (prim_listOf.comp Primrec.snd) (Primrec₂.mk
    (by
    simp only [beq_eq_decide]
    exact (Primrec.eq.comp (prim_canonicalIndexCode.comp (Primrec.fst.comp Primrec.fst) he) he).decide))

theorem runs_checkCanonical_tail :
    Runs (fun r b => checkCanonical (gameOf (tailStream r)) b) := by
  simpa only [canonicalIndexCode_spec, checkCanonical, id_eq] using
    Program.map prim_checkCanonicalCode (Program.pair runs_actionCounts_tail (Program.pure Primrec.id))

noncomputable def candidateGap (r : ℕ → ℕ) (k : ℕ) : Q :=
  let I := decodeInstance (tailStream r)
  lowerGap (I.G.decodePlayer k.unpair.1) (I.G.decodeHist k.unpair.2.unpair.1)
    k.unpair.2.unpair.2.unpair.1 k.unpair.2.unpair.2.unpair.2.unpair.1
    k.unpair.2.unpair.2.unpair.2.unpair.2

theorem prim_certificate :
    Primrec (fun v : ℕ × ℕ × ℕ => certificate v.1 v.2.1 v.2.2) := by
  unfold certificate
  apply Primrec.encode.comp
  apply Primrec.list_cons.comp Primrec.fst
  apply Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])

theorem runs_enumerate {gap : (ℕ → ℕ) → ℕ → Q} (hGap : Runs gap)
    (hValue : ∀ r k, Fraction.value (gap r k) = Fraction.value (candidateGap r k)) :
    Runs enumerate := by
  let boxCode (k : ℕ) := k.unpair.2.unpair.2.unpair.2.unpair.2
  have hb : Primrec boxCode := primRight.comp (primRight.comp (primRight.comp primRight))
  have hc : Runs (fun r k => checkCanonical (gameOf (tailStream r)) (boxCode k)) :=
    Program.comp runs_checkCanonical_tail (Program.pure hb)
  have he : Runs (fun r (_ : ℕ) => Fraction.unpack (r 0)) :=
    Program.map Fraction.prim_unpack
      (Program.comp Program.read (Program.pure (Primrec.const 0)))
  have hw : Primrec (fun k : ℕ => certificate k.unpair.1 k.unpair.2.unpair.1 (boxCode k)) :=
    prim_certificate.comp (primLeft.pair ((primLeft.comp primRight).pair hb))
  let State := Bool × (Q × Q) × ℕ
  let finish (s : State) :=
    if s.1 = true ∧ Fraction.less s.2.1.1 s.2.1.2 then s.2.2
    else certificate 0 0 SimplexBoxes.empty
  have ha : Primrec (fun s : State => s.2.1) := Primrec.fst.comp Primrec.snd
  have hf : Primrec finish := Primrec.ite
    ((Primrec.eq.comp Primrec.fst (Primrec.const true)).and
      (Fraction.prim_less.comp (Primrec.fst.comp ha) (Primrec.snd.comp ha)))
    (Primrec.snd.comp Primrec.snd) (Primrec.const _)
  have hcdata := Program.pair hc (Program.pair (Program.pair he hGap) (Program.pure hw))
  have h := Program.map hf hcdata
  convert h using 3
  rename_i g k
  have hcmp : Fraction.less (Fraction.unpack (g 0)) (gap g k) ↔
      Fraction.less (Fraction.unpack (g 0)) (candidateGap g k) := by
    rw [Fraction.less_iff, Fraction.less_iff, hValue]
  dsimp only [enumerate, boxCode, finish]
  exact if_congr (and_congr_right (fun _ => hcmp.symm)) rfl rfl

/-- Raw player and history codes, horizon, type precision, and coordinate selector. -/
abbrev EvaluationQuery := ℕ × ℕ × ℕ × ℕ × ℕ

def pointQuery (v : ℕ × ℕ) : EvaluationQuery :=
  (v.1.unpair.1, v.1.unpair.2.unpair.1, v.1.unpair.2.unpair.2.unpair.1,
    v.2.unpair.1, v.2.unpair.2)

theorem prim_pointQuery : Primrec pointQuery := by
  have hj : Primrec (Prod.fst : ℕ × ℕ → ℕ) := Primrec.fst
  have hk : Primrec (Prod.snd : ℕ × ℕ → ℕ) := Primrec.snd
  have ht := primRight.comp hj
  exact (primLeft.comp hj).pair ((primLeft.comp ht).pair
    ((primLeft.comp (primRight.comp ht)).pair ((primLeft.comp hk).pair (primRight.comp hk))))

noncomputable def evaluateOpt (p : ℕ → ℕ) (C : ℕ → Bounds) (v : EvaluationQuery) : Bounds :=
  let I := decodeInstance p
  opt C (I.G.decodePlayer v.1) v.2.2.2.1 v.2.2.1 (I.G.decodeHist v.2.1)

noncomputable def evaluateOwn (p : ℕ → ℕ) (C : ℕ → Bounds) (v : EvaluationQuery) : Bounds :=
  let I := decodeInstance p
  own C (I.G.decodePlayer v.1) v.2.2.2.1 v.2.2.1 (I.G.decodeHist v.2.1)

def boxQuery (k : ℕ) : EvaluationQuery :=
  (k.unpair.1, k.unpair.2.unpair.1, k.unpair.2.unpair.2.unpair.1,
    k.unpair.2.unpair.2.unpair.2.unpair.1, k.unpair.2.unpair.2.unpair.2.unpair.2)

theorem prim_boxQuery : Primrec boxQuery := by
  have hh := primRight.comp primRight
  have hz := primRight.comp hh
  exact primLeft.pair ((primLeft.comp primRight).pair
    ((primLeft.comp hh).pair ((primLeft.comp hz).pair (primRight.comp hz))))

def instanceDiscount (n : ℕ) : Q := (n.unpair.1, 0, n.unpair.1 + n.unpair.2)

theorem prim_instanceDiscount : Primrec instanceDiscount :=
  primLeft.pair ((Primrec.const 0).pair (Primrec.nat_add.comp primLeft primRight))

theorem instanceDiscount_value (p : ℕ → ℕ) :
    value (instanceDiscount (p (Nat.pair 3 0))) = ((gameOf p).δ : ℝ) := by
  simp only [instanceDiscount, value, Fraction.den, gameOf, Nat.cast_zero, Nat.cast_succ,
    Nat.cast_add, sub_zero, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]

def fractionPower (a : Q) : ℕ → Q
  | 0 => Fraction.one
  | n + 1 => Fraction.mul (fractionPower a n) a

theorem prim_fractionPower : Primrec₂ fractionPower := by
  have hstep : Primrec₂ (fun a (v : ℕ × Q) => Fraction.mul v.2 a) :=
    Primrec₂.mk (Fraction.prim_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  apply (Primrec.nat_rec (Primrec.const Fraction.one) hstep).of_eq
  intro a n
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fraction.mul _ a = Fraction.mul (fractionPower a n) a
    rw [ih]

theorem value_fractionPower (a : Q) (n : ℕ) : value (fractionPower a n) = value a ^ n := by
  induction n with
  | zero => simp [fractionPower]
  | succ n ih => simp only [fractionPower, Fraction.value_mul, ih, pow_succ]

/-- All vectors with digits in the ranges specified by the action counts. -/
def vectors : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun a => (vectors ns).map (List.cons a)

theorem prim_vectors : Primrec vectors := by
  have hs : Primrec₂ (fun (_ : List ℕ) (v : ℕ × List ℕ × List (List ℕ)) =>
      (List.range v.1).flatMap fun a => v.2.2.map (List.cons a)) := by
    apply Primrec₂.mk
    exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
      (Primrec₂.mk (Primrec.list_map
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.fst)
        (Primrec₂.mk (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))
  apply (Primrec.list_rec Primrec.id (Primrec.const [[]]) hs).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons n l ih =>
    exact congrArg (fun acc => (List.range n).flatMap fun a => acc.map (List.cons a)) ih

theorem mem_vectors {counts digits : List ℕ} :
    digits ∈ vectors counts ↔ List.Forall₂ (· < ·) digits counts := by
  induction counts generalizing digits with
  | nil => simp [vectors]
  | cons n ns ih =>
    cases digits with
    | nil => simp [vectors]
    | cons a as => simp [vectors, ih, List.forall₂_cons]

theorem vectors_nodup (counts : List ℕ) : (vectors counts).Nodup := by
  induction counts with
  | nil => simp [vectors]
  | cons n ns ih =>
    rw [vectors, List.nodup_flatMap]
    refine ⟨fun a _ => ih.map List.cons_injective, List.nodup_range.imp ?_⟩
    intro a b hab
    apply List.disjoint_left.mpr
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ u _ rfl ⟨v, _, hv⟩
    exact hab (List.cons.inj hv).1.symm

def jointCodes (counts : List ℕ) : List ℕ :=
  (vectors counts).map Encodable.encode

theorem prim_jointCodes : Primrec jointCodes :=
  Primrec.list_map prim_vectors (Primrec₂.mk (Primrec.encode.comp Primrec.snd))

theorem jointCodes_canonical (p : ℕ → ℕ) {c : ℕ} (hc : c ∈ jointCodes (actionCounts p)) :
    codeJoint ((gameOf p).decodeJoint c) = c := by
  obtain ⟨digits, hd, rfl⟩ := List.mem_map.mp hc
  have h := mem_vectors.mp hd
  have hl : digits.length = (gameOf p).k := h.length_eq.trans (actionCounts_length p)
  unfold codeJoint
  congr 1
  apply List.ext_getElem
  · simp [hl]
  · intro j hj₁ hj₂
    have hj : j < (gameOf p).k := by simpa using hj₁
    have he := h.get hj₂ (by simpa [actionCounts_length] using hj)
    have ha := actionCounts_getD p ⟨j, hj⟩
    rw [List.getD_eq_getElem _ _ (by simpa [actionCounts_length] using hj)] at ha
    simp only [List.get_eq_getElem] at he ha
    simp only [List.getElem_ofFn, Game.decodeJoint, Game.decodeAct, nth, listOf,
      Denumerable.ofNat_encode, List.getD_eq_getElem _ _ hj₂]
    exact Nat.mod_eq_of_lt (ha ▸ he)

theorem codeJoint_mem_jointCodes (p : ℕ → ℕ) (a : (gameOf p).JointAction) :
    codeJoint a ∈ jointCodes (actionCounts p) := by
  apply List.mem_map.mpr
  refine ⟨List.ofFn (fun j => (a j : ℕ)), mem_vectors.mpr ?_, rfl⟩
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [actionCounts_length], ?_⟩
  intro j hj₁ hj₂
  have hj : j < (gameOf p).k := by simpa using hj₁
  have ha := actionCounts_getD p ⟨j, hj⟩
  rw [List.getD_eq_getElem _ _ hj₂] at ha
  simpa only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_mk, ha] using (a ⟨j, hj⟩).isLt

def opponents (counts : List ℕ) (i : ℕ) : List ℕ :=
  (jointCodes counts).filter (fun c => nth c i == 0)

theorem prim_opponents : Primrec₂ opponents := by
  apply Primrec₂.mk
  have ht := Primrec.eq.comp
    (prim_nth_pair.comp (Primrec.snd : Primrec (Prod.snd : (List ℕ × ℕ) × ℕ → ℕ))
      (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)
  have hg : Primrec₂ (fun (v : List ℕ × ℕ) (c : ℕ) =>
      if nth c v.2 = 0 then some c else none) :=
    Primrec₂.mk (Primrec.ite ht (Primrec.option_some.comp Primrec.snd) (Primrec.const none))
  apply (Primrec.listFilterMap (prim_jointCodes.comp Primrec.fst) hg).of_eq
  intro v
  unfold opponents
  induction jointCodes v.1 with
  | nil => rfl
  | cons c l ih =>
    by_cases h : nth c v.2 = 0 <;> simp [h, ih]

theorem opponents_perm (p : ℕ → ℕ) (i : (gameOf p).Player) :
    ((opponents (actionCounts p) i).map (fun c => (gameOf p).decodeOpp i c)).Perm
      (Finset.univ : Finset ((gameOf p).OppAction i)).toList := by
  classical
  let z := (gameOf p).decodeAct i 0
  have hrecover (c : ℕ) (hc : c ∈ opponents (actionCounts p) i) :
      codeJoint ((gameOf p).join i z ((gameOf p).decodeOpp i c)) = c := by
    have hc' := List.mem_filter.mp hc
    refine (congrArg codeJoint ?_).trans (jointCodes_canonical p hc'.1)
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Game.join, dite_true, Game.decodeJoint]
      rw [beq_iff_eq.mp hc'.2]
    · simp [Game.join, hj, Game.decodeOpp, Game.decodeJoint]
  apply List.perm_of_nodup_nodup_toFinset_eq
  · apply List.Nodup.map_on
    · intro a ha b hb hab
      rw [← hrecover a ha, ← hrecover b hb, hab]
    · exact ((vectors_nodup _).map Encodable.encode_injective).filter _
  · exact Finset.nodup_toList _
  · ext b
    simp only [List.mem_toFinset, Finset.toList_toFinset, Finset.mem_univ, iff_true]
    let j := (gameOf p).join i z b
    have hdecode := (gameOf p).decodeJoint_codeJoint j
    have hj (k : (gameOf p).Player) : nth (codeJoint j) k = j k := by
      simp [codeJoint, nth, listOf]
    refine List.mem_map.mpr ⟨codeJoint j, List.mem_filter.mpr
      ⟨codeJoint_mem_jointCodes p j, ?_⟩, ?_⟩
    · rw [beq_iff_eq, hj]
      simp [j, z, Game.join, Game.decodeAct]
    · funext k
      have hk := congrFun hdecode k.1
      simpa [Game.decodeJoint, Game.decodeOpp, j, Game.join, k.2] using hk

theorem Same.refl (a : Bounds) : Same a a := ⟨rfl, rfl⟩

theorem Same.trans {a b c : Bounds} (hab : Same a b) (hbc : Same b c) : Same a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

theorem Same.plus {a b c d : Bounds} (ha : Same a c) (hb : Same b d) :
    Same (plus a b) (plus c d) := by
  simp [Same, Enclosure.plus, Fraction.value_add, ha.1, ha.2, hb.1, hb.2]

theorem Same.times {a b c d : Bounds} (ha : Same a c) (hb : Same b d) :
    Same (times a b) (times c d) := by
  simp [Same, Enclosure.times, Fraction.value_mul, ha.1, ha.2, hb.1, hb.2]

theorem Same.maximum {a b c d : Bounds} (ha : Same a c) (hb : Same b d) :
    Same (maximum a b) (maximum c d) := by
  simp [Same, Enclosure.maximum, Fraction.value_max, ha.1, ha.2, hb.1, hb.2]

theorem Same.exactBound {a b : Q} (h : value a = value b) :
    Same (exactBound a) (exactBound b) := ⟨h, h⟩

theorem Same.widen {a b : Bounds} (ha : Same a b) (q : Q) :
    Same (widen a q) (widen b q) := by
  simp [Same, Enclosure.widen, Fraction.value_add, ha.1, ha.2]

theorem Same.ratio {a b c d : Bounds} {q r : Q}
    (ha : Same a c) (hb : Same b d) (hq : value q = value r) :
    Same (ratio a b q) (ratio c d r) := by
  simp [Same, Enclosure.ratio, Fraction.value_mul, Fraction.value_max, Fraction.value_inv,
    ha.1, ha.2, hb.1, hb.2, hq]

theorem same_fold {α β : Type} (l : List α) (decode : α → β)
    {A : α → Bounds} {B : β → Bounds} {op : Bounds → Bounds → Bounds} (init : Bounds)
    (hOp : ∀ {a b c d}, Same a c → Same b d → Same (op a b) (op c d))
    (h : ∀ a ∈ l, Same (A a) (B (decode a))) :
    Same ((l.map A).foldr op init) (((l.map decode).map B).foldr op init) := by
  induction l with
  | nil => exact Same.refl _
  | cons a l ih =>
    exact hOp (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem same_sum {α β : Type} (l : List α) (decode : α → β) (s : Finset β)
    (hp : (l.map decode).Perm s.toList) {A : α → Bounds} {B : β → Bounds}
    (h : ∀ a ∈ l, Same (A a) (B (decode a))) :
    Same (sum (l.map A)) (finiteSum s B) := by
  apply (same_fold l decode _ (fun ha hb => ha.plus hb) h).trans
  unfold Same finiteSum sum
  have he (L : List Bounds) :
      value (L.foldr plus (exactBound Fraction.zero)).1 = (L.map fun b => value b.1).sum ∧
      value (L.foldr plus (exactBound Fraction.zero)).2 = (L.map fun b => value b.2).sum := by
    induction L with
    | nil => simp [exactBound]
    | cons a l ih => simp [plus, Fraction.value_add, ih.1, ih.2]
  rw [(he _).1, (he _).2, (he _).1, (he _).2]
  exact ⟨((hp.map B).map _).sum_eq, ((hp.map B).map _).sum_eq⟩

theorem same_prod {α β : Type} (l : List α) (decode : α → β) (s : Finset β)
    (hp : (l.map decode).Perm s.toList) {A : α → Bounds} {B : β → Bounds}
    (h : ∀ a ∈ l, Same (A a) (B (decode a))) :
    Same (prod (l.map A)) (finiteProd s B) := by
  apply (same_fold l decode _ (fun ha hb => ha.times hb) h).trans
  unfold Same finiteProd prod
  have he (L : List Bounds) :
      value (L.foldr times (exactBound Fraction.one)).1 = (L.map fun b => value b.1).prod ∧
      value (L.foldr times (exactBound Fraction.one)).2 = (L.map fun b => value b.2).prod := by
    induction L with
    | nil => simp [exactBound]
    | cons a l ih => simp [times, Fraction.value_mul, ih.1, ih.2]
  rw [(he _).1, (he _).2, (he _).1, (he _).2]
  exact ⟨((hp.map B).map _).prod_eq, ((hp.map B).map _).prod_eq⟩

theorem same_maxAll {α β : Type} (l : List α) (decode : α → β) (s : List β)
    (hp : (l.map decode).Perm s) {A : α → Bounds} {B : β → Bounds}
    (h : ∀ a ∈ l, Same (A a) (B (decode a))) :
    Same (maxAll (l.map A)) (maxAll (s.map B)) := by
  apply (same_fold l decode _ (fun ha hb => ha.maximum hb) h).trans
  unfold Same maxAll
  have he (L : List Bounds) :
      value (L.foldr maximum (exactBound Fraction.zero)).1 =
        (L.map fun b => value b.1).foldr max 0 ∧
      value (L.foldr maximum (exactBound Fraction.zero)).2 =
        (L.map fun b => value b.2).foldr max 0 := by
    induction L with
    | nil => simp [exactBound]
    | cons a l ih => simp [maximum, Fraction.value_max, ih.1, ih.2]
  rw [(he _).1, (he _).2, (he _).1, (he _).2]
  exact ⟨((hp.map B).map _).foldr_eq' (fun a _ b _ c => max_left_comm b a c) 0,
    ((hp.map B).map _).foldr_eq' (fun a _ b _ c => max_left_comm b a c) 0⟩

theorem prim_exactBound : Primrec exactBound := Primrec.id.pair Primrec.id

theorem prim_plus : Primrec₂ plus := Primrec₂.mk
  ((Fraction.prim_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Fraction.prim_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

theorem prim_times : Primrec₂ times := Primrec₂.mk
  ((Fraction.prim_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Fraction.prim_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

theorem prim_maximum : Primrec₂ maximum := Primrec₂.mk
  ((Fraction.prim_max.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Fraction.prim_max.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

theorem prim_widen : Primrec₂ widen := Primrec₂.mk
  ((Primrec.fst.comp Primrec.fst).pair
    (Fraction.prim_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

theorem prim_ratio : Primrec (fun v : Bounds × Bounds × Q => ratio v.1 v.2.1 v.2.2) := by
  have ha : Primrec (Prod.fst : Bounds × Bounds × Q → Bounds) := Primrec.fst
  have hb : Primrec (fun v : Bounds × Bounds × Q => v.2.1) := Primrec.fst.comp Primrec.snd
  have hf : Primrec (fun v : Bounds × Bounds × Q => v.2.2) := Primrec.snd.comp Primrec.snd
  exact (Fraction.prim_mul.comp (Primrec.fst.comp ha)
    (Fraction.prim_inv.comp (Fraction.prim_max.comp hf (Primrec.snd.comp hb)))).pair
    (Fraction.prim_mul.comp (Primrec.snd.comp ha)
    (Fraction.prim_inv.comp (Fraction.prim_max.comp hf (Primrec.fst.comp hb))))

theorem prim_foldBounds {op : Bounds → Bounds → Bounds} (hp : Primrec₂ op) (init : Bounds) :
    Primrec (fun l : List Bounds => l.foldr op init) :=
  Primrec.list_foldr Primrec.id (Primrec.const init)
    (h := fun _ (v : Bounds × Bounds) => op v.1 v.2)
    (Primrec₂.mk (hp.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem prim_sum : Primrec sum := prim_foldBounds prim_plus _
theorem prim_prod : Primrec prod := prim_foldBounds prim_times _
theorem prim_maxAll : Primrec maxAll := prim_foldBounds prim_maximum _

theorem runs_actionCounts {reader : (ℕ → ℕ) → ℕ → ℕ} (hr : Runs reader) :
    Runs (fun g (_ : ℕ) => actionCounts (reader g)) := by
  have h := Program.changeOracle runs_actionCounts_tail (Program.readAt hr Primrec.pred)
  convert h using 3
  rfl

theorem range_act_perm (p : ℕ → ℕ) (j : (gameOf p).Player) :
    ((List.range ((actionCounts p).getD j 0)).map ((gameOf p).decodeAct j)).Perm
      (Finset.univ : Finset ((gameOf p).Act j)).toList := by
  classical
  rw [actionCounts_getD]
  apply List.perm_of_nodup_nodup_toFinset_eq
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab
    simpa [Game.decodeAct, Nat.mod_eq_of_lt (List.mem_range.mp ha),
      Nat.mod_eq_of_lt (List.mem_range.mp hb)] using congrArg Fin.val hab
  · exact Finset.nodup_toList _
  · ext a
    simp only [List.mem_toFinset, Finset.toList_toFinset, Finset.mem_univ, iff_true]
    exact List.mem_map.mpr ⟨a, List.mem_range.mpr a.isLt,
      Fin.ext (Nat.mod_eq_of_lt a.isLt)⟩

theorem range_fin_perm (n : ℕ) :
    ((List.finRange n).Perm (Finset.univ : Finset (Fin n)).toList) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact List.nodup_finRange n
  · exact Finset.nodup_toList _
  · ext i
    simp

theorem range_nat_perm (n : ℕ) : (List.range n).Perm (Finset.range n).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq List.nodup_range (Finset.nodup_toList _)
  ext i
  simp

def clampFraction (q : Q) : Q := Fraction.maxQ Fraction.zero (Fraction.minQ Fraction.one q)

theorem prim_clampFraction : Primrec clampFraction :=
  Fraction.prim_max.comp (Primrec.const Fraction.zero)
    (Fraction.prim_min.comp (Primrec.const Fraction.one) Primrec.id)

theorem clampFraction_value (n : ℕ) :
    value (clampFraction (Fraction.unpack n)) = value (ofRat (clamp01 (ratOfNat n))) := by
  simp [clampFraction, Fraction.value_max, Fraction.value_min, value_ofRat, clamp01,
    Fraction.value_unpack]

def oppCode (sizes : List ℕ) (i c : ℕ) : ℕ :=
  Encodable.encode ((List.range sizes.length).map fun j =>
    if j = i then 0 else nth c j % sizes.getD j 0)

theorem prim_oppCode : Primrec (fun v : List ℕ × ℕ × ℕ => oppCode v.1 v.2.1 v.2.2) := by
  let Input := List ℕ × ℕ × ℕ
  have hj : Primrec (Prod.snd : Input × ℕ → ℕ) := Primrec.snd
  have hs : Primrec (fun v : Input × ℕ => v.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun v : Input × ℕ => v.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun v : Input × ℕ => v.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.encode.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec₂.mk (Primrec.ite (Primrec.eq.comp hj hi) (Primrec.const 0)
      (Primrec.nat_mod.comp (prim_nth_pair.comp hc hj) ((Primrec.list_getD 0).comp hs hj)))))

theorem oppCode_spec (p : ℕ → ℕ) (i : (gameOf p).Player) (c : ℕ) :
    oppCode (actionCounts p) i c =
      codeJoint ((gameOf p).join i ((gameOf p).decodeAct i 0) ((gameOf p).decodeOpp i c)) := by
  unfold oppCode codeJoint
  congr 1
  rw [actionCounts_length]
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    have hj : j < (gameOf p).k := by simpa using hj₁
    let k : (gameOf p).Player := ⟨j, hj⟩
    have hget := actionCounts_getD p k
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change (if (k : ℕ) = i then 0 else nth c k % (actionCounts p).getD k 0) =
      ((gameOf p).join i ((gameOf p).decodeAct i 0) ((gameOf p).decodeOpp i c) k : ℕ)
    by_cases h : k = i
    · rw [h]
      simp [Game.join, Game.decodeAct]
    · have h' : (k : ℕ) ≠ i := fun e => h (Fin.ext e)
      rw [ite_eq_right h', hget]
      simp only [Game.join, dite_eq_right h, Game.decodeOpp, Game.decodeAct]

theorem oppCode_eq_iff (p : ℕ → ℕ) (i : (gameOf p).Player) (a b : ℕ) :
    oppCode (actionCounts p) i a = oppCode (actionCounts p) i b ↔
      (gameOf p).decodeOpp i a = (gameOf p).decodeOpp i b := by
  rw [oppCode_spec, oppCode_spec]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hj := congrArg (fun c => (gameOf p).decodeJoint c) h
  simp only [Game.decodeJoint_codeJoint] at hj
  funext k
  simpa [Game.join, k.2] using congrFun hj k.1

abbrev TreeNode := (List ℕ × ℕ) × ℕ × ℕ × ℕ

namespace TreeNode

def replaceCode (v : TreeNode) (c : ℕ) : TreeNode := (v.1, v.2.1, v.2.2.1, c)
def tag (v : TreeNode) : ℕ := v.2.2.2 % 3
def arg (v : TreeNode) (a : ℕ) : ℕ := nth (v.2.2.2 / 3) a
def player (v : TreeNode) : ℕ := arg v 0 % v.1.1.length
def arity (v : TreeNode) : ℕ := v.1.1.getD (player v) 0
def sampleChild (v : TreeNode) (a : ℕ) : TreeNode := replaceCode v (nth (arg v 2) a)
def sampleIndex (v : TreeNode) (a : ℕ) : ℕ :=
  Nat.pair (player v) (Nat.pair (historyCode v.1.1 (arg v 1)) a)
def branches (v : TreeNode) : List TreeNode :=
  if tag v = 0 then []
  else if tag v = 1 then [replaceCode v (arg v 1), replaceCode v (arg v 2)]
  else (List.range (arity v)).map (sampleChild v)

def leaf (v : TreeNode) (label : ℕ) : Bounds :=
  exactBound (if oppCode v.1.1 v.2.1 v.2.2.1 = oppCode v.1.1 v.2.1 label
    then Fraction.one else Fraction.zero)

def base (v : TreeNode) : Bounds := leaf v v.2.2.2

def step (C : ℕ × ℕ → Bounds) (v : TreeNode) (table : List (TreeNode × Bounds)) : Bounds :=
  bif decide (tag v = 0) then leaf v (v.2.2.2 / 3)
  else bif decide (tag v = 1) then
    let q := clampFraction (Fraction.unpack (arg v 0))
    plus (times (exactBound (Fraction.sub Fraction.one q))
      (Program.fetch (replaceCode v (arg v 1)) table))
      (times (exactBound q) (Program.fetch (replaceCode v (arg v 2)) table))
  else sum ((List.range (arity v)).map fun a =>
    times (C (sampleIndex v a, v.1.2)) (Program.fetch (sampleChild v a) table))

theorem prim_code : Primrec (fun v : TreeNode => v.2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

theorem prim_label : Primrec (fun v : TreeNode => v.2.2.2 / 3) :=
  Primrec.nat_div.comp prim_code (Primrec.const 3)

theorem prim_tag : Primrec tag := Primrec.nat_mod.comp prim_code (Primrec.const 3)

theorem prim_replace : Primrec₂ replaceCode :=
  Primrec₂.mk ((Primrec.fst.comp Primrec.fst).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
    ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)))

theorem prim_arg : Primrec₂ arg :=
  Primrec₂.mk (prim_nth_pair.comp (prim_label.comp Primrec.fst) Primrec.snd)

theorem prim_sizes : Primrec (fun v : TreeNode => v.1.1) := Primrec.fst.comp Primrec.fst

theorem prim_player : Primrec player :=
  Primrec.nat_mod.comp (prim_arg.comp Primrec.id (Primrec.const 0))
    (Primrec.list_length.comp prim_sizes)

theorem prim_arity : Primrec arity := (Primrec.list_getD 0).comp prim_sizes prim_player

theorem prim_sampleChild : Primrec₂ sampleChild :=
  Primrec₂.mk (prim_replace.comp Primrec.fst (prim_nth_pair.comp
    (prim_arg.comp Primrec.fst (Primrec.const 2)) Primrec.snd))

theorem prim_sampleIndex : Primrec₂ sampleIndex :=
  Primrec₂.mk (Primrec₂.natPair.comp (prim_player.comp Primrec.fst)
    (Primrec₂.natPair.comp (prim_historyCode.comp (prim_sizes.comp Primrec.fst)
      (prim_arg.comp Primrec.fst (Primrec.const 1))) Primrec.snd))

theorem prim_branches : Primrec branches :=
  Primrec.ite (Primrec.eq.comp prim_tag (Primrec.const 0)) (Primrec.const [])
    (Primrec.ite (Primrec.eq.comp prim_tag (Primrec.const 1))
      (Primrec.list_cons.comp (prim_replace.comp Primrec.id (prim_arg.comp Primrec.id (Primrec.const 1)))
        (Primrec.list_cons.comp (prim_replace.comp Primrec.id (prim_arg.comp Primrec.id (Primrec.const 2)))
          (Primrec.const [])))
      (Primrec.list_map (Primrec.list_range.comp prim_arity) prim_sampleChild))

theorem prim_leaf : Primrec₂ leaf := by
  have hi : Primrec (fun v : TreeNode × ℕ => v.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hk (f : TreeNode × ℕ → ℕ) (hf : Primrec f) :
      Primrec (fun v : TreeNode × ℕ => oppCode v.1.1.1 v.1.2.1 (f v)) :=
    prim_oppCode.comp ((prim_sizes.comp Primrec.fst).pair (hi.pair hf))
  exact Primrec₂.mk (prim_exactBound.comp (Primrec.ite
    (Primrec.eq.comp (hk _ (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (hk _ Primrec.snd)) (Primrec.const Fraction.one) (Primrec.const Fraction.zero)))

theorem prim_base : Primrec base := prim_leaf.comp Primrec.id prim_code

theorem runs_step {C : (ℕ → ℕ) → ℕ × ℕ → Bounds} (hC : Runs C) :
    Runs (fun g (v : TreeNode × List (TreeNode × Bounds)) => step (C g) v.1 v.2) := by
  let Input := TreeNode × List (TreeNode × Bounds)
  have htag : Primrec (fun v : Input => tag v.1) := prim_tag.comp Primrec.fst
  have hq : Primrec (fun v : Input => clampFraction (Fraction.unpack (arg v.1 0))) :=
    prim_clampFraction.comp (Fraction.prim_unpack.comp (prim_arg.comp Primrec.fst (Primrec.const 0)))
  have hbranch (a : ℕ) : Primrec (fun v : Input =>
      Program.fetch (replaceCode v.1 (arg v.1 a)) v.2) :=
    Program.primFetch.comp (prim_replace.comp Primrec.fst (prim_arg.comp Primrec.fst (Primrec.const a)))
      Primrec.snd
  have hcoin : Primrec (fun v : Input =>
      let q := clampFraction (Fraction.unpack (arg v.1 0))
      plus (times (exactBound (Fraction.sub Fraction.one q))
        (Program.fetch (replaceCode v.1 (arg v.1 1)) v.2))
        (times (exactBound q) (Program.fetch (replaceCode v.1 (arg v.1 2)) v.2))) :=
    prim_plus.comp (prim_times.comp
      (prim_exactBound.comp (Fraction.prim_sub.comp (Primrec.const Fraction.one) hq)) (hbranch 1))
      (prim_times.comp (prim_exactBound.comp hq) (hbranch 2))
  have hs : Runs (fun g (v : Input × ℕ) =>
      times (C g (sampleIndex v.1.1 v.2, v.1.1.1.2))
        (Program.fetch (sampleChild v.1.1 v.2) v.1.2)) := by
    have hv : Primrec (fun v : Input × ℕ => v.1.1) := Primrec.fst.comp Primrec.fst
    exact Program.map₂ prim_times
      (Program.comp hC (Program.pure ((prim_sampleIndex.comp hv Primrec.snd).pair
        (Primrec.snd.comp (Primrec.fst.comp hv)))))
      (Program.pure (Program.primFetch.comp (prim_sampleChild.comp hv Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))
  refine Program.choose
    (Program.pure (Primrec.eq.comp htag (Primrec.const 0)).decide)
    (Program.pure (prim_leaf.comp Primrec.fst (prim_label.comp Primrec.fst))) ?_
  exact Program.choose (Program.pure (Primrec.eq.comp htag (Primrec.const 1)).decide)
    (Program.pure hcoin) (Program.map prim_sum (Program.listMap
      (Program.pure (Primrec.list_range.comp (prim_arity.comp Primrec.fst))) hs))

def evaluate (C : ℕ × ℕ → Bounds) (v : TreeNode) : Bounds :=
  Program.layered branches base (step C) v.2.2.2 v

theorem runs_evaluate {C : (ℕ → ℕ) → ℕ × ℕ → Bounds} (hC : Runs C) :
    Runs (fun g v => evaluate (C g) v) := by
  have h := Program.comp (Program.runs_layered (Program.pure prim_branches)
    (Program.pure prim_base) (runs_step hC)) (Program.pure (prim_code.pair Primrec.id))
  exact h

theorem leaf_spec (p : ℕ → ℕ) (C : ℕ → Bounds) (mode i b c a : ℕ)
    (hi : i < (gameOf p).k) :
    leaf ((actionCounts p, mode), i, b, c) a =
      tree C ((gameOf p).decodeOpp ((gameOf p).decodePlayer i) b)
        (.leaf ((gameOf p).decodeOpp ((gameOf p).decodePlayer i) a)) := by
  classical
  have he : ((gameOf p).decodePlayer i : ℕ) = i := Nat.mod_eq_of_lt hi
  have h := oppCode_eq_iff p ((gameOf p).decodePlayer i) b a
  rw [he] at h
  simp only [leaf, tree]
  exact congrArg exactBound (if_congr h rfl rfl)

noncomputable def meaning (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (n : ℕ) (v : TreeNode) :=
  tree (fun j => C (j, v.1.2)) ((gameOf p).decodeOpp ((gameOf p).decodePlayer v.2.1) v.2.2.1)
    ((gameOf p).decodeTreeFuel ((gameOf p).decodePlayer v.2.1) n v.2.2.2)

private theorem step_coin_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (n : ℕ)
    (mode j b c : ℕ) (table : List (TreeNode × Bounds))
    (h₁ : c % 3 = 1) :
    let v : TreeNode := ((actionCounts p, mode), j, b, c)
    (∀ d, replaceCode v d ∈ branches v →
      Same (Program.fetch (replaceCode v d) table) (meaning p C n (replaceCode v d))) →
    Same (step C v table) (meaning p C (n + 1) v) := by
  intro v ih
  have htag₁ : tag v = 1 := h₁
  have hl := ih (arg v 1) (by simp [branches, htag₁])
  have hr := ih (arg v 2) (by simp [branches, htag₁])
  have hq := clampFraction_value (arg v 0)
  have hc : value (Fraction.sub Fraction.one (clampFraction (Fraction.unpack (arg v 0)))) =
      value (ofRat (1 - clamp01 (ratOfNat (arg v 0)))) := by
    simp [Fraction.value_sub, hq, value_ofRat]
  simp only [step, Bool.cond_decide, htag₁, ite_true]
  simp only [meaning, v, Game.decodeTreeFuel, h₁, ite_true]
  exact ((Same.exactBound hc).times hl).plus ((Same.exactBound hq).times hr)

private theorem step_sample_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (n : ℕ)
    (mode j b c : ℕ) (table : List (TreeNode × Bounds))
    (h₀ : c % 3 ≠ 0) (h₁ : c % 3 ≠ 1) :
    let v : TreeNode := ((actionCounts p, mode), j, b, c)
    (∀ d, replaceCode v d ∈ branches v →
      Same (Program.fetch (replaceCode v d) table) (meaning p C n (replaceCode v d))) →
    Same (step C v table) (meaning p C (n + 1) v) := by
  intro v ih
  have htag₀ : tag v ≠ 0 := h₀
  have htag₁ : tag v ≠ 1 := h₁
  let k := (gameOf p).decodePlayer (arg v 0)
  let h := (gameOf p).decodeHist (arg v 1)
  have hk : player v = k := by
    simp only [player, v, k, Game.decodePlayer, actionCounts_length]
  have har : arity v = (actionCounts p).getD k 0 := by
    simp only [arity, hk, v]
  simp only [step, Bool.cond_decide, htag₀, htag₁, ite_false]
  simp only [meaning, v, Game.decodeTreeFuel, h₀, h₁, ite_false, tree]
  apply same_sum (List.range (arity v)) ((gameOf p).decodeAct k) Finset.univ
    (by rw [har]; exact range_act_perm p k)
  intro a ha
  have ha' : a < (gameOf p).nA k := by
    simpa only [har, actionCounts_getD] using List.mem_range.mp ha
  have haCode : ((gameOf p).decodeAct k a : ℕ) = a := Nat.mod_eq_of_lt ha'
  have hIdx : sampleIndex v a = canonIdx k h ((gameOf p).decodeAct k a) := by
    simp only [sampleIndex, hk, v, historyCode_spec, canonIdx, haCode, h]
  have hsub := ih (nth (arg v 2) a) (by
    simp only [branches, htag₀, htag₁, ite_false, List.mem_map]
    exact ⟨a, ha, rfl⟩)
  have hsame := (Same.refl (C (canonIdx k h ((gameOf p).decodeAct k a), mode))).times hsub
  change Same (times (C (sampleIndex v a, mode)) (Program.fetch (sampleChild v a) table)) _
  rw [hIdx]
  have haCode' : ((gameOf p).decodeAct ((gameOf p).decodePlayer (nth (c / 3) 0)) a : ℕ) = a :=
    haCode
  simpa only [sampleChild, meaning, replaceCode, k, h, v, arg, haCode'] using hsame

theorem evaluate_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (mode : ℕ)
    (i : (gameOf p).Player) (b c : ℕ) :
    Same (evaluate C ((actionCounts p, mode), i, b, c))
      (tree (fun j => C (j, mode)) ((gameOf p).decodeOpp i b)
        ((gameOf p).decodeTree i c)) := by
  let R (v : TreeNode) (A B : Bounds) := v.1.1 = actionCounts p → v.2.1 < (gameOf p).k → Same A B
  have hbase (v : TreeNode) : R v (base v) (meaning p C 0 v) := by
    rcases v with ⟨⟨sizes, m⟩, j, b', c'⟩
    intro hs hj
    change sizes = actionCounts p at hs
    subst sizes
    change Same (leaf ((actionCounts p, m), j, b', c') c') _
    rw [leaf_spec p (fun k => C (k, m)) m j b' c' c' hj]
    exact Same.refl _
  have hstep (n : ℕ) (v : TreeNode) (table : List (TreeNode × Bounds))
      (ih : ∀ b ∈ branches v, R b (Program.fetch b table) (meaning p C n b)) :
      R v (step C v table) (meaning p C (n + 1) v) := by
    rcases v with ⟨⟨sizes, m⟩, j, b', c'⟩
    intro hs hj
    change sizes = actionCounts p at hs
    subst sizes
    let v : TreeNode := ((actionCounts p, m), j, b', c')
    have hnext (d : ℕ) (hd : replaceCode v d ∈ branches v) :
        Same (Program.fetch (replaceCode v d) table) (meaning p C n (replaceCode v d)) :=
      ih _ hd rfl hj
    by_cases h₀ : c' % 3 = 0
    · have htag : tag v = 0 := h₀
      change Same (step C v table) (meaning p C (n + 1) v)
      simp only [step, Bool.cond_decide, htag, ite_true, meaning, v,
        Game.decodeTreeFuel, h₀]
      rw [leaf_spec p (fun k => C (k, m)) m j b' c' (c' / 3) hj]
      exact Same.refl _
    · by_cases h₁ : c' % 3 = 1
      · exact step_coin_spec p C n m j b' c' table h₁ hnext
      · exact step_sample_spec p C n m j b' c' table h₀ h₁ hnext
  have he := Program.layered_correct branches base (step C) (meaning p C) R hbase hstep c
    ((actionCounts p, mode), i, b, c) rfl i.isLt
  have hi : (gameOf p).decodePlayer i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  change Same _ (tree (fun j => C (j, mode))
    ((gameOf p).decodeOpp ((gameOf p).decodePlayer i) b)
    ((gameOf p).decodeTreeFuel ((gameOf p).decodePlayer i) c c)) at he
  rwa [hi] at he

end TreeNode

/-- Frozen game sizes, coordinate selector, player, and type precision. -/
abbrev EvalContext := (List ℕ × ℕ) × ℕ × ℕ

namespace EvalContext

def sizes (v : EvalContext) : List ℕ := v.1.1
def mode (v : EvalContext) : ℕ := v.1.2
def player (v : EvalContext) : ℕ := v.2.1
def precision (v : EvalContext) : ℕ := v.2.2
def opps (v : EvalContext) : List ℕ := opponents v.sizes v.player
def acts (v : EvalContext) : List ℕ := List.range (v.sizes.getD v.player 0)

theorem prim_sizes : Primrec sizes := Primrec.fst.comp Primrec.fst
theorem prim_mode : Primrec mode := Primrec.snd.comp Primrec.fst
theorem prim_player : Primrec player := Primrec.fst.comp Primrec.snd
theorem prim_precision : Primrec precision := Primrec.snd.comp Primrec.snd
theorem prim_opps : Primrec opps := prim_opponents.comp prim_sizes prim_player
theorem prim_acts : Primrec acts :=
  Primrec.list_range.comp ((Primrec.list_getD 0).comp prim_sizes prim_player)

def coordinate (v : EvalContext) (j h a : ℕ) : ℕ × ℕ :=
  (Nat.pair j (Nat.pair h a), v.mode)

theorem prim_coordinate :
    Primrec (fun v : EvalContext × ℕ × ℕ × ℕ => v.1.coordinate v.2.1 v.2.2.1 v.2.2.2) :=
  (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
    (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).pair (prim_mode.comp Primrec.fst)

def join (v : EvalContext) (a b : ℕ) : ℕ :=
  Encodable.encode ((List.range v.sizes.length).map fun j => if j = v.player then a else nth b j)

theorem prim_join : Primrec (fun v : EvalContext × ℕ × ℕ => v.1.join v.2.1 v.2.2) := by
  let Input := EvalContext × ℕ × ℕ
  have hj : Primrec (Prod.snd : Input × ℕ → ℕ) := Primrec.snd
  have hv : Primrec (fun v : Input × ℕ => v.1.1) := Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun v : Input × ℕ => v.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec (fun v : Input × ℕ => v.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.encode.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp (prim_sizes.comp Primrec.fst)))
    (Primrec₂.mk (Primrec.ite (Primrec.eq.comp hj (prim_player.comp hv)) ha (prim_nth_pair.comp hb hj))))

def extend (v : EvalContext) (h a b : ℕ) : ℕ :=
  Encodable.encode (listOf h ++ [v.join a b])

theorem prim_extend :
    Primrec (fun v : EvalContext × ℕ × ℕ × ℕ => v.1.extend v.2.1 v.2.2.1 v.2.2.2) :=
  Primrec.encode.comp (Primrec.list_append.comp
    (prim_listOf.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.list_cons.comp (prim_join.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (Primrec.const [])))

/-- The nonuniform base kernel uses one coordinate per opponent. -/
def independent (C : ℕ × ℕ → Bounds) (v : EvalContext) (h b : ℕ) : Bounds :=
  prod ((List.range v.sizes.length).map fun j =>
    bif decide (j = v.player) then exactBound Fraction.one
    else C (v.coordinate j h (nth b j % v.sizes.getD j 0)))

theorem runs_independent {C : (ℕ → ℕ) → ℕ × ℕ → Bounds} (hC : Runs C) :
    Runs (fun g (v : EvalContext × ℕ × ℕ) => independent (C g) v.1 v.2.1 v.2.2) := by
  let Input := EvalContext × ℕ × ℕ
  have hv : Primrec (fun u : Input × ℕ => u.1.1) := Primrec.fst.comp Primrec.fst
  have hj : Primrec (Prod.snd : Input × ℕ → ℕ) := Primrec.snd
  have hh : Primrec (fun u : Input × ℕ => u.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec (fun u : Input × ℕ => u.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ha := Primrec.nat_mod.comp (prim_nth_pair.comp hb hj)
    ((Primrec.list_getD 0).comp (prim_sizes.comp hv) hj)
  have he := Program.choose (Program.pure (Primrec.eq.comp hj (prim_player.comp hv)).decide)
    (Program.constant (α := Input × ℕ) (exactBound Fraction.one))
    (Program.comp hC (Program.pure (prim_coordinate.comp (hv.pair (hj.pair (hh.pair ha))))))
  exact Program.map prim_prod (Program.listMap (Program.pure
    (Primrec.list_range.comp (Primrec.list_length.comp (prim_sizes.comp Primrec.fst)))) he)

def kernel (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (v : EvalContext) (h b t : ℕ) : Bounds :=
  bif decide (t = 0) then v.independent C h b
  else bif decide (t = 1) then exactBound (Fraction.inv (Fraction.nat v.opps.length))
  else TreeNode.evaluate C (v.1, v.player, b,
    p (Nat.pair 6 (Nat.pair v.player (Nat.pair (t - 2) h))))

theorem runs_kernel {p : (ℕ → ℕ) → ℕ → ℕ} {C : (ℕ → ℕ) → ℕ × ℕ → Bounds}
    (hp : Runs p) (hC : Runs C) :
    Runs (fun g (v : EvalContext × ℕ × ℕ × ℕ) => kernel (p g) (C g) v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  let Input := EvalContext × ℕ × ℕ × ℕ
  have hv : Primrec (Prod.fst : Input → EvalContext) := Primrec.fst
  have hh : Primrec (fun v : Input => v.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun v : Input => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun v : Input => v.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hi := prim_player.comp hv
  have hkey := Primrec₂.natPair.comp (Primrec.const 6) (Primrec₂.natPair.comp hi
    (Primrec₂.natPair.comp (Primrec.nat_sub.comp ht (Primrec.const 2)) hh))
  have htree := Program.comp (TreeNode.runs_evaluate hC)
    (Program.pair (Program.pure (Primrec.fst.comp hv))
      (Program.pair (Program.pure hi) (Program.pair (Program.pure hb) (Program.readAt hp hkey))))
  have huni := prim_exactBound.comp (Fraction.prim_inv.comp (Fraction.prim_nat.comp
    (Primrec.list_length.comp (prim_opps.comp hv))))
  have hind := Program.comp (runs_independent hC) (Program.pure (hv.pair (hh.pair hb)))
  have hother := Program.choose (Program.pure (Primrec.eq.comp ht (Primrec.const 1)).decide)
    (Program.pure huni) htree
  exact Program.choose (Program.pure (Primrec.eq.comp ht (Primrec.const 0)).decide) hind hother

def likelihood (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (v : EvalContext) (h t : ℕ) : Bounds :=
  prod ((List.range (listOf h).length).map fun j =>
    v.kernel p C (Encodable.encode ((listOf h).take j)) (nth h j) t)

theorem runs_likelihood {p : (ℕ → ℕ) → ℕ → ℕ} {C : (ℕ → ℕ) → ℕ × ℕ → Bounds}
    (hp : Runs p) (hC : Runs C) :
    Runs (fun g (v : EvalContext × ℕ × ℕ) => likelihood (p g) (C g) v.1 v.2.1 v.2.2) := by
  let Input := EvalContext × ℕ × ℕ
  have hh : Primrec (fun v : Input => v.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (Prod.snd : Input × ℕ → ℕ) := Primrec.snd
  have hh' := hh.comp (Primrec.fst : Primrec (Prod.fst : Input × ℕ → Input))
  have hpre := Primrec.encode.comp (Primrec.list_take.comp hj (prim_listOf.comp hh'))
  have hterm := Program.comp (runs_kernel hp hC) (Program.pure
    ((Primrec.fst.comp Primrec.fst).pair (hpre.pair
      ((prim_nth_pair.comp hh' hj).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))
  exact Program.map prim_prod (Program.listMap (Program.pure
    (Primrec.list_range.comp (Primrec.list_length.comp (prim_listOf.comp hh)))) hterm)

def evidence (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (v : EvalContext) (h : ℕ) : Bounds :=
  widen (sum ((List.range (p (Nat.pair 5 (Nat.pair v.player v.precision)))).map fun t =>
    times (exactBound (Fraction.unpack (p (Nat.pair 4 (Nat.pair v.player t)))))
      (v.likelihood p C h t))) (Fraction.err v.precision)

theorem runs_evidence {p : (ℕ → ℕ) → ℕ → ℕ} {C : (ℕ → ℕ) → ℕ × ℕ → Bounds}
    (hp : Runs p) (hC : Runs C) :
    Runs (fun g (v : EvalContext × ℕ) => evidence (p g) (C g) v.1 v.2) := by
  let Input := EvalContext × ℕ
  have hi := prim_player.comp (Primrec.fst : Primrec (Prod.fst : Input → EvalContext))
  have hm := prim_precision.comp (Primrec.fst : Primrec (Prod.fst : Input → EvalContext))
  have hM := Program.readAt hp (Primrec₂.natPair.comp (Primrec.const 5) (Primrec₂.natPair.comp hi hm))
  have hw := Program.readAt hp (Primrec₂.natPair.comp (Primrec.const 4)
    (Primrec₂.natPair.comp (hi.comp (Primrec.fst : Primrec (Prod.fst : Input × ℕ → Input))) Primrec.snd))
  have hterm := Program.map₂ prim_times
    (Program.map (prim_exactBound.comp Fraction.prim_unpack) hw)
    (Program.comp (runs_likelihood hp hC) (Program.pure
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))
  exact Program.map₂ prim_widen
    (Program.map prim_sum (Program.listMap (Program.map Primrec.list_range hM) hterm))
    (Program.pure (Fraction.prim_err.comp hm))

def ofInput (p : ℕ → ℕ) (mode : ℕ) (i : (gameOf p).Player) (m : ℕ) : EvalContext :=
  ((actionCounts p, mode), i, m)

theorem nth_codeJoint {G : Game} (a : G.JointAction) (j : G.Player) : nth (codeJoint a) j = a j := by
  simp [nth, listOf, codeJoint]

theorem join_spec (p : ℕ → ℕ) (mode m : ℕ) (i : (gameOf p).Player)
    (a : (gameOf p).Act i) {b : ℕ} (hb : b ∈ (ofInput p mode i m).opps) :
    (ofInput p mode i m).join a b = codeJoint ((gameOf p).join i a ((gameOf p).decodeOpp i b)) := by
  have hb' : b ∈ jointCodes (actionCounts p) := (List.mem_filter.mp hb).1
  have hb'' := jointCodes_canonical p hb'
  unfold join codeJoint
  congr 1
  simp only [sizes, ofInput, actionCounts_length]
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    have hj : j < (gameOf p).k := by simpa using hj₁
    let k : (gameOf p).Player := ⟨j, hj⟩
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, player]
    change (if (k : ℕ) = i then (a : ℕ) else nth b k) =
      ((gameOf p).join i a ((gameOf p).decodeOpp i b) k : ℕ)
    by_cases hk : k = i
    · rw [hk]
      simp only [ite_true, Game.join, dite_true]
    · rw [ite_eq_right (fun h => hk (Fin.ext h)), Game.join, dite_eq_right hk]
      change nth b k = ((gameOf p).decodeJoint b k : ℕ)
      nth_rw 1 [← hb'']
      exact nth_codeJoint _ _

theorem extend_spec (p : ℕ → ℕ) (mode m : ℕ) (i : (gameOf p).Player)
    (h : (gameOf p).History) (a : (gameOf p).Act i) {b : ℕ} (hb : b ∈ (ofInput p mode i m).opps) :
    (ofInput p mode i m).extend (codeHist h) a b =
      codeHist (h ++ [(gameOf p).join i a ((gameOf p).decodeOpp i b)]) := by
  simp only [extend, join_spec p mode m i a hb, codeHist, listOf, Denumerable.ofNat_encode,
    List.map_append, List.map_cons, List.map_nil]

theorem map_finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    simp

theorem independent_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (mode m : ℕ)
    (i : (gameOf p).Player) (h : (gameOf p).History) (b : ℕ) :
    Same ((ofInput p mode i m).independent C (codeHist h) b)
      (Enclosure.kernel (I := decodeInstance p) (fun j => C (j, mode)) i 0 h
        ((gameOf p).decodeOpp i b)) := by
  classical
  let G := gameOf p
  let B (j : G.Player) := if j = i then exactBound Fraction.one
    else C (canonIdx j h (G.decodeJoint b j), mode)
  have he : Same ((ofInput p mode i m).independent C (codeHist h) b)
      (finiteProd Finset.univ B) := by
    unfold independent
    change Same (prod ((List.range (actionCounts p).length).map _)) _
    rw [actionCounts_length, ← map_finRange_val, List.map_map]
    apply same_prod (List.finRange G.k) id Finset.univ
    · simpa only [List.map_id] using range_fin_perm G.k
    · intro j _
      have hget := actionCounts_getD p j
      change Same (bif decide ((j : ℕ) = i) then exactBound Fraction.one
        else C (Nat.pair j (Nat.pair (codeHist h) (nth b j % (actionCounts p).getD j 0)), mode))
        (B j)
      rw [Bool.cond_decide]
      unfold B
      by_cases hj : j = i
      · subst j
        simp only [ite_true]
        exact Same.refl _
      · have hj' : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
        simp only [hj, hj', ite_false, canonIdx, Game.decodeJoint, Game.decodeAct, hget]
        exact Same.refl _
  apply he.trans
  change Same (finiteProd Finset.univ B)
    (finiteProd Finset.univ (fun j : G.Opp i => C (canonIdx j.1 h (G.decodeOpp i b j), mode)))
  have productEndpoints {α : Type} (s : Finset α) (F : α → Bounds) (upper : Bool) :
      value (bif upper then (finiteProd s F).2 else (finiteProd s F).1) =
        ∏ j ∈ s, value (bif upper then (F j).2 else (F j).1) := by
    rw [← Finset.prod_map_toList, finiteProd]
    generalize hs : s.toList = l
    clear hs
    induction l with
    | nil => cases upper <;> simp [prod, exactBound]
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hfold : prod (F a :: l.map F) = times (F a) (prod (l.map F)) := rfl
      rw [hfold]
      cases upper <;> simp only [times, Bool.cond_false, Bool.cond_true, Fraction.value_mul] at ih ⊢
      all_goals rw [ih]
  have hUpper (u : Bool) :
      value (bif u then (finiteProd Finset.univ B).2 else (finiteProd Finset.univ B).1) =
        value (bif u then (finiteProd Finset.univ (fun j : G.Opp i =>
          C (canonIdx j.1 h (G.decodeOpp i b j), mode))).2
        else (finiteProd Finset.univ (fun j : G.Opp i =>
          C (canonIdx j.1 h (G.decodeOpp i b j), mode))).1) := by
    rw [productEndpoints, productEndpoints, Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp only [B, ite_true, exactBound]
    cases u <;> simp only [Bool.cond_false, Bool.cond_true, Fraction.value_one, one_mul]
    all_goals
      apply Finset.prod_congr rfl
      intro j _
      simp [j.2, Game.decodeOpp, Game.decodeJoint]
  exact ⟨hUpper false, hUpper true⟩

theorem kernel_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (mode m : ℕ)
    (i : (gameOf p).Player) (h : (gameOf p).History) (b t : ℕ) :
    Same ((ofInput p mode i m).kernel p C (codeHist h) b t)
      (Enclosure.kernel (I := decodeInstance p) (fun j => C (j, mode)) i t h
        ((gameOf p).decodeOpp i b)) := by
  cases t with
  | zero => exact independent_spec p C mode m i h b
  | succ t =>
    cases t with
    | zero =>
      have he := (opponents_perm p i).length_eq
      simp only [List.length_map, Finset.length_toList, Finset.card_univ] at he
      simp only [kernel, Enclosure.kernel, ofInput, opps, sizes, player, Bool.cond_decide,
        ite_true, he]
      exact Same.refl _
    | succ t =>
      simp only [kernel, Enclosure.kernel, ofInput, player, Bool.cond_decide, Nat.succ_ne_zero,
        Nat.succ.injEq, ite_false]
      exact TreeNode.evaluate_spec p C mode i b _

theorem likelihood_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (mode m : ℕ)
    (i : (gameOf p).Player) (h : (gameOf p).History) (t : ℕ) :
    Same ((ofInput p mode i m).likelihood p C (codeHist h) t)
      (lik (I := decodeInstance p) (fun j => C (j, mode)) i t h) := by
  unfold likelihood lik
  have hlist : listOf (codeHist h) = h.map codeJoint := by
    simp [listOf, codeHist]
  rw [hlist, List.length_map, ← map_finRange_val, List.map_map]
  apply same_prod (List.finRange h.length) id Finset.univ
    (by simpa only [List.map_id] using range_fin_perm h.length)
  intro j _
  simp only [Function.comp_def, ← List.map_take, id_eq]
  have hget : nth (codeHist h) j = codeJoint (h.get j) := by
    rw [nth, hlist, List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.get_eq_getElem]
  rw [hget]
  have hb : (gameOf p).decodeOpp i (codeJoint (h.get j)) =
      (gameOf p).opp i (h.get j) := by
    funext k
    exact congrFun ((gameOf p).decodeJoint_codeJoint (h.get j)) k.1
  have hh := kernel_spec p C mode m i (h.take j) (codeJoint (h.get j)) t
  change Same _ (Enclosure.kernel (I := decodeInstance p) (fun k => C (k, mode)) i t
    (h.take j) ((gameOf p).opp i (h.get j)))
  rw [← hb]
  exact hh

theorem evidence_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (mode m : ℕ)
    (i : (gameOf p).Player) (h : (gameOf p).History) :
    Same ((ofInput p mode i m).evidence p C (codeHist h))
      (Enclosure.evidence (I := decodeInstance p) (fun j => C (j, mode)) i m h) := by
  unfold evidence Enclosure.evidence
  apply Same.widen
  apply same_sum (List.range ((decodeInstance p).tailMod i m)) id
    (Finset.range ((decodeInstance p).tailMod i m))
    (by simpa only [List.map_id] using range_nat_perm ((decodeInstance p).tailMod i m))
  intro t _
  exact (Same.exactBound (by simp [value_ofRat, decodeInstance, ofInput, player])).times
    (likelihood_spec p C mode m i h t)

end EvalContext

namespace Bellman

abbrev Node := EvalContext × ℕ
abbrev Table := List (Node × Bounds)

def branches (v : Node) : List Node :=
  v.1.acts.flatMap fun a => v.1.opps.map fun b => (v.1, v.1.extend v.2 a b)

theorem prim_branches : Primrec branches := by
  let Input := Node × ℕ
  have hv : Primrec (fun v : Input => v.1.1) := Primrec.fst.comp Primrec.fst
  have hu : Primrec (fun v : Input × ℕ => v.1.1.1) := hv.comp Primrec.fst
  have hh : Primrec (fun v : Input × ℕ => v.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec (fun v : Input × ℕ => v.1.2) := Primrec.snd.comp Primrec.fst
  exact Primrec.list_flatMap (EvalContext.prim_acts.comp Primrec.fst) (Primrec₂.mk
    (Primrec.list_map (EvalContext.prim_opps.comp hv) (Primrec₂.mk
      (hu.pair (EvalContext.prim_extend.comp (hu.pair (hh.pair (ha.pair Primrec.snd))))))))

def action (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (v : Node) (F : ℕ → Bounds) (a : ℕ) : Bounds :=
  let d := instanceDiscount (p (Nat.pair 3 0))
  sum (v.1.opps.map fun b =>
    let j := v.1.join a b
    let h := v.1.extend v.2 a b
    let u := clampFraction (Fraction.unpack (p (Nat.pair 2 (Nat.pair v.1.player j))))
    plus (times (exactBound (Fraction.mul (Fraction.sub Fraction.one d) u)) (v.1.evidence p C h))
      (times (exactBound d) (F h)))

abbrev ActionInput := Node × Table × ℕ

theorem runs_action {p : (ℕ → ℕ) → ℕ → ℕ} {C : (ℕ → ℕ) → ℕ × ℕ → Bounds}
    (hp : Runs p) (hC : Runs C) :
    Runs (fun g (v : ActionInput) =>
      action (p g) (C g) v.1 (fun h => Program.fetch (v.1.1, h) v.2.1) v.2.2) := by
  let Input := ActionInput × ℕ
  have hv : Primrec (fun v : Input => v.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hh : Primrec (fun v : Input => v.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec (fun v : Input => v.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have htable : Primrec (fun v : Input => v.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hj := EvalContext.prim_join.comp (hv.pair (ha.pair Primrec.snd))
  have hg := EvalContext.prim_extend.comp (hv.pair (hh.pair (ha.pair Primrec.snd)))
  have hd := Program.map prim_instanceDiscount (Program.readAt hp (Primrec.const (α := Input) (Nat.pair 3 0)))
  have hu := Program.map (prim_clampFraction.comp Fraction.prim_unpack)
    (Program.readAt hp (Primrec₂.natPair.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (EvalContext.prim_player.comp hv) hj)))
  have hr := Program.map₂ Fraction.prim_mul
    (Program.map₂ Fraction.prim_sub (Program.constant Fraction.one) hd) hu
  have hz := Program.comp (EvalContext.runs_evidence hp hC) (Program.pure (hv.pair hg))
  have hf := Program.pure (Program.primFetch.comp (hv.pair hg) htable)
  have hterm := Program.map₂ prim_plus (Program.map₂ prim_times (Program.map prim_exactBound hr) hz)
    (Program.map₂ prim_times (Program.map prim_exactBound hd) hf)
  exact Program.map prim_sum (Program.listMap (Program.pure
    (EvalContext.prim_opps.comp (Primrec.fst.comp Primrec.fst))) hterm)

def step (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (own : Bool) (v : Node) (table : Table) : Bounds :=
  let actions := v.1.acts
  let A (a : ℕ) := action p C v (fun h => Program.fetch (v.1, h) table) a
  bif own then sum (actions.map fun a => times (C (v.1.coordinate v.1.player v.2 a)) (A a))
  else maxAll (actions.map A)

theorem runs_step {p : (ℕ → ℕ) → ℕ → ℕ} {C : (ℕ → ℕ) → ℕ × ℕ → Bounds}
    (hp : Runs p) (hC : Runs C) (own : Bool) :
    Runs (fun g (v : Node × Table) => step (p g) (C g) own v.1 v.2) := by
  have hv : Primrec (fun v : (Node × Table) × ℕ => v.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hh : Primrec (fun v : (Node × Table) × ℕ => v.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hA := Program.comp (runs_action hp hC) (Program.pure
    ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  have hcoord := Program.comp hC (Program.pure (EvalContext.prim_coordinate.comp
    (hv.pair ((EvalContext.prim_player.comp hv).pair (hh.pair Primrec.snd)))))
  have hl : Runs (fun _ (v : Node × Table) => v.1.1.acts) :=
    Program.pure (EvalContext.prim_acts.comp
    (Primrec.fst.comp (Primrec.fst : Primrec (Prod.fst : Node × Table → Node))))
  cases own
  · exact Program.map prim_maxAll (Program.listMap hl hA)
  · exact Program.map prim_sum (Program.listMap hl (Program.map₂ prim_times hcoord hA))

def floor (v : Node) : Q :=
  Fraction.mul (Fraction.inv (Fraction.nat 16))
    (fractionPower (Fraction.inv (Fraction.nat v.1.opps.length)) (listOf v.2).length)

theorem prim_floor : Primrec floor :=
  Fraction.prim_mul.comp (Primrec.const _) (prim_fractionPower.comp
    (Fraction.prim_inv.comp (Fraction.prim_nat.comp
      (Primrec.list_length.comp (EvalContext.prim_opps.comp Primrec.fst))))
    (Primrec.list_length.comp (prim_listOf.comp Primrec.snd)))

def evaluateScaled (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (own : Bool) (n : ℕ) (v : Node) : Bounds :=
  Program.layered branches (fun _ => exactBound Fraction.zero) (step p C own) n v

theorem runs_evaluateScaled {p : (ℕ → ℕ) → ℕ → ℕ} {C : (ℕ → ℕ) → ℕ × ℕ → Bounds}
    (hp : Runs p) (hC : Runs C) (own : Bool) :
    Runs (fun g (v : ℕ × Node) => evaluateScaled (p g) (C g) own v.1 v.2) := by
  have he := Program.runs_layered (α := Node) (β := Bounds)
    (children := fun _ v => branches v)
    (base := fun _ _ => exactBound Fraction.zero)
    (step := fun g v => step (p g) (C g) own v.1 v.2)
    (Program.pure prim_branches) (Program.constant (exactBound Fraction.zero)) (runs_step hp hC own)
  convert he using 3
  rfl

def evaluate (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (own : Bool) (n : ℕ) (v : Node) : Bounds :=
  ratio (evaluateScaled p C own n v) (v.1.evidence p C v.2) (floor v)

theorem runs_evaluate {p : (ℕ → ℕ) → ℕ → ℕ} {C : (ℕ → ℕ) → ℕ × ℕ → Bounds}
    (hp : Runs p) (hC : Runs C) (own : Bool) :
    Runs (fun g (v : ℕ × Node) => evaluate (p g) (C g) own v.1 v.2) := by
  let A := ℕ × Node
  have hn := runs_evaluateScaled hp hC own
  have hz : Runs (fun g (v : A) => v.2.1.evidence (p g) (C g) v.2.2) :=
    Program.comp (EvalContext.runs_evidence hp hC)
      (Program.pure (Primrec.snd : Primrec (Prod.snd : A → Node)))
  have hf : Runs (fun _ (v : A) => floor v.2) := Program.pure (prim_floor.comp Primrec.snd)
  have he := Program.map prim_ratio (Program.pair hn (Program.pair hz hf))
  convert he using 3
  rfl

theorem action_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (mode m : ℕ)
    (i : (gameOf p).Player) (h : (gameOf p).History) (a : (gameOf p).Act i)
    (F : ℕ → Bounds) (f : (gameOf p).History → Bounds)
    (hF : ∀ b ∈ (EvalContext.ofInput p mode i m).opps,
      Same (F ((EvalContext.ofInput p mode i m).extend (codeHist h) a b))
        (f (h ++ [(gameOf p).join i a ((gameOf p).decodeOpp i b)]))) :
    Same (action p C (EvalContext.ofInput p mode i m, codeHist h) F a)
      (Enclosure.action (I := decodeInstance p) (fun j => C (j, mode)) i m h f a) := by
  unfold action Enclosure.action
  apply same_sum (opponents (actionCounts p) i) ((gameOf p).decodeOpp i) Finset.univ
    (opponents_perm p i)
  intro b hb
  let j := (gameOf p).join i a ((gameOf p).decodeOpp i b)
  let d := instanceDiscount (p (Nat.pair 3 0))
  let v := EvalContext.ofInput p mode i m
  have hd : value d = value (ofRat (gameOf p).δ) := by rw [value_ofRat, instanceDiscount_value]
  have hu : value (clampFraction (Fraction.unpack (p (Nat.pair 2 (Nat.pair i (v.join a b)))))) =
      value (ofRat ((gameOf p).u i j)) := by
    rw [EvalContext.join_spec p mode m i a hb, clampFraction_value]
    rfl
  have hr : value (Fraction.mul (Fraction.sub Fraction.one d)
      (clampFraction (Fraction.unpack (p (Nat.pair 2 (Nat.pair i (v.join a b))))))) =
      value (ofRat ((1 - (gameOf p).δ) * (gameOf p).u i j)) := by
    simp [Fraction.value_mul, Fraction.value_sub, hu, hd, value_ofRat]
  have hz := EvalContext.evidence_spec p C mode m i (h ++ [j])
  have hg := EvalContext.extend_spec p mode m i h a hb
  have hc := (Same.exactBound hd).times (hF b hb)
  rw [← hg] at hz
  exact ((Same.exactBound hr).times hz).plus hc

noncomputable def scaled (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (mode m : ℕ) (i : (gameOf p).Player)
    (own : Bool) (n : ℕ) (h : (gameOf p).History) : Bounds :=
  bif own then ownScaled (I := decodeInstance p) (fun j => C (j, mode)) i m n h
  else optScaled (I := decodeInstance p) (fun j => C (j, mode)) i m n h

theorem step_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (mode m n : ℕ)
    (i : (gameOf p).Player) (h : (gameOf p).History) (own : Bool) (table : Table)
    (ih : ∀ a ∈ (EvalContext.ofInput p mode i m).acts,
      ∀ b ∈ (EvalContext.ofInput p mode i m).opps,
      Same (Program.fetch (EvalContext.ofInput p mode i m,
        (EvalContext.ofInput p mode i m).extend (codeHist h) a b) table)
        (scaled p C mode m i own n
          (h ++ [(gameOf p).join i ((gameOf p).decodeAct i a) ((gameOf p).decodeOpp i b)]))) :
    Same (step p C own (EvalContext.ofInput p mode i m, codeHist h) table)
      (scaled p C mode m i own (n + 1) h) := by
  let v := EvalContext.ofInput p mode i m
  have hp : (v.acts.map ((gameOf p).decodeAct i)).Perm
      (Finset.univ : Finset ((gameOf p).Act i)).toList := range_act_perm p i
  have ha (a : ℕ) (ham : a ∈ v.acts) : ((gameOf p).decodeAct i a : ℕ) = a := by
    have hl := List.mem_range.mp ham
    change a < (actionCounts p).getD i 0 at hl
    rw [actionCounts_getD] at hl
    exact Nat.mod_eq_of_lt hl
  have hA (a : ℕ) (ham : a ∈ v.acts) :=
    action_spec p C mode m i h ((gameOf p).decodeAct i a)
      (fun h => Program.fetch (v, h) table) (scaled p C mode m i own n) (by
        intro b hb
        rw [ha a ham]
        exact ih a ham b hb)
  have hA' (a : ℕ) (ham : a ∈ v.acts) :
      Same (action p C (v, codeHist h) (fun h => Program.fetch (v, h) table) a)
        (Enclosure.action (I := decodeInstance p) (fun j => C (j, mode)) i m h
          (scaled p C mode m i own n) ((gameOf p).decodeAct i a)) := by
    have he := hA a ham
    rw [ha a ham] at he
    exact he
  cases own with
  | false =>
    change Same (maxAll (v.acts.map _)) (maxAll
      ((Finset.univ : Finset ((gameOf p).Act i)).toList.map
        (Enclosure.action (I := decodeInstance p) (fun j => C (j, mode)) i m h
          (scaled p C mode m i false n))))
    exact same_maxAll v.acts ((gameOf p).decodeAct i) _ hp hA'
  | true =>
    change Same (sum (v.acts.map _)) (finiteSum (Finset.univ : Finset ((gameOf p).Act i))
      (fun a => times (C (canonIdx i h a, mode))
        (Enclosure.action (I := decodeInstance p) (fun j => C (j, mode)) i m h
          (scaled p C mode m i true n) a)))
    apply same_sum v.acts ((gameOf p).decodeAct i) Finset.univ hp
    intro a ham
    have hc : v.coordinate i (codeHist h) a = (canonIdx i h ((gameOf p).decodeAct i a), mode) := by
      simp only [EvalContext.coordinate, canonIdx, ha a ham]
      rfl
    change Same (times (C (v.coordinate i (codeHist h) a))
      (action p C (v, codeHist h) (fun h => Program.fetch (v, h) table) a))
      (times (C (canonIdx i h ((gameOf p).decodeAct i a), mode))
        (Enclosure.action (I := decodeInstance p) (fun j => C (j, mode)) i m h
          (scaled p C mode m i true n) ((gameOf p).decodeAct i a)))
    rw [hc]
    exact (Same.refl (C (canonIdx i h ((gameOf p).decodeAct i a), mode))).times (hA' a ham)

theorem layered_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (mode m n : ℕ)
    (i : (gameOf p).Player) (h : (gameOf p).History) (own : Bool) :
    Same (Program.layered branches (fun _ => exactBound Fraction.zero) (step p C own) n
      (EvalContext.ofInput p mode i m, codeHist h)) (scaled p C mode m i own n h) := by
  let v := EvalContext.ofInput p mode i m
  let R (u : Node) (A B : Bounds) := u.1 = v →
    u.2 = codeHist ((gameOf p).decodeHist u.2) → Same A B
  let F (k : ℕ) (u : Node) := scaled p C mode m i own k ((gameOf p).decodeHist u.2)
  have hbase (u : Node) : R u (exactBound Fraction.zero) (F 0 u) := by
    intro _ _
    cases own <;> exact Same.refl _
  have hstep (k : ℕ) (u : Node) (T : Table)
      (ih : ∀ b ∈ branches u, R b (Program.fetch b T) (F k b)) :
      R u (step p C own u T) (F (k + 1) u) := by
    rcases u with ⟨env, g⟩
    intro henv hg
    change env = v at henv
    subst env
    let h' := (gameOf p).decodeHist g
    change g = codeHist h' at hg
    have hh : (gameOf p).decodeHist g = h' := rfl
    change Same (step p C own (v, g) T) (scaled p C mode m i own (k + 1) h')
    rw [hg]
    apply step_spec
    intro a ha b hb
    let b' := (gameOf p).decodeOpp i b
    let a' := (gameOf p).decodeAct i a
    have ha' : (a' : ℕ) = a := by
      have hl := List.mem_range.mp ha
      change a < (actionCounts p).getD i 0 at hl
      rw [actionCounts_getD] at hl
      exact Nat.mod_eq_of_lt hl
    have he := EvalContext.extend_spec p mode m i h' a' hb
    rw [ha'] at he
    have hmem : (v, v.extend g a b) ∈ branches (v, g) := by
      exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
    have hcode : v.extend g a b = codeHist (h' ++ [(gameOf p).join i a' b']) :=
      (congrArg (fun z => v.extend z a b) hg).trans he
    have hdec : (gameOf p).decodeHist (v.extend g a b) = h' ++ [(gameOf p).join i a' b'] := by
      rw [hcode, Game.decodeHist_codeHist]
    have hh' := ih _ hmem rfl (by rw [hdec]; exact hcode)
    change Same (Program.fetch (v, v.extend g a b) T)
      (scaled p C mode m i own k ((gameOf p).decodeHist (v.extend g a b))) at hh'
    rw [hdec, hg] at hh'
    exact hh'
  have he := Program.layered_correct branches (fun _ => exactBound Fraction.zero)
    (step p C own) F R hbase hstep n (v, codeHist h)
  simpa only [F, Game.decodeHist_codeHist] using
    he rfl (by rw [Game.decodeHist_codeHist])

theorem floor_spec (p : ℕ → ℕ) (mode m : ℕ) (i : (gameOf p).Player)
    (h : (gameOf p).History) :
    value (floor (EvalContext.ofInput p mode i m, codeHist h)) =
      value (evidenceFloor (decodeInstance p) i h) := by
  have he := (opponents_perm p i).length_eq
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at he
  simp only [floor, evidenceFloor, EvalContext.ofInput, EvalContext.opps, EvalContext.sizes,
    EvalContext.player, he, Fraction.value_mul, Fraction.value_inv, Fraction.value_nat,
    value_fractionPower, value_ofRat, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  simp only [listOf, codeHist, Denumerable.ofNat_encode, List.length_map, one_div, Nat.cast_ofNat]
  rfl

theorem evaluate_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (mode m n : ℕ)
    (i : (gameOf p).Player) (h : (gameOf p).History) (own : Bool) :
    Same (evaluate p C own n (EvalContext.ofInput p mode i m, codeHist h))
      (bif own then Enclosure.own (I := decodeInstance p) (fun j => C (j, mode)) i m n h
      else opt (I := decodeInstance p) (fun j => C (j, mode)) i m n h) := by
  have he := (layered_spec p C mode m n i h own).ratio
    (EvalContext.evidence_spec p C mode m i h) (floor_spec p mode m i h)
  cases own <;> exact he

end Bellman

def prepareQuery (v : List ℕ × EvaluationQuery) : ℕ × Bellman.Node :=
  (v.2.2.2.1, ((v.1, v.2.2.2.2.2), v.2.1 % v.1.length, v.2.2.2.2.1),
    historyCode v.1 v.2.2.1)

theorem prim_prepareQuery : Primrec prepareQuery := by
  let Input := List ℕ × EvaluationQuery
  have hs : Primrec (Prod.fst : Input → List ℕ) := Primrec.fst
  have hv : Primrec (Prod.snd : Input → EvaluationQuery) := Primrec.snd
  have hi := Primrec.fst.comp hv
  have ht := Primrec.snd.comp (Primrec.snd.comp hv)
  have hn := Primrec.fst.comp ht
  have hm := Primrec.fst.comp (Primrec.snd.comp ht)
  have hmode := Primrec.snd.comp (Primrec.snd.comp ht)
  have hh := Primrec.fst.comp (Primrec.snd.comp hv)
  exact hn.pair (((hs.pair hmode).pair
    ((Primrec.nat_mod.comp hi (Primrec.list_length.comp hs)).pair hm)).pair
    (prim_historyCode.comp hs hh))

def evalProgram (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (own : Bool) (v : EvaluationQuery) : Bounds :=
  let w := prepareQuery (actionCounts p, v)
  Bellman.evaluate p C own w.1 w.2

theorem runs_evalProgram {p : (ℕ → ℕ) → ℕ → ℕ} {C : (ℕ → ℕ) → ℕ × ℕ → Bounds}
    (hp : Runs p) (hC : Runs C) (own : Bool) :
    Runs (fun g v => evalProgram (p g) (C g) own v) := by
  have hs := Program.comp (runs_actionCounts hp) (Program.constant (α := EvaluationQuery) 0)
  have h := Program.comp (Bellman.runs_evaluate hp hC own)
    (Program.map prim_prepareQuery (Program.pair hs (Program.pure Primrec.id)))
  exact h

theorem evalProgram_spec (p : ℕ → ℕ) (C : ℕ × ℕ → Bounds) (own : Bool)
    (v : EvaluationQuery) :
    Same (evalProgram p C own v)
      (bif own then evaluateOwn p (fun j => C (j, v.2.2.2.2)) v
      else evaluateOpt p (fun j => C (j, v.2.2.2.2)) v) := by
  have he := Bellman.evaluate_spec p C v.2.2.2.2 v.2.2.2.1 v.2.2.1
    ((gameOf p).decodePlayer v.1) ((gameOf p).decodeHist v.2.1) own
  change Same (evalProgram p C own v)
    (bif own then Enclosure.own (I := decodeInstance p) (fun j => C (j, v.2.2.2.2))
      ((gameOf p).decodePlayer v.1) v.2.2.2.1 v.2.2.1 ((gameOf p).decodeHist v.2.1)
    else opt (I := decodeInstance p) (fun j => C (j, v.2.2.2.2))
      ((gameOf p).decodePlayer v.1) v.2.2.2.1 v.2.2.1 ((gameOf p).decodeHist v.2.1))
  simpa only [evalProgram, prepareQuery, actionCounts_length, historyCode_spec, EvalContext.ofInput,
    Game.decodePlayer] using he

def codedPointBounds (g : ℕ → ℕ) (v : ℕ × ℕ) : Bounds :=
  evalProgram (evenPart g) (fun u => point (oddPart g) u.1 u.2) false (pointQuery v)

theorem runs_codedPointBounds : Runs codedPointBounds := by
  have hp := Program.readAt Program.read
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
  have h := Program.comp (runs_evalProgram hp runs_point false) (Program.pure prim_pointQuery)
  exact h

theorem codedPointBounds_spec (g : ℕ → ℕ) (v : ℕ × ℕ) :
    Same (codedPointBounds g v) (pointBounds g v) :=
  evalProgram_spec (evenPart g) (fun u => point (oddPart g) u.1 u.2) false (pointQuery v)

def codedGap (r : ℕ → ℕ) (k : ℕ) : Q :=
  let b := boxQuery k
  let C := fun u : ℕ × ℕ => box u.2 u.1
  let lo := (evalProgram (tailStream r) C false b).1
  let hi := (evalProgram (tailStream r) C true b).2
  Fraction.sub (Fraction.sub lo hi)
    (fractionPower (instanceDiscount (r (Nat.pair 3 0 + 1))) b.2.2.1)

theorem runs_codedGap : Runs codedGap := by
  have hp := Program.readAt Program.read Primrec.succ
  have hb : Runs (fun _ (v : ℕ × ℕ) => box v.2 v.1) :=
    Program.pure (prim_box.comp Primrec.snd Primrec.fst)
  have hq := Program.pure prim_boxQuery
  have ho := Program.map (Primrec.fst : Primrec (Prod.fst : Bounds → Q))
    (Program.comp (runs_evalProgram hp hb false) hq)
  have hw := Program.map (Primrec.snd : Primrec (Prod.snd : Bounds → Q))
    (Program.comp (runs_evalProgram hp hb true) hq)
  have hdRead : Runs (fun r (_ : ℕ) => r (Nat.pair 3 0 + 1)) :=
    Program.readAt Program.read (Primrec.const (α := ℕ) (Nat.pair 3 0 + 1))
  have hd := Program.map₂ prim_fractionPower (Program.map prim_instanceDiscount hdRead)
    (Program.pure ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp prim_boxQuery))
  have h := Program.map₂ Fraction.prim_sub (Program.map₂ Fraction.prim_sub ho hw) hd
  exact h

theorem codedGap_spec (r : ℕ → ℕ) (k : ℕ) : value (codedGap r k) = value (candidateGap r k) := by
  have ho := (evalProgram_spec (tailStream r) (fun u => box u.2 u.1) false (boxQuery k)).1
  have hw := (evalProgram_spec (tailStream r) (fun u => box u.2 u.1) true (boxQuery k)).2
  simp only [codedGap, Fraction.value_sub, ho, hw, value_fractionPower]
  rw [show r (Nat.pair 3 0 + 1) = tailStream r (Nat.pair 3 0) from rfl, instanceDiscount_value]
  simp only [candidateGap, lowerGap, evaluateOpt, evaluateOwn, boxQuery, Fraction.value_sub,
    value_ofRat, Rat.cast_pow]
  rfl

theorem complete : UTreeStatement :=
  assemble (runs_enumerate runs_codedGap codedGap_spec) runs_codedPointBounds codedPointBounds_spec

end Enclosure

end Proof

theorem main_result : UTreeStatement := Proof.Enclosure.complete

end P4.TreeReduction
