import Library.P4.Definitions

/-!
# P4 — Targets

One `def <Name>Statement : Prop` per Lean-mandatory obligation of `P4_LOCK.md` §8.2.
No proofs.  Where the contract leaves the truth value open (totality, U, H, the B cells, the
R comparison, C), both the positive statement and its §6 replacement are given.

Naming: `…Statement` is the positive form; `…FailureStatement` is its negative form;
`…ReplacementStatement c` is what §6 demands after a failure, relative to a calibration problem
`c.problem` taken from the closed catalogue `P4.Cal` (standard problems defined without reference
to games or solutions, so a target can never be instantiated with the problem it classifies).

Throughout, `≤W` is `P4.WeihrauchReducible`: two oracle codes, one call, postprocessing sees the
input, every valid returned name must work, and the queried instance must have a solution.

No empty-class win (contract §1, last bullet).  Every negative statement is phrased so that an
instance without solutions cannot prove it: non-reducibility is `≰W` (no reduction even from the
instances that have a solution), non-computability is stated on `Problem.onNonempty`, and a
"computable instance without computable solution" must have a solution.  On a total problem these
coincide with the plain negations.  Totality of each domain is a separate target, and each domain
has the §1 fallback pair (selection on the nonempty promise, decision of emptiness).
-/

namespace P4

/-! ## S — semantics and bounds (§1) -/

/-- §1: `Z ≥ (1/16) |A_{-i}|^{-|h|}` for every valid instance, profile, player and history. -/
def SEvidenceNoiseBoundStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History),
    (1 / 16 : ℝ) * ((Fintype.card (I.G.OppAction i) : ℝ)⁻¹) ^ h.length ≤ I.Z x i h

/-- §1: `Z ≥ (1/16) L_{i,0}^x(h)` for every valid instance, profile, player and history. -/
def SEvidencePeerBoundStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History),
    (1 / 16 : ℝ) * I.lik x i 0 h ≤ I.Z x i h

/-- Every kernel is a probability distribution over joint opponent actions. -/
def SKernelStatement : Prop :=
  ∀ (I : Instance) (x : Profile I.G) (i : I.G.Player) (t : ℕ) (h : I.G.History),
    (∀ b, 0 ≤ I.kernel x i t h b) ∧ ∑ b, I.kernel x i t h b = 1

/-- The posterior is a probability distribution over types and the predictive a probability
distribution over joint opponent actions, at every history of every valid instance. -/
def SPosteriorStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History),
    (∀ t, 0 ≤ I.posterior x i h t) ∧ HasSum (fun t => I.posterior x i h t) 1 ∧
    (∀ b, 0 ≤ I.pred x i h b) ∧ ∑ b, I.pred x i h b = 1

/-- Chain rule / intervention semantics: the evidence after one more round factors through the
predictive of the opponents' action only; the own action `a` contributes no likelihood factor
(actual peer mass is preserved under counterfactual own actions). -/
def SInterventionStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (a : I.G.Act i) (b : I.G.OppAction i),
    I.Z x i (h ++ [I.G.join i a b]) = I.Z x i h * I.pred x i h b

/-- The value is a real number in `[0,1]`, the truncations increase to it, and the truncation
error at horizon `N` is at most `δ^N` (tail estimate with explicit constant). -/
def SValueStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (ρ : Strategy I.G i)
    (h : I.G.History),
    ∃ v : ℝ, I.V x i ρ h = ((v : ℝ) : EReal) ∧ 0 ≤ v ∧ v ≤ 1 ∧
      ∀ N : ℕ, I.VN x i ρ N h ≤ I.VN x i ρ (N + 1) h ∧ I.VN x i ρ N h ≤ v ∧
        v - I.VN x i ρ N h ≤ (I.G.δ : ℝ) ^ N

/-- The deviation gap is a real number in `[0,1]`, and `d ≤ ε` is equivalent to: no behavioral
continuation whatsoever gains more than `ε`. -/
def SGapStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History),
    (∃ g : ℝ, I.d x i h = ((g : ℝ) : EReal) ∧ 0 ≤ g ∧ g ≤ 1) ∧
    ∀ ε : ℝ, (I.d x i h ≤ ((ε : ℝ) : EReal) ↔
      ∀ ρ : Strategy I.G i, I.V x i ρ h ≤ I.V x i (x i) h + ((ε : ℝ) : EReal))

/-- §1: `D_0 ⊆ D_1 ⊆ MAIN`. -/
def SDomainInclusionStatement : Prop := D 0 ⊆ D 1 ∧ D 1 ⊆ MAIN

/-- Adequacy of the representations: every instance has a name, every profile has a name, and
names of profiles and of tables determine their points. -/
def SRepresentationStatement : Prop :=
  (∀ I : Instance, ∃ p, decodeInstance p = I) ∧
  (∀ G : Game, (profileRep G).Surjective ∧ (profileRep G).SingleValued) ∧
  tableRep.SingleValued

/-- Adequacy of the machine model: on a computable stream every oracle code computes a partial
recursive function, and every partial recursive function is computed by an oracle code
(independently of the stream). -/
def SOracleCodeStatement : Prop :=
  (∀ (c : OCode) (g : ℕ → ℕ), Computable g → Nat.Partrec (c.eval g)) ∧
  (∀ f : ℕ →. ℕ, Nat.Partrec f → ∃ c : OCode, ∀ g, c.eval g = f)

/-- `≤W` is a preorder (composition of one-call reductions is a one-call reduction). -/
def SWeihrauchPreorderStatement : Prop :=
  (∀ P : Problem, P.Total → P ≤W P) ∧ (∀ P Q R : Problem, P ≤W Q → Q ≤W R → P ≤W R)

/-- The nonempty promise is harmless on total problems and never empty-handed: `onNonempty` is
total, and it is the problem itself when the problem is total.  (So `≰W` is plain `¬ ≤W` on total
problems.) -/
def SNonemptyPromiseStatement : Prop :=
  (∀ P : Problem, P.onNonempty.Total) ∧ (∀ P : Problem, P.Total → P.onNonempty = P) ∧
  (∀ P Q : Problem, P.Total → (P ≰W Q ↔ ¬ P ≤W Q))

/-- Finite use of oracle codes: a halting computation reads only finitely many entries of its
oracle, so its result is unchanged on every stream that agrees on an initial segment.  This is the
"explicit finite-query justification" behind every decoder that is an `OCode`. -/
def SOracleFiniteUseStatement : Prop :=
  ∀ (c : OCode) (g : ℕ → ℕ) (n v : ℕ), v ∈ c.eval g n →
    ∃ b : ℕ, ∀ g' : ℕ → ℕ, (∀ m, m < b → g' m = g m) → v ∈ c.eval g' n

/-- §1 one-step residual conversion with explicit constants: `r ≤ d`, and
`d(h) ≤ R / (1 - δ)` whenever `R` bounds the residual at every extension of `h` (including `h`). -/
def SResidualStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History),
    ((I.residual x i h : ℝ) : EReal) ≤ I.d x i h ∧
    ∀ R : ℝ, (∀ h' : I.G.History, h <+: h' → I.residual x i h' ≤ R) →
      I.d x i h ≤ ((R / (1 - (I.G.δ : ℝ)) : ℝ) : EReal)

/-! ## U — totality and upper bound (§2) -/

/-- U ingredient (compactness/existence): exact solutions exist on every valid instance. -/
def UExistenceZeroStatement : Prop := ∀ p ∈ MAIN, ((decodeInstance p).Sol 0).Nonempty

/-- U ingredient (finite violation witnesses): a profile outside `Sol_ε` is excluded by an open
condition on finitely many coordinates: some player, history, rational margin `η > 0` and finite
set of coordinates `(j, g, a)` such that every profile within `η` of `x` on those coordinates
still has gap strictly above `ε` at that player and history. -/
def UFiniteViolationStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ ε : ℚ, 0 ≤ ε → ∀ x : Profile I.G, x ∉ I.Sol ε →
    ∃ (i : I.G.Player) (h : I.G.History) (η : ℚ)
      (F : Finset (Σ j : I.G.Player, I.G.History × I.G.Act j)),
      0 < η ∧ ∀ y : Profile I.G,
        (∀ c ∈ F, |(y c.1).prob c.2.1 c.2.2 - (x c.1).prob c.2.1 c.2.2| ≤ ((η : ℚ) : ℝ)) →
        ((((ε : ℚ) : ℝ)) : EReal) < I.d y i h

/-- U ingredient (action deviations): at every truncation horizon every behavioral continuation
is weakly dominated by a pure one, so deviations may be searched over actions. -/
def UDeterministicDeviationStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (N : ℕ)
    (ρ : Strategy I.G i), ∃ π : Strategy I.G i, π.IsPure ∧ I.VN x i ρ N h ≤ I.VN x i π N h

/-- U (totality): every valid instance name in MAIN has a solution, for every rational
`0 ≤ ε ≤ e`, zero included.  No existence promise on the input. -/
def UTotalityStatement : Prop :=
  ∀ p ∈ MAIN, ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → ((decodeInstance p).Sol ε).Nonempty

/-- U (reduction): `Sol_ε ≤W WKL` on MAIN, uniformly in the rational tolerance `0 ≤ ε ≤ e`
(the tolerance is part of the input; `ε = 0` is included). -/
def UReductionStatement : Prop := SolProblemU MAIN ≤W WKL

/-- U ingredient (effective closed-set/tree construction with decoding): the reduction of
`UReductionStatement` in the explicit tree form, together with completeness of the coding: every
solution profile is decoded from some infinite path of the constructed tree. -/
def UTreeConstructionStatement : Prop :=
  ∃ H K : OCode, ReducesVia H K (SolProblemU MAIN) WKL ∧
    ∀ r ∈ (SolProblemU MAIN).dom, ∀ t, Realizes H r t →
      ∀ x ∈ (decodeInstance (tailStream r)).Sol (epsOf r),
        ∃ q' ∈ WKL.sol t, ∃ q, Realizes K (pairStream r q') q ∧
          NamesProfile (decodeInstance (tailStream r)).G q x

/-- U ingredient (posterior division bound, explicit modulus): if two profiles induce kernels
within `η` of each other along `h` (all types, all prefixes of `h` including `h`), then their
posteriors and predictives at `h` differ by at most `16 (2|h|+1) |A_{-i}|^{|h|} η`.  The constant
comes from `Z ≥ (1/16) |A_{-i}|^{-|h|}`. -/
def UPosteriorModulusStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x y : Profile I.G) (i : I.G.Player) (h : I.G.History) (η : ℝ),
    (∀ (t s : ℕ), s ≤ h.length → ∀ b,
      |I.kernel x i t (h.take s) b - I.kernel y i t (h.take s) b| ≤ η) →
    (∀ t, |I.posterior x i h t - I.posterior y i h t|
      ≤ 16 * (2 * (h.length : ℝ) + 1) * (Fintype.card (I.G.OppAction i) : ℝ) ^ h.length * η) ∧
    (∀ b, |I.pred x i h b - I.pred y i h b|
      ≤ 16 * (2 * (h.length : ℝ) + 1) * (Fintype.card (I.G.OppAction i) : ℝ) ^ h.length * η)

/-- U ingredient (truncation of the type series at the supplied modulus): cutting the prior at
`M = tailMod i n` changes the evidence, and the unnormalized predictive `pred · Z`, by at most
`2^{-n}`, at every history and for every profile. -/
def UTypeTruncationStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (n : ℕ),
    (0 ≤ I.Z x i h - ∑ t ∈ Finset.range (I.tailMod i n), (I.w i t : ℝ) * I.lik x i t h) ∧
    (I.Z x i h - ∑ t ∈ Finset.range (I.tailMod i n), (I.w i t : ℝ) * I.lik x i t h
      ≤ (1 / 2 : ℝ) ^ n) ∧
    ∀ b, |I.pred x i h b * I.Z x i h
        - ∑ t ∈ Finset.range (I.tailMod i n), (I.w i t : ℝ) * I.lik x i t h * I.kernel x i t h b|
      ≤ (1 / 2 : ℝ) ^ n

/-- U ingredient (limit argument): a coordinatewise limit of `ε_n`-solutions with `ε_n → ε` is an
`ε`-solution, at all histories. -/
def ULimitClosedStatement : Prop :=
  ∀ (I : Instance), I.Valid → ∀ (ε : ℚ) (εs : ℕ → ℚ) (xs : ℕ → Profile I.G) (x : Profile I.G),
    (∀ n, xs n ∈ I.Sol (εs n)) →
    Filter.Tendsto (fun n => ((εs n : ℚ) : ℝ)) Filter.atTop (nhds ((ε : ℚ) : ℝ)) →
    (∀ (i : I.G.Player) (h : I.G.History) (a : I.G.Act i),
      Filter.Tendsto (fun n => (xs n i).prob h a) Filter.atTop (nhds ((x i).prob h a))) →
    x ∈ I.Sol ε

/-- U ingredient (alternate presentation of WKL): parallelized LLPO is equivalent to `WKL`. -/
def UWKLParLLPOStatement : Prop := (Cal.par (Cal.cfin 2)).problem ≡W WKL

/-- Failure of totality: a valid empty instance. -/
def UTotalityFailureStatement : Prop :=
  ∃ p ∈ MAIN, ∃ ε : ℚ, 0 ≤ ε ∧ ε ≤ eTol ∧ (decodeInstance p).Sol ε = ∅

/-- §1 replacement after a valid empty instance, part 1: exact degree of selection on the nonempty
promise. -/
def UNonemptySelectionReplacementStatement (ε : ℚ) (c : Cal) : Prop :=
  (SolProblem MAIN ε).onNonempty ≡W c.problem

/-- §1 replacement after a valid empty instance, part 2: exact degree of the decision problem of
emptiness on the original domain. -/
def UEmptinessReplacementStatement (ε : ℚ) (c : Cal) : Prop :=
  EmptinessProblem MAIN ε ≡W c.problem

/-- Failure of the U reduction: no reduction to WKL even from the instances that have a
solution. -/
def UReductionFailureStatement : Prop := SolProblemU MAIN ≰W WKL

/-- §6 replacement for a failed U: the actual degree on the original domain, with both reductions
to a catalogue problem. -/
def UReplacementStatement (c : Cal) : Prop := SolProblemU MAIN ≡W c.problem

/-- §6, relation of a calibration to WKL, alternative 1: equivalent. -/
def CalEquivWKLStatement (c : Cal) : Prop := c.problem ≡W WKL
/-- §6, relation of a calibration to WKL, alternative 2: strictly below. -/
def CalStrictBelowWKLStatement (c : Cal) : Prop := c.problem <W WKL
/-- §6, relation of a calibration to WKL, alternative 3: strictly above. -/
def CalStrictAboveWKLStatement (c : Cal) : Prop := WKL <W c.problem
/-- §6, relation of a calibration to WKL, alternative 4: incomparable (both nonreductions). -/
def CalIncomparableWKLStatement (c : Cal) : Prop := c.problem ≰W WKL ∧ WKL ≰W c.problem

/-! ## H — lower bound on `D_1` (§2) -/

/-- H: `WKL ≤W Sol_e` on `D_1`. -/
def HReductionStatement : Prop := WKL ≤W SolProblem (D 1) eTol

/-- H (single encoder): one pair of codes reduces WKL to `Sol_ε` on `D_1` for every rational
`ε ∈ [0, e]`; the decoder must work on every name of every `ε`-solution. -/
def HUniformEncoderStatement : Prop :=
  ∃ H K : OCode, ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → ReducesVia H K WKL (SolProblem (D 1) ε)

/-- H (index level): an ordinary computable `D_1` instance that has an `e`-solution and no
computable one. -/
def HComputableInstanceStatement : Prop :=
  (SolProblem (D 1) eTol).HasComputableInstanceWithoutComputableSolution

/-- Failure of H. -/
def HFailureStatement : Prop := WKL ≰W SolProblem (D 1) eTol

/-- §6 replacement for a failed H: the actual degree of `Sol_e` on `D_1`. -/
def HReplacementStatement (c : Cal) : Prop := SolProblem (D 1) eTol ≡W c.problem

/-- §6 replacement for a failed H, MAIN side ("if `D_1` is easier than MAIN, classify both"). -/
def HReplacementMainStatement (c : Cal) : Prop :=
  ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → SolProblem MAIN ε ≡W c.problem

/-! ## Required conclusion — MAIN versus the calibration, both ways (§2, §8.2) -/

/-- MAIN ≤ calibration, for each fixed rational `ε ∈ [0, e]` (the uniform form is
`UReductionStatement`). -/
def MainLeCalibrationStatement : Prop :=
  ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → SolProblem MAIN ε ≤W WKL

/-- calibration ≤ MAIN, for each fixed rational `ε ∈ [0, e]`. -/
def CalibrationLeMainStatement : Prop :=
  ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → WKL ≤W SolProblem MAIN ε

/-- calibration ≤ MAIN in the tolerance-uniform form. -/
def CalibrationLeMainUniformStatement : Prop := WKL ≤W SolProblemU MAIN

/-- The required iff: an arbitrary service `A` (any problem on names, hence any multivalued map
between represented spaces) solves MAIN with one call iff it solves the calibration problem with
one call. -/
def MainCalibrationIffStatement : Prop :=
  (∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → ∀ A : Problem, SolProblem MAIN ε ≤W A ↔ WKL ≤W A) ∧
  (∀ A : Problem, SolProblemU MAIN ≤W A ↔ WKL ≤W A)

/-- The same iff phrased for represented services. -/
def MainCalibrationServiceStatement : Prop :=
  ∀ (X Y : Type) (RX : RepSpace X) (RY : RepSpace Y) (A : MVProblem X Y),
    ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol →
      (SolProblem MAIN ε ≤W A.toProblem RX RY ↔ WKL ≤W A.toProblem RX RY)

/-- §6 form of the iff when the calibration is not WKL. -/
def MainCalibrationIffReplacementStatement (c : Cal) : Prop :=
  (∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → ∀ A : Problem, SolProblem MAIN ε ≤W A ↔ c.problem ≤W A) ∧
  (∀ A : Problem, SolProblemU MAIN ≤W A ↔ c.problem ≤W A)

/-! ## R — RO-total versus the calibration (§3, §8.2) -/

/-- RO-total is total (both variants; the fragment inherits it). -/
def ROTotalTotalityStatement : Prop := ROTotal.Total

/-- RO-total ≡ calibration, unrestricted variant. -/
def ROTotalCalibrationStatement : Prop := ROTotal ≡W WKL

/-- RO-total ≡ calibration, fan-in ≤ 8 fragment. -/
def ROTotal8CalibrationStatement : Prop := ROTotal8 ≡W WKL

/-- Direction `ROTotal ≤W WKL`. -/
def ROTotalLeWKLStatement : Prop := ROTotal ≤W WKL
/-- Direction `ROTotal ≤W WKL` fails. -/
def ROTotalNotLeWKLStatement : Prop := ROTotal ≰W WKL
/-- Direction `WKL ≤W ROTotal`. -/
def WKLLeROTotalStatement : Prop := WKL ≤W ROTotal
/-- Direction `WKL ≤W ROTotal` fails. -/
def WKLNotLeROTotalStatement : Prop := WKL ≰W ROTotal
/-- Direction `ROTotal8 ≤W WKL`. -/
def ROTotal8LeWKLStatement : Prop := ROTotal8 ≤W WKL
/-- Direction `ROTotal8 ≤W WKL` fails. -/
def ROTotal8NotLeWKLStatement : Prop := ROTotal8 ≰W WKL
/-- Direction `WKL ≤W ROTotal8`. -/
def WKLLeROTotal8Statement : Prop := WKL ≤W ROTotal8
/-- Direction `WKL ≤W ROTotal8` fails. -/
def WKLNotLeROTotal8Statement : Prop := WKL ≰W ROTotal8

/-- §6 replacement, unrestricted variant: exact degree relative to a catalogue problem. -/
def ROTotalReplacementStatement (c : Cal) : Prop := ROTotal ≡W c.problem
/-- §6 replacement, fan-in ≤ 8 fragment: exact degree relative to a catalogue problem. -/
def ROTotal8ReplacementStatement (c : Cal) : Prop := ROTotal8 ≡W c.problem

/-- RO-total versus MAIN (pairwise comparison, equality form), for each fixed `ε ∈ [0,e]`. -/
def ROTotalVersusMainStatement : Prop :=
  ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol →
    (ROTotal ≡W SolProblem MAIN ε) ∧ (ROTotal8 ≡W SolProblem MAIN ε)

/-! ## B — the four cells (§4) -/

/-- Totality of a cell: every instance of `D_L` has an `ε`-solution with a name. -/
def BCellTotalStatement (L : ℕ) (ε : ℚ) : Prop := (SolProblem (D L) ε).Total

/-- A valid empty instance in a cell. -/
def BCellEmptyInstanceStatement (L : ℕ) (ε : ℚ) : Prop :=
  ∃ p ∈ D L, (decodeInstance p).Sol ε = ∅

/-- Cell is computable: a uniform algorithm (this entails totality of the cell). -/
def BCellComputableStatement (L : ℕ) (ε : ℚ) : Prop := (SolProblem (D L) ε).Computable

/-- Cell is not computable: no uniform algorithm even on the instances that have a solution
(so an empty instance cannot prove it). -/
def BCellNoncomputableStatement (L : ℕ) (ε : ℚ) : Prop :=
  ¬ (SolProblem (D L) ε).onNonempty.Computable

/-- Exact degree of a cell relative to a catalogue problem (this entails totality of the cell). -/
def BCellDegreeStatement (L : ℕ) (ε : ℚ) (c : Cal) : Prop := SolProblem (D L) ε ≡W c.problem

/-- §1 fallback for a cell with an empty instance, part 1: a uniform algorithm on the nonempty
promise. -/
def BCellNonemptyComputableStatement (L : ℕ) (ε : ℚ) : Prop :=
  (SolProblem (D L) ε).onNonempty.Computable

/-- §1 fallback for a cell with an empty instance, part 1: exact degree of selection on the
nonempty promise. -/
def BCellNonemptyDegreeStatement (L : ℕ) (ε : ℚ) (c : Cal) : Prop :=
  (SolProblem (D L) ε).onNonempty ≡W c.problem

/-- §1 fallback for a cell with an empty instance, part 2: exact degree of the decision problem of
emptiness on the original domain `D_L`. -/
def BCellEmptinessDegreeStatement (L : ℕ) (ε : ℚ) (c : Cal) : Prop :=
  EmptinessProblem (D L) ε ≡W c.problem

/-- Index-level question of a negative cell, positive answer: a computable instance that has a
solution and no computable one. -/
def BCellComputableInstanceStatement (L : ℕ) (ε : ℚ) : Prop :=
  (SolProblem (D L) ε).HasComputableInstanceWithoutComputableSolution

/-- Index-level question of a negative cell, negative answer: every computable instance that has a
solution has a computable one. -/
def BCellComputablePointsStatement (L : ℕ) (ε : ℚ) : Prop :=
  (SolProblem (D L) ε).ComputablePointsSolvable

/-- Cell `(D_0, ε = 0)`, WKL-complete form. -/
def BD0ZeroStatement : Prop := BCellDegreeStatement 0 0 Cal.wkl
/-- Cell `(D_0, ε = 0)`, computable form. -/
def BD0ZeroComputableStatement : Prop := BCellComputableStatement 0 0
/-- Cell `(D_0, ε = 0)`, intermediate form. -/
def BD0ZeroReplacementStatement (c : Cal) : Prop :=
  BCellNoncomputableStatement 0 0 ∧ BCellDegreeStatement 0 0 c

/-- Cell `(D_0, ε = 1/128)`, WKL-complete form. -/
def BD0RobustStatement : Prop := BCellDegreeStatement 0 eTol Cal.wkl
/-- Cell `(D_0, ε = 1/128)`, computable form. -/
def BD0RobustComputableStatement : Prop := BCellComputableStatement 0 eTol
/-- Cell `(D_0, ε = 1/128)`, intermediate form. -/
def BD0RobustReplacementStatement (c : Cal) : Prop :=
  BCellNoncomputableStatement 0 eTol ∧ BCellDegreeStatement 0 eTol c

/-- Cell `(D_1, ε = 0)`, WKL-complete form. -/
def BD1ZeroStatement : Prop := BCellDegreeStatement 1 0 Cal.wkl
/-- Cell `(D_1, ε = 0)`, computable form. -/
def BD1ZeroComputableStatement : Prop := BCellComputableStatement 1 0
/-- Cell `(D_1, ε = 0)`, intermediate form. -/
def BD1ZeroReplacementStatement (c : Cal) : Prop :=
  BCellNoncomputableStatement 1 0 ∧ BCellDegreeStatement 1 0 c

/-- Cell `(D_1, ε = 1/128)`, WKL-complete form. -/
def BD1RobustStatement : Prop := BCellDegreeStatement 1 eTol Cal.wkl
/-- Cell `(D_1, ε = 1/128)`, computable form. -/
def BD1RobustComputableStatement : Prop := BCellComputableStatement 1 eTol
/-- Cell `(D_1, ε = 1/128)`, intermediate form. -/
def BD1RobustReplacementStatement (c : Cal) : Prop :=
  BCellNoncomputableStatement 1 eTol ∧ BCellDegreeStatement 1 eTol c

/-- Row comparison at tolerance `ε`: equivalence of `D_0` and `D_1`. -/
def BRowEquivStatement (ε : ℚ) : Prop := SolProblem (D 0) ε ≡W SolProblem (D 1) ε
/-- Row comparison at tolerance `ε`: strict separation (`<W` uses the genuine `≰W`). -/
def BRowStrictStatement (ε : ℚ) : Prop := SolProblem (D 0) ε <W SolProblem (D 1) ε
/-- Column comparison on `D_L`: equivalence of `ε = 0` and `ε = e`. -/
def BColEquivStatement (L : ℕ) : Prop := SolProblem (D L) eTol ≡W SolProblem (D L) 0
/-- Column comparison on `D_L`: strict separation. -/
def BColStrictStatement (L : ℕ) : Prop := SolProblem (D L) eTol <W SolProblem (D L) 0

/-- Row comparison when a cell has an empty instance: equivalence on the nonempty promises. -/
def BRowNonemptyEquivStatement (ε : ℚ) : Prop :=
  (SolProblem (D 0) ε).onNonempty ≡W (SolProblem (D 1) ε).onNonempty
/-- Row comparison when a cell has an empty instance: strict separation on the nonempty
promises. -/
def BRowNonemptyStrictStatement (ε : ℚ) : Prop :=
  (SolProblem (D 0) ε).onNonempty <W (SolProblem (D 1) ε).onNonempty
/-- Column comparison when a cell has an empty instance: equivalence on the nonempty promises. -/
def BColNonemptyEquivStatement (L : ℕ) : Prop :=
  (SolProblem (D L) eTol).onNonempty ≡W (SolProblem (D L) 0).onNonempty
/-- Column comparison when a cell has an empty instance: `ε = e` strictly below `ε = 0`. -/
def BColNonemptyStrictStatement (L : ℕ) : Prop :=
  (SolProblem (D L) eTol).onNonempty <W (SolProblem (D L) 0).onNonempty
/-- Column comparison when a cell has an empty instance: `ε = 0` strictly below `ε = e` (possible
only because the two nonempty promises differ). -/
def BColNonemptyReverseStrictStatement (L : ℕ) : Prop :=
  (SolProblem (D L) 0).onNonempty <W (SolProblem (D L) eTol).onNonempty
/-- Column comparison when a cell has an empty instance: incomparable, both nonreductions. -/
def BColNonemptyIncomparableStatement (L : ℕ) : Prop :=
  SolProblem (D L) eTol ≰W SolProblem (D L) 0 ∧ SolProblem (D L) 0 ≰W SolProblem (D L) eTol

/-- §4 parameter extension, pointwise degrees: the robust `D_1` lower bound for every rational
`0 < δ < 1`, same `e`, same sample cap. -/
def BDeltaPointwiseStatement : Prop :=
  ∀ δ : ℚ, 0 < δ → δ < 1 → WKL ≤W SolProblem (Dδ 1 δ) eTol

/-- §4 parameter extension, uniform encoder in `δ`: one pair of codes, receiving a code of `δ`
in front of the tree name. -/
def BDeltaUniformStatement : Prop :=
  ∃ H K : OCode, ∀ c : ℕ, 0 < ratOfNat c → ratOfNat c < 1 →
    ∀ p ∈ WKL.dom, ∃ p', Realizes H (consStream c p) p' ∧ p' ∈ Dδ 1 (ratOfNat c) ∧
      ((SolProblem (Dδ 1 (ratOfNat c)) eTol).sol p').Nonempty ∧
      ∀ q' ∈ (SolProblem (Dδ 1 (ratOfNat c)) eTol).sol p',
        ∃ q, Realizes K (pairStream (consStream c p) q') q ∧ q ∈ WKL.sol p

/-- §4 parameter extension, negative answer: an exceptional discount. -/
def BDeltaFailureStatement : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧ ¬ WKL ≤W SolProblem (Dδ 1 δ) eTol

/-! ## C — constructive family and paired obstruction (§5) -/

/-- The oracle code `c` maps every `(ε, p)` with rational `0 < ε ≤ e`, `p ∈ F`, to a name of a
**single** profile that is `ε`-optimal at all histories for all players. -/
def CSolves (F : Set (ℕ → ℕ)) (c : OCode) : Prop :=
  ∀ r ∈ (SolProblemUpos F).dom, ∃ q, Realizes c r q ∧ q ∈ (SolProblemUpos F).sol r

/-- C correctness for a family `F` of instance names and an algorithm `c`: `F` contains the
required games at every discount and `c` solves `F` at every tolerance. -/
def CCorrectnessStatement (F : Set (ℕ → ℕ)) (c : OCode) : Prop :=
  CAdmissible F ∧ CSolves F c

/-- §5 C, no finite-state realization: relative to the algorithm `c` of `CCorrectnessStatement`,
a computably indexed (code `g`), pairwise distinct subfamily of `F` at `δ = 1/2` on which, for
every admissible tolerance, the profile named by the output of `c` has no finite-state behavioral
realization. -/
def CNoFiniteStateStatement (F : Set (ℕ → ℕ)) (c : OCode) : Prop :=
  ∃ (g : OCode) (idx : ℕ → ℕ → ℕ), Function.Injective idx ∧
    ∀ n : ℕ, Realizes g (fun _ => n) (idx n) ∧ idx n ∈ F ∧
      (decodeInstance (idx n)).G.δ = 1 / 2 ∧
      ∀ e : ℕ, 0 < ratOfNat e → ratOfNat e ≤ eTol →
        ∀ q, Realizes c (consStream e (idx n)) q →
          ∀ x : Profile (decodeInstance (idx n)).G,
            NamesProfile (decodeInstance (idx n)).G q x → ¬ x.FiniteState

/-- §5 X for C, third bullet: on some member of `F`, **no** profile that plays a stage Nash
equilibrium at every history (any selection of stage equilibria, in particular any constant
repetition of one) is an `e`-solution.  So `F` is not solved by solving stage games
independently. -/
def CStageIndependentFailsStatement (F : Set (ℕ → ℕ)) : Prop :=
  ∃ p ∈ F, ∀ x : Profile (decodeInstance p).G, x.IsStagewiseNash → x ∉ (decodeInstance p).Sol eTol

/-- Everything the Lean root demands of the constructive side, for the family generated by the
language `𝓛` at parameter `θ` and the algorithm `c`. -/
def CPositiveStatement (𝓛 : GenLang) (θ : Fin 𝓛.arity → ℕ) (c : OCode) : Prop :=
  CCorrectnessStatement (𝓛.Fam θ) c ∧ CNoFiniteStateStatement (𝓛.Fam θ) c ∧
  CStageIndependentFailsStatement (𝓛.Fam θ)

/-- Paired obstruction.  The hard family is generated by the **same** language (same game and
weight restrictions) at a parameter `θ'` that relaxes `θ` in exactly one coordinate; it contains
the constructive family; it has no algorithm even on the instances that have a solution; and it
has a member with an `e`-solution on which no constant profile is an `e`-solution. -/
def CObstructionStatement (𝓛 : GenLang) (θ θ' : Fin 𝓛.arity → ℕ) : Prop :=
  𝓛.Relaxes θ θ' ∧ 𝓛.Fam θ ⊆ 𝓛.Fam θ' ∧
  ¬ (SolProblemUpos (𝓛.Fam θ')).onNonempty.Computable ∧
  ∃ p ∈ 𝓛.Fam θ', ((decodeInstance p).Sol eTol).Nonempty ∧
    ∀ x : Profile (decodeInstance p).G, x.IsConstant → x ∉ (decodeInstance p).Sol eTol

/-- C with its paired obstruction, existential closure over the generator language, the two
parameters and the algorithm.  (Necessary for gate C, not sufficient: resource bounds, unbounded
description complexity, the cycle condition and the legitimacy review of the language are separate
ledger rows.) -/
def CExistenceStatement : Prop :=
  ∃ (𝓛 : GenLang) (θ θ' : Fin 𝓛.arity → ℕ) (c : OCode),
    CPositiveStatement 𝓛 θ c ∧ CObstructionStatement 𝓛 θ θ'

/-- Totality of the relaxed family, uniformly in the tolerance. -/
def CRelaxedTotalStatement (𝓛 : GenLang) (θ' : Fin 𝓛.arity → ℕ) : Prop :=
  (SolProblemUpos (𝓛.Fam θ')).Total

/-- §1 fallback for a relaxed family with an empty instance: degree of the decision problem of
emptiness on the relaxed family, at each tolerance. -/
def CRelaxedEmptinessDegreeStatement (𝓛 : GenLang) (θ' : Fin 𝓛.arity → ℕ) (c : Cal) : Prop :=
  ∀ ε : ℚ, 0 < ε → ε ≤ eTol → EmptinessProblem (𝓛.Fam θ') ε ≡W c.problem

/-- §6 replacement for C: universal impossibility.  No generator language, parameter and algorithm
meet the Lean-checkable C conditions. -/
def CImpossibilityStatement : Prop :=
  ¬ ∃ (𝓛 : GenLang) (θ : Fin 𝓛.arity → ℕ) (c : OCode), CPositiveStatement 𝓛 θ c

end P4
