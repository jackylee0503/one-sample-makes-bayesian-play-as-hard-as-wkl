import Library.P4.OneSampleSelectionIsWKLAtEverySmallTolerance
import Library.P4.SampleFreeSelectionIsComputableAtEveryTolerance

/-! # Section 2. The setting

Where the words of Section 2 are defined. The definitions are short; to judge the theorems one has to read only
them and the statements.

| Paper | Lean | File in `Library/P4/` |
|---|---|---|
| game, history, strategy, profile | `Game`, `Game.History`, `Strategy`, `Profile` | `Definitions.lean` |
| decision tree, the law of its output | `DTree`, `DTree.eval` | `Definitions.lean` |
| instance, valid instance (Definition 2.1) | `Instance`, `Instance.Valid` | `Definitions.lean` |
| `P_{i,t}(b∣h)`, likelihood, evidence `Z_i(h)` | `Instance.kernel`, `Instance.lik`, `Instance.Z` | `Definitions.lean` |
| posterior weights, prediction | `Instance.posterior`, `Instance.pred` | `Definitions.lean` |
| `V_{i,N}`, `V_i`, `V_i^*`, `Q_i^*` | `Instance.VN`, `V`, `Vstar`, `Qstar` | `Definitions.lean` |
| `ε`-optimal profiles (Definition 2.4) | `Instance.Sol ε` | `Definitions.lean` |
| name of an instance, name of a profile | `decodeInstance`, `NamesProfile` | `Definitions.lean` |
| oracle algorithm, and what it computes | `OCode`, `Realizes` | `Definitions.lean` |
| task, the task `WKL`, the task `Opt_ε(D)` | `Problem`, `WKL`, `SolProblem D ε` | `Definitions.lean` |
| reduction (Definition 2.6) | `ReducesVia`, `≤W`, `≡W` | `Definitions.lean` |

Type `0` is the truth type, type `1` the noise type, and type `t + 2` plays as the tree `I.tree i t h` says.
The classes of Definitions 2.1 and 2.2 are written out here, and it is proved that they are the classes that the
long proofs in `Library/` use. -/

namespace Paper

open P4

/-- **Definition 2.1**, second part. A standard instance: matching pennies, discount `1/2`, weights `1/8`, `1/8`, `3/4`. -/
structure Standard (I : Instance) : Prop where
  valid : I.Valid
  pennies : I.G.IsMatchingPennies (1 / 2)
  truth : ∀ i, I.w i 0 = 1 / 8
  noise : ∀ i, I.w i 1 = 1 / 8
  program : ∀ i, I.w i 2 = 3 / 4
  rest : ∀ i t, I.w i (t + 3) = 0

/-- **Definition 2.2.** No tree of a belief program, of any type, has a sample node. -/
def SampleFree (I : Instance) : Prop :=
  Standard I ∧ ∀ i n h, (I.tree i n h).sampleDepth = 0

/-- Every sample node of the tree carries a prefix of `h`, possibly `h` itself. -/
abbrev SamplesOnlyBefore {G : Game} {i : G.Player} (h : G.History) (t : DTree G i) : Prop :=
  CausalOneSampleSlice.CausalAt h t

/-- **Definition 2.2**, with `k` in place of one: every branch of the tree of the program at `h` has at most `k` sample nodes,
and all of them carry prefixes of `h`. -/
def Causal (k : ℕ) (I : Instance) : Prop :=
  Standard I ∧ ∀ i h, (I.tree i 0 h).sampleDepth ≤ k ∧ SamplesOnlyBefore h (I.tree i 0 h)

/-- The names of the instances of a class. -/
def names (C : Instance → Prop) : Set (ℕ → ℕ) := {p | C (decodeInstance p)}

/-- The task `BR_k` at the error `ε`. For `k = 0` the instances are the sample-free ones. -/
def BR (ε : ℚ) : ℕ → Problem
  | 0 => SolProblem (names SampleFree) ε
  | k + 1 => SolProblem (names (Causal (k + 1))) ε

theorem local_of_no_sample {G : Game} {i : G.Player} (h : G.History) :
    ∀ t : DTree G i, t.sampleDepth = 0 → t.Local 0 h
  | .leaf _, _ => trivial
  | .coin _ _ lo hi, H => by
    simp only [DTree.sampleDepth] at H
    exact ⟨local_of_no_sample h lo (by omega), local_of_no_sample h hi (by omega)⟩
  | .sample _ _ _, H => by simp [DTree.sampleDepth] at H

/-- The sample-free class is the one of the long proofs. -/
theorem names_sampleFree : names SampleFree = ExactCells.D00 := by
  ext p
  constructor
  · rintro ⟨s, H⟩
    exact ⟨⟨s.valid, s.pennies, s.truth, s.noise, s.program, s.rest, fun i h => local_of_no_sample h _ (H i 0 h),
      fun i h => (H i 0 h).trans_le (by norm_num)⟩, H⟩
  · rintro ⟨d, H⟩
    exact ⟨⟨d.valid, d.mp, d.w0, d.w1, d.w2, d.w_rest⟩, H⟩

/-- The one-sample causal class is the one of the long proofs. -/
theorem names_oneSampleCausal : names (Causal 1) = CausalOneSampleSlice.S_causal := by
  ext p
  constructor
  · rintro ⟨s, H⟩
    have loc := fun i h => (CausalOneSampleSlice.causalAt_iff_local_zero h _).mp (H i h).2
    exact ⟨⟨⟨s.valid, s.pennies, s.truth, s.noise, s.program, s.rest, fun i h => DTree.Local.mono (Nat.zero_le 1) (loc i h),
      fun i h => (H i h).1.trans (by norm_num)⟩, fun i h => (H i h).1⟩, fun i h => (H i h).2⟩
  · rintro ⟨⟨d, one⟩, H⟩
    exact ⟨⟨d.valid, d.mp, d.w0, d.w1, d.w2, d.w_rest⟩, fun i h => ⟨one i h, H i h⟩⟩

theorem causal_mono {k m : ℕ} (hkm : k ≤ m) : names (Causal k) ⊆ names (Causal m) :=
  fun _ ⟨s, H⟩ => ⟨s, fun i h => ⟨(H i h).1.trans hkm, (H i h).2⟩⟩

theorem causal_valid (k : ℕ) : names (Causal k) ⊆ MAIN := fun _ H => H.1.valid

/-- **Proposition 2.3(a).** -/
theorem proposition_2_3_a (I : Instance) (x : Profile I.G) (i : I.G.Player) (t : ℕ) (h : I.G.History) :
    (∀ b, 0 ≤ I.kernel x i t h b) ∧ ∑ b, I.kernel x i t h b = 1 :=
  BayesSpine.main_result.2.2.1 I x i t h

/-- **Proposition 2.3(b).** -/
theorem proposition_2_3_b (I : Instance) (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :
    (1 / 16 : ℝ) * ((Fintype.card (I.G.OppAction i) : ℝ)⁻¹) ^ h.length ≤ I.Z x i h :=
  BayesSpine.main_result.1 I v x i h

/-- **Proposition 2.3(c).** -/
theorem proposition_2_3_c (I : Instance) (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :
    (∀ t, 0 ≤ I.posterior x i h t) ∧ HasSum (fun t => I.posterior x i h t) 1 ∧
    (∀ b, 0 ≤ I.pred x i h b) ∧ ∑ b, I.pred x i h b = 1 :=
  BayesSpine.main_result.2.2.2.1 I v x i h

/-- **Proposition 2.3(d).** -/
theorem proposition_2_3_d (I : Instance) (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (a : I.G.Act i) (b : I.G.OppAction i) :
    I.Z x i (h ++ [I.G.join i a b]) = I.Z x i h * I.pred x i h b :=
  BayesSpine.main_result.2.2.2.2 I v x i h a b

/-- The numbers `O_{i,N}(h)` of the paper, by their recursion. -/
noncomputable abbrev O {I : Instance} (x : Profile I.G) (i : I.G.Player) (N : ℕ) (h : I.G.History) : ℝ := Existence.Proof.optimal x i N h

/-- **Lemma 2.5(a).** `v` is the value `V_i(ρ,h)`. -/
theorem lemma_2_5_a (I : Instance) (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (ρ : Strategy I.G i) (h : I.G.History) :
    ∃ v : ℝ, I.V x i ρ h = ((v : ℝ) : EReal) ∧ 0 ≤ v ∧ v ≤ 1 ∧
      ∀ N : ℕ, I.VN x i ρ N h ≤ I.VN x i ρ (N + 1) h ∧ I.VN x i ρ N h ≤ v ∧ v - I.VN x i ρ N h ≤ (I.G.δ : ℝ) ^ N :=
  Value.main_result.1 I v x i ρ h

/-- **Lemma 2.5(b).** No strategy exceeds `O_{i,N}(h)`, some strategy attains it, and it is within `δ^N` of `V_i^*(h)`. -/
theorem lemma_2_5_b (I : Instance) (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (N : ℕ) (h : I.G.History) :
    (∀ ρ : Strategy I.G i, I.VN x i ρ N h ≤ O x i N h) ∧ (∃ ρ : Strategy I.G i, I.VN x i ρ N h = O x i N h) ∧
    O x i N h ≤ (I.Vstar x i h).toReal ∧ (I.Vstar x i h).toReal ≤ O x i N h + (I.G.δ : ℝ) ^ N :=
  ⟨fun ρ => Existence.Proof.vn_le_optimal v x i ρ N h, Existence.Proof.optimal_attained x i N h,
    Existence.Proof.optimal_bounds v x i N h⟩

/-- **Lemma 2.5(c).** -/
theorem lemma_2_5_c (I : Instance) (v : I.Valid) (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :
    I.Vstar x i h = (((⨆ a, I.Qstar x i h a : ℝ)) : EReal) :=
  Bellman.main_result.2.1 I v x i h

end Paper
