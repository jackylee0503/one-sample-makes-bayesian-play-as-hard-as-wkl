import Library.P4.Targets
import Library.P4.Model.OracleCodes
import Library.P4.Model.WeihrauchPreorder
import Library.P4.Model.Representations
import Library.P4.Upper.Existence
import Library.P4.Upper.TreeReduction
import Library.P4.Hard.ExactCells
import Library.P4.Hard.WKLNotComputable
import Library.P4.Constructive.Registration
import Library.P4.Hard.MainHardness
import Library.P4.Hard.RobustD1Relay
import Library.P4.Constructive.PositiveSide
import Library.P4.Constructive.PairedObstruction


namespace P4.AssembledConstructive

/-!
# AssembledConstructive — gate C in closed existential form, and four sharpenings assembled from w03/w04

* `CExistenceStatement` — frozen in `Library/P4/Targets.lean`, unchanged (C.23): a generator
  language, parameters `θ`, `θ'` and an oracle code with `CPositiveStatement` and
  `CObstructionStatement`.
* `OneSampleIntervalStatement` (ST.22) — one encoder/decoder pair reduces WKL to `Sol_ε` on every
  domain between the one-sample part `D1one` of `D_1` and MAIN, at every rational
  `ε ∈ [0, 1/128]`; each of these problems reduces to WKL.
* `RobustStrongStatement` (ST.24) — strong reduction of WKL to `Sol_ε` on `D_1`, uniformly in
  `ε ∈ [0, 1/128]`: the decoder is applied to the solution name alone.
* `PairedExactStatement` (ST.25) — on `P4.PairedObstruction.HalfFam` (the Library's definition, used
  directly) one pair of codes reduces WKL to `Sol_ε` for every `ε ∈ [0, 1/128]`, and the
  tolerance-uniform problem of the registered relaxed family is Weihrauch-equivalent to WKL.
* `ExactStrongStatement` (ST.16) — strong reduction of WKL to exact selection on the sample-free
  slice `P4.ExactCells.D00` of `D_0`.

Problem-local definitions: `D1one` (a subset of the frozen `D 1`, cut out by replacing the cap `8`
of the frozen `Instance.InD.cap` by `1`, same quantifiers) and `StrongReducesVia` (the frozen
`ReducesVia` with one change: the decoder's input is `q'` instead of `pairStream p q'`).
-/

open P4
open P4.Registration.Spec.GenLangC

/-- The one-sample part of the frozen stress slice `D 1`: names in `D 1` whose (single) tree type
uses at most ONE policy sample on any branch, at every player and history.  The clause is the
frozen `Instance.InD.cap` (`∀ i h, (I.tree i 0 h).sampleDepth ≤ 8`) with `8` replaced by `1`. -/
def D1one : Set (ℕ → ℕ) :=
  {p | p ∈ D 1 ∧ ∀ (i : (decodeInstance p).G.Player) (h : (decodeInstance p).G.History),
    ((decodeInstance p).tree i 0 h).sampleDepth ≤ 1}

/-- Strong Weihrauch reducibility `P ≤sW Q` via the oracle codes `(H, K)`.  Field by field the
frozen `P4.ReducesVia`, except that the postprocessor `K` reads the returned name `q'` ALONE
(`Realizes K q' q`) instead of the pair `pairStream p q'`. -/
def StrongReducesVia (H K : OCode) (P Q : Problem) : Prop :=
  ∀ p ∈ P.dom, ∃ p', Realizes H p p' ∧ p' ∈ Q.dom ∧ (Q.sol p').Nonempty ∧
    ∀ q' ∈ Q.sol p', ∃ q, Realizes K q' q ∧ q ∈ P.sol p

/-- ST.22: one encoder/decoder pair, independent of the domain and of the tolerance, reduces WKL
to `Sol_ε` on every domain between `D1one` and MAIN, for every rational `ε ∈ [0, 1/128]`; and each
of these problems reduces to WKL. -/
def OneSampleIntervalStatement : Prop :=
  ∃ H K : OCode, ∀ D : Set (ℕ → ℕ), D1one ⊆ D → D ⊆ MAIN →
    ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol →
      ReducesVia H K WKL (SolProblem D ε) ∧ SolProblem D ε ≤W WKL

/-- ST.24: one encoder `H` and one decoder `K₀` give a strong reduction of WKL to `Sol_ε` on `D_1`
for every rational `ε ∈ [0, 1/128]`. -/
def RobustStrongStatement : Prop :=
  ∃ H K₀ : OCode, ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → StrongReducesVia H K₀ WKL (SolProblem (D 1) ε)

/-- ST.25: (i) one pair of codes reduces WKL to `Sol_ε` on `HalfFam` for every rational
`ε ∈ [0, 1/128]`; (ii) `Sol_ε` uniformly in `0 < ε ≤ 1/128` on the registered relaxed family is
Weihrauch-equivalent to WKL. -/
def PairedExactStatement : Prop :=
  (∃ H K : OCode, ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol →
    ReducesVia H K WKL (SolProblem P4.PairedObstruction.HalfFam ε)) ∧
  SolProblemUpos (L.Fam θ') ≡W WKL

/-- ST.16: strong reduction of WKL to exact selection on the sample-free slice `D00` of `D_0`. -/
def ExactStrongStatement : Prop :=
  ∃ H K₀ : OCode, StrongReducesVia H K₀ WKL (SolProblem P4.ExactCells.D00 0)

/-- C.23 ∧ ST.22 ∧ ST.24 ∧ ST.25 ∧ ST.16. -/
def AsmBStatement : Prop :=
  CExistenceStatement ∧ OneSampleIntervalStatement ∧ RobustStrongStatement ∧
  PairedExactStatement ∧ ExactStrongStatement

namespace Proof

open P4.RobustD1Relay.Proof
open P4.WeihrauchPreorder.Proof (streamCodes substitute realizes_substitute)
open P4.MainHardness.Proof (oddPart bit realizes_of_bound)
open P4.ExactCells.Proof (paired_odd)

theorem cExistence : CExistenceStatement := by
  obtain ⟨c, hpos, _⟩ := P4.PositiveSide.main_result.1
  exact ⟨L, θ, θ', c, hpos, P4.PairedObstruction.main_result.1⟩

theorem relayCodes :
    ∃ H K : OCode, (∀ p, Realizes H p (Enc.encoder p)) ∧
      (∀ g, Realizes K g (Enc.decoder g)) := by
  obtain ⟨H, hH⟩ := realizes_of_bound Enc.onListsEncoder Enc.primEncodeBound Enc.encoder_agree
  obtain ⟨K, hK⟩ := Enc.realizes_decoder
  exact ⟨H, K, hH, hK⟩

theorem relayDecoder_pair (p r : ℕ → ℕ) :
    Enc.decoder (pairStream p r) = fun n => bit (Enc.pathBits r n) := by
  have hodd : oddPart (pairStream p r) = r := funext (paired_odd p r)
  exact congrArg (fun s n => bit (Enc.pathBits s n)) hodd

theorem relayEncoder_oneSample (p : ℕ → ℕ) : Enc.encoder p ∈ D1one := by
  refine ⟨Enc.encoder_dom p, ?_⟩
  have shallow (I : Instance) (hI : I = Enc.encoded p) :
      ∀ (i : I.G.Player) (h : I.G.History), (I.tree i 0 h).sampleDepth ≤ 1 := by
    subst I
    exact fun i h => (Enc.tree_shallow i h).2
  exact shallow _ (Enc.decode_encoder p)

theorem relayDecoder_sol {A : Set (ℕ → ℕ)} {ε : ℚ} {p r : ℕ → ℕ}
    (hε : 0 ≤ ε) (he : ε ≤ eTol) (hp : p ∈ WKL.dom)
    (hr : r ∈ (SolProblem A ε).sol (Enc.encoder p)) (u : ℕ → ℕ) :
    Enc.decoder (pairStream u r) ∈ WKL.sol p := by
  obtain ⟨T, hT, hd⟩ := hp
  change T = P4.MainHardness.Proof.tree p at hT
  subst T
  change ∃ x ∈ (decodeInstance (Enc.encoder p)).Sol ε,
    NamesProfile (decodeInstance (Enc.encoder p)).G r x at hr
  rw [Enc.decode_encoder] at hr
  obtain ⟨x, hx, hr⟩ := hr
  rw [relayDecoder_pair]
  exact Enc.path_sol hε he hd hx hr

theorem realizes_selfPair : ∃ J : OCode, ∀ r, Realizes J r (pairStream r r) := by
  obtain ⟨_, _, pairC, _, _, hpair⟩ := streamCodes
  exact ⟨pairC .oracle .oracle, fun r => hpair (realizes_oracle r) (realizes_oracle r)⟩

theorem oneSampleInterval : OneSampleIntervalStatement := by
  obtain ⟨H, K, hH, hK⟩ := relayCodes
  refine ⟨H, K, fun A hOne hMain ε hε he => ⟨?_, ?_⟩⟩
  · intro p hp
    have hm := hOne (relayEncoder_oneSample p)
    have ht := P4.Existence.main_result.2.2.1 A hMain ε hε _ hm
    exact ⟨Enc.encoder p, hH p, hm, ht, fun r hr =>
      ⟨Enc.decoder (pairStream p r), hK _, relayDecoder_sol hε he hp hr p⟩⟩
  · exact P4.TreeReduction.main_result.2.2.2.2.2.1 A hMain ε hε he

theorem robustStrong : RobustStrongStatement := by
  obtain ⟨H, K, hH, hK⟩ := relayCodes
  obtain ⟨J, hJ⟩ := realizes_selfPair
  refine ⟨H, substitute J K, fun ε hε he p hp => ?_⟩
  have hm := Enc.encoder_dom p
  have ht := P4.Existence.main_result.2.2.1 (D 1) (Dδ_subset_MAIN 1 _) ε hε _ hm
  exact ⟨Enc.encoder p, hH p, hm, ht, fun r hr =>
    ⟨Enc.decoder (pairStream r r), realizes_substitute (hJ r) (hK _),
      relayDecoder_sol hε he hp hr r⟩⟩

theorem pairedExact : PairedExactStatement := by
  refine ⟨P4.PairedObstruction.Proof.relay_reduction, ?_, P4.PairedObstruction.Proof.uniform_reduction⟩
  obtain ⟨H, K, hHK⟩ := P4.TreeReduction.main_result.2.2.2.1
  refine ⟨H, K, fun r hr => ?_⟩
  have hm : r ∈ (SolProblemU MAIN).dom :=
    ⟨hr.1.le, hr.2.1, L.Fam_subset_MAIN θ' hr.2.2⟩
  exact hHK r hm

section Exact

open P4.ExactCells P4.ExactCells.Proof

theorem exactReadout_pair (p u r : ℕ → ℕ) :
    readout (pairStream p r) = readout (pairStream u r) := by
  have hnext (s : List Bool) :
      nextBit (pairStream p r) s = nextBit (pairStream u r) s := by
    simp only [nextBit, paired_odd]
  have hstem (n : ℕ) : stem (pairStream p r) n = stem (pairStream u r) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change stem (pairStream p r) n ++ [nextBit (pairStream p r) (stem (pairStream p r) n)] =
        stem (pairStream u r) n ++ [nextBit (pairStream u r) (stem (pairStream u r) n)]
      rw [ih, hnext]
  funext n
  exact congrArg P4.ExactCells.Proof.bit (by
    simp only [path, hstem, hnext])

open private effectiveEncoder from Library.P4.Hard.ExactCells in
theorem exactStrong : ExactStrongStatement := by
  obtain ⟨H, _, hH⟩ := effectiveEncoder.realizes
  obtain ⟨K, _, hK⟩ := effectiveReadout.realizes
  obtain ⟨J, hJ⟩ := realizes_selfPair
  refine ⟨H, substitute J K, fun p hp => ?_⟩
  obtain ⟨T, hT, hd⟩ := hp
  change T = tree p at hT
  subst T
  have hm := encoder_dom p
  have hMain : D00 ⊆ MAIN := fun _ h => Dδ_subset_MAIN 0 _ h.1
  have ht := P4.Existence.main_result.2.2.1 D00 hMain 0 le_rfl _ hm
  refine ⟨encoder p, hH p, hm, ht, fun r hr =>
    ⟨readout (pairStream r r), realizes_substitute (hJ r) (hK _), ?_⟩⟩
  rw [exactReadout_pair r p r]
  exact named_path vertex hd hr

end Exact
end Proof

theorem main_result : AsmBStatement := by
  exact ⟨Proof.cExistence, Proof.oneSampleInterval, Proof.robustStrong,
    Proof.pairedExact, Proof.exactStrong⟩

end P4.AssembledConstructive
