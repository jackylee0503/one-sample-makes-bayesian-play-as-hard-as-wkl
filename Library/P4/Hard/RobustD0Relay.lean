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
import Library.P4.Hard.RobustD1Relay


namespace P4.RobustD0Relay

/-!
# RobustD0Relay — WKL-hardness of the robust LOCAL-0 cell `(D_0, ε = 1/128)`

`D0RelayStatement` is a conjunction of seven statements.  Conjuncts 3–7 are frozen statements of
`Library/P4/Targets.lean`, unchanged.  Conjuncts 1 and 2 use only frozen objects (`D`, `MAIN`,
`eTol`, `OCode`, `ReducesVia`, `WKL`, `SolProblem`, `≤W`) and one problem-local set, `D0seven`.

1. `D0IntervalStatement` (ST.23): one pair of oracle codes `(H, K)` reduces WKL to `Sol_ε` on
   **every** domain `D` with `D0seven ⊆ D ⊆ MAIN`, for **every** rational `ε ∈ [0, 1/128]`; and
   each of these problems reduces to WKL.  `D0seven` is the part of `D_0` whose trees use at most
   seven policy samples per branch.
2. `D0UniformEncoderStatement`: the same for `D = D 0` alone (the `D_0` analogue of the frozen
   `HUniformEncoderStatement`, which is about `D 1`).
3. `BD0RobustStatement`: the cell is Weihrauch-equivalent to `Cal.wkl.problem` (B.0e.2, B.0e.3).
4. `BCellNoncomputableStatement 0 eTol`: no uniform algorithm for the cell, even on the instances
   that have a solution (B.0e.1, negative alternative).
5. `BCellComputableInstanceStatement 0 eTol`: a computable `D_0` instance with an `e`-solution and
   no computable one (B.0e.4).
6. `BRowEquivStatement eTol`: no row separation at `ε = 1/128` (B.Re.1 + B.Re.2).
7. `BColEquivStatement 0`: no column separation on `D_0` (B.C0.1 + B.C0.2).

Only conjunct 1 is open mathematics.  Conjuncts 2–7 follow from it and Library theorems
(`P4.WKLNotComputable` hardness transfer and the monotone comparisons, `P4.TreeReduction` upper bounds,
`P4.WeihrauchPreorder` preorder); `NonVacuity.lean` proves that implication (`assembly`).

Source of the proof route: `waves/w04/tasks_out/T10/proof.md` (Theorem W0, a paper proof; two
independent audits PASS; no Lean).  Its spine layout comes from the sponsor-supplied file
`inbox/H1_one_sample_relay.md` §6.
-/

open P4

/-- The seven-sample part of `D_0`: names of `D_0` instances whose tree (the single tree type,
index `0`, exactly the slot that `Instance.InD.cap` bounds by eight) uses at most seven policy
samples on every branch, for every player and every history.  The quantifier is the one of the
frozen `Instance.InD.cap`, with `7` in place of `8`. -/
def D0seven : Set (ℕ → ℕ) :=
  {p | p ∈ D 0 ∧ ∀ (i : (decodeInstance p).G.Player) (h : (decodeInstance p).G.History),
    ((decodeInstance p).tree i 0 h).sampleDepth ≤ 7}

/-- ST.23: one encoder/decoder pair, independent of the domain and of the tolerance, reduces WKL
to `Sol_ε` on every domain between the seven-sample part of `D_0` and MAIN, for every rational
`ε ∈ [0, 1/128]`; and each of these problems reduces to WKL.  (Same shape as the conjunct
`ToleranceIntervalStatement` of `P4.AssembledMain.main_result`, with the LOCAL-0 slice `D0seven` in
place of the non-local slice `DNL 7`.) -/
def D0IntervalStatement : Prop :=
  ∃ H K : OCode, ∀ D : Set (ℕ → ℕ), D0seven ⊆ D → D ⊆ MAIN →
    ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol →
      ReducesVia H K WKL (SolProblem D ε) ∧ SolProblem D ε ≤W WKL

/-- The `D_0` analogue of the frozen `HUniformEncoderStatement`: one pair of oracle codes reduces
WKL to `Sol_ε` on `D_0` for every rational `ε ∈ [0, 1/128]`. -/
def D0UniformEncoderStatement : Prop :=
  ∃ H K : OCode, ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol → ReducesVia H K WKL (SolProblem (D 0) ε)

/-- ST.23 ∧ the uniform `D_0` encoder ∧ B.0e.2/B.0e.3 with calibration `Cal.wkl` ∧ B.0e.1
(negative side) ∧ B.0e.4 ∧ B.Re.2 (equivalence form) ∧ B.C0.2 (equivalence form). -/
def D0RelayStatement : Prop :=
  D0IntervalStatement ∧ D0UniformEncoderStatement ∧ BD0RobustStatement ∧
  BCellNoncomputableStatement 0 eTol ∧ BCellComputableInstanceStatement 0 eTol ∧
  BRowEquivStatement eTol ∧ BColEquivStatement 0

namespace Proof

open scoped BigOperators Topology
open Filter
open P4.RobustD1Relay.Proof (envelope backup reward backup_mono backup_shift
  optimal_step qstar_eq post_dist post_sum pred_three bayes reward_bounds reward_noise
  wrong_prob Ratios)
open P4.Existence.Proof (optimal optimal_bounds actions_nonempty)

theorem assembly
    (hard : ∃ H K : OCode, ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol →
      ReducesVia H K WKL (SolProblem D0seven ε)) : D0RelayStatement := by
  obtain ⟨H, K, hard⟩ := hard
  have hu := P4.TreeReduction.main_result.2.2.2.2.2.1
  have hk := P4.WKLNotComputable.main_result
  have trans := P4.WeihrauchPreorder.main_result.1.2
  have he : (0 : ℚ) ≤ eTol := by norm_num [eTol]
  have interval : D0IntervalStatement := by
    refine ⟨H, K, fun A hA hM ε hε htol => ⟨?_, hu A hM ε hε htol⟩⟩
    intro p hp
    obtain ⟨v, hv, hd, hn, hs⟩ := hard ε hε htol p hp
    exact ⟨v, hv, hA hd, hn, hs⟩
  have hi := interval
  obtain ⟨H', K', h⟩ := hi
  have h0 := h (D 0) (fun _ hp => hp.1) (Dδ_subset_MAIN 0 _)
  have hlo : WKL ≤W SolProblem (D 0) eTol := ⟨H', K', (h0 eTol he le_rfl).1⟩
  have htr := hk.2.2.1 _ hlo
  exact ⟨interval, ⟨H', K', fun ε hε htol => (h0 ε hε htol).1⟩,
    ⟨(h0 eTol he le_rfl).2, hlo⟩, htr.1, htr.2.2,
    ⟨hk.2.2.2.2.2.2.1, trans _ _ _ (hu (D 1) (Dδ_subset_MAIN 1 _) eTol he le_rfl) hlo⟩,
    ⟨hk.2.2.2.2.2.2.2.1, trans _ _ _ (h0 0 le_rfl he).2 hlo⟩⟩

section Envelopes

variable {I : Instance} {x : Profile I.G} {i : I.G.Player}
  (mp : I.G.IsMatchingPennies (1 / 2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t + 3) = 0)

include mp hv ht in
theorem backup_variable (f : I.G.History → ℝ) (s : ℝ) (h : I.G.History) (a : I.G.Act i) :
    backup x i h a (fun g => envelope x i s (f g) g) =
      envelope x i ((reward x i h a 0 + s) / 2)
        ((reward x i h a 2 +
          ∑ d, I.kernel x i 2 h d * f (h ++ [I.G.join i a d])) / 2) h := by
  classical
  unfold backup envelope
  have step (d : I.G.OppAction i) :
      I.pred x i h d *
        (1 / 2 * (I.G.u i (I.G.join i a d) : ℝ) + 1 / 2 *
          (I.posterior x i (h ++ [I.G.join i a d]) 0 * s +
           I.posterior x i (h ++ [I.G.join i a d]) 1 / 2 +
           I.posterior x i (h ++ [I.G.join i a d]) 2 * f (h ++ [I.G.join i a d]))) =
      I.posterior x i h 0 * (I.kernel x i 0 h d * (I.G.u i (I.G.join i a d) : ℝ) +
        I.kernel x i 0 h d * s) / 2 +
      I.posterior x i h 1 * (I.kernel x i 1 h d * (I.G.u i (I.G.join i a d) : ℝ) +
        I.kernel x i 1 h d / 2) / 2 +
      I.posterior x i h 2 * (I.kernel x i 2 h d * (I.G.u i (I.G.join i a d) : ℝ) +
        I.kernel x i 2 h d * f (h ++ [I.G.join i a d])) / 2 := by
    rw [mul_add]
    conv_lhs =>
      congr
      · rw [pred_three (x := x) ht]
      · skip
    simp only [mul_add, ← mul_assoc]
    linear_combination
      (s / 2) * bayes (x := x) hv i h a d 0 +
      (1 / 4) * bayes (x := x) hv i h a d 1 +
      (f (h ++ [I.G.join i a d]) / 2) * bayes (x := x) hv i h a d 2
  rw [Finset.sum_congr rfl (fun d _ => step d)]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs (t : ℕ) := (P4.BayesSpine.main_result.2.2.1 I x i t h).2
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hs, one_mul, reward]
  have hn := reward_noise (x := x) (i := i) mp h a
  unfold reward at hn
  rw [hn]
  ring

noncomputable def typeBackup (x : Profile I.G) (i : I.G.Player) (f : I.G.History → ℝ)
    (h : I.G.History) (a : I.G.Act i) : ℝ :=
  (reward x i h a 2 + ∑ d, I.kernel x i 2 h d * f (h ++ [I.G.join i a d])) / 2

include hv in
theorem backup_band (s : ℝ) (h : I.G.History) (u v : ℝ) (huv : u ≤ v) :
    envelope x i s u h ≤ envelope x i s v h := by
  unfold envelope
  gcongr
  exact (post_dist (x := x) (i := i) hv h).1 2

include mp hv ht in
theorem q_upper (f : I.G.History → ℝ) (h : I.G.History) (a : I.G.Act i)
    (hh : ∀ d, (I.Vstar x i (h ++ [I.G.join i a d])).toReal ≤
      envelope x i 1 (f (h ++ [I.G.join i a d])) (h ++ [I.G.join i a d])) :
    I.Qstar x i h a ≤ envelope x i 1 (typeBackup x i f h a) h := by
  rw [qstar_eq mp]
  refine (backup_mono hv h a (g := fun g => envelope x i 1 (f g) g) hh).trans ?_
  rw [backup_variable mp hv ht]
  unfold envelope typeBackup
  have hp := (post_dist (x := x) (i := i) hv h).1 0
  linarith [mul_nonneg hp (sub_nonneg.mpr (reward_bounds (x := x) h a 0).2)]

include mp hv ht in
theorem q_lower (f : I.G.History → ℝ) (h : I.G.History) (a : I.G.Act i)
    (hh : ∀ d, envelope x i 0 (f (h ++ [I.G.join i a d])) (h ++ [I.G.join i a d]) ≤
      (I.Vstar x i (h ++ [I.G.join i a d])).toReal) :
    envelope x i 0 (typeBackup x i f h a) h ≤ I.Qstar x i h a := by
  rw [qstar_eq mp]
  refine le_trans ?_ (backup_mono hv h a (f := fun g => envelope x i 0 (f g) g) hh)
  rw [backup_variable mp hv ht]
  unfold envelope typeBackup
  have hp := (post_dist (x := x) (i := i) hv h).1 0
  linarith [mul_nonneg hp (reward_bounds (x := x) h a 0).1]

include mp hv ht in
theorem supersolution (R : I.G.History → Prop) (f : I.G.History → ℝ)
    (closed : ∀ h, R h → ∀ z, R (h ++ [z]))
    (nonneg : ∀ h, R h → 0 ≤ f h)
    (ineq : ∀ h, R h → ∀ a, typeBackup x i f h a ≤ f h)
    (h : I.G.History) (hh : R h) :
    (I.Vstar x i h).toReal ≤ envelope x i 1 (f h) h := by
  have hn (n : ℕ) (g : I.G.History) (hg : R g) :
      optimal x i n g ≤ envelope x i 1 (f g) g := by
    induction n generalizing g with
    | zero =>
      change 0 ≤ _
      have hp := (post_dist (x := x) (i := i) hv g).1
      unfold envelope
      have hf := nonneg g hg
      exact add_nonneg (add_nonneg (mul_nonneg (hp 0) zero_le_one)
        (div_nonneg (hp 1) (by norm_num))) (mul_nonneg (hp 2) hf)
    | succ n ih =>
      rw [optimal_step mp]
      apply Finset.sup'_le
      intro a _
      refine (backup_mono hv g a (g := fun h => envelope x i 1 (f h) h)
        (fun d => ih _ (closed g hg (I.G.join i a d)))).trans ?_
      rw [backup_variable mp hv ht]
      have hp := (post_dist (x := x) (i := i) hv g).1
      unfold envelope typeBackup at *
      nlinarith [mul_nonneg (hp 0) (sub_nonneg.mpr (reward_bounds (x := x) g a 0).2),
        mul_nonneg (hp 2) (sub_nonneg.mpr (ineq g hg a))]
  have hh' (n : ℕ) : (I.Vstar x i h).toReal ≤ envelope x i 1 (f h) h + (1/2 : ℝ)^n := by
    have e := (optimal_bounds hv x i n h).2
    have hd : (I.G.δ : ℝ) = 1/2 := by rw [mp.choose_spec.2.1]; norm_num
    rw [hd] at e
    exact e.trans (add_le_add_left (hn n h hh) _)
  have hl : Tendsto (fun n : ℕ => envelope x i 1 (f h) h + (1/2 : ℝ)^n)
      atTop (𝓝 (envelope x i 1 (f h) h)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) < 1))
  exact ge_of_tendsto' hl hh'

include mp hv ht in
theorem subsolution (R : I.G.History → Prop) (f : I.G.History → ℝ)
    (bounded : ∀ h, R h → f h ≤ 1)
    (witness : ∀ h, R h → ∃ a : I.G.Act i, f h ≤ typeBackup x i f h a ∧
      ∀ d, R (h ++ [I.G.join i a d]))
    (h : I.G.History) (hh : R h) :
    envelope x i 0 (f h) h ≤ (I.Vstar x i h).toReal := by
  have hn (n : ℕ) (g : I.G.History) (hg : R g) :
      envelope x i 0 (f g) g - (1/2 : ℝ)^n ≤ optimal x i n g := by
    induction n generalizing g with
    | zero =>
      have hp := (post_dist (x := x) (i := i) hv g).1
      have hs := post_sum (x := x) hv ht i g
      simp only [envelope, mul_zero, zero_add, pow_zero, optimal]
      nlinarith [mul_nonneg (hp 2) (sub_nonneg.mpr (bounded g hg)), hp 0, hp 1]
    | succ n ih =>
      obtain ⟨a, ha, hc⟩ := witness g hg
      rw [optimal_step mp]
      refine le_trans ?_ (Finset.le_sup' (fun a => backup x i g a (optimal x i n)) (Finset.mem_univ a))
      refine le_trans ?_ (backup_mono hv g a
        (f := fun h => envelope x i 0 (f h) h - (1/2 : ℝ)^n) (fun d => ih _ (hc d)))
      rw [backup_shift hv, backup_variable mp hv ht, pow_succ]
      unfold envelope typeBackup at *
      have hp := (post_dist (x := x) (i := i) hv g).1
      nlinarith [mul_nonneg (hp 0) (reward_bounds (x := x) g a 0).1,
        mul_nonneg (hp 2) (sub_nonneg.mpr ha)]
  have hl : Tendsto (fun n : ℕ => envelope x i 0 (f h) h - (1/2 : ℝ)^n)
      atTop (𝓝 (envelope x i 0 (f h) h)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) < 1))
  exact le_of_tendsto' hl fun n => (hn n h hh).trans (optimal_bounds hv x i n h).1

include mp hv ht in
theorem force {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ I.Sol ε)
    (h : I.G.History) {a : ℕ} (ha : a ≤ 1) {r n d : ℝ}
    (hrat : Ratios x i h r n) (hr : 0 ≤ r) (hn : 0 ≤ n) (hd : r < d)
    (gap : I.posterior x i h 2 * d - I.posterior x i h 0 ≤
      I.Qstar x i h (I.G.decodeAct i a) - I.Qstar x i h (I.G.decodeAct i (1-a))) :
    (x i).prob h (I.G.decodeAct i (1-a)) ≤ (1+r+n) / (128*(d-r)) := by
  have hs := post_sum (x := x) hv ht i h
  have hden : 0 < 1+r+n := by linarith
  have hgap : 0 < d-r := sub_pos.mpr hd
  have hge : 1 ≤ I.posterior x i h 2 * (1+r+n) := by
    obtain ⟨h0, h1⟩ := hrat
    linarith only [hs, h0, h1]
  have hg : (d-r)/(1+r+n) ≤ I.posterior x i h 2 * d - I.posterior x i h 0 := by
    rw [div_le_iff₀ hden]
    have hb : (d-r) * (I.posterior x i h 2 * (1+r+n)) ≤
        (I.posterior x i h 2 * d - I.posterior x i h 0) * (1+r+n) := by
      nlinarith only [mul_nonneg hden.le (sub_nonneg.mpr hrat.1)]
    exact le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hge hgap.le) hb
  have hw := wrong_prob mp hv he hx h ha (hg.trans gap)
  rw [← mul_div_assoc, div_le_iff₀ hden] at hw
  rw [le_div_iff₀ (by positivity : 0 < 128*(d-r))]
  linarith only [hw]

end Envelopes

end Proof

namespace Proof

noncomputable def majority (y : ℝ) : ℝ :=
  35*y^4*(1-y)^3 + 21*y^5*(1-y)^2 + 7*y^6*(1-y) + y^7

noncomputable def amplified (y : ℝ) : ℝ := 2/3 + majority y / 3

theorem majority_symm (y : ℝ) : majority (1-y) = 1 - majority y := by
  unfold majority
  ring

theorem majority_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 ≤ majority y := by
  unfold majority
  have : 0 ≤ 1-y := sub_nonneg.mpr h1
  positivity

theorem majority_upper {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : majority y ≤ 35 * y^4 := by
  have hy : y*y ≤ y := by simpa using mul_le_mul_of_nonneg_left h1 h0
  have hp : 0 ≤ 20*y^3 := by positivity
  have hf : 35 - 84*y + 70*y*y - 20*y^3 ≤ 35 := by linarith
  calc
    majority y = y^4 * (35 - 84*y + 70*y*y - 20*y^3) := by unfold majority; ring
    _ ≤ y^4 * 35 := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := mul_comm _ _

theorem amplified_bounds {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    2/3 ≤ amplified y ∧ amplified y ≤ 1 ∧ y ≤ amplified y := by
  have hsub0 : 0 ≤ 1-y := by linarith
  have hsub1 : 1-y ≤ 1 := by linarith
  have hl := majority_nonneg h0 h1
  have hu := majority_nonneg hsub0 hsub1
  rw [majority_symm] at hu
  have lo : 2/3 ≤ amplified y := by unfold amplified; linarith
  refine ⟨lo, by unfold amplified; linarith, ?_⟩
  by_cases hy : y ≤ 2/3
  · exact hy.trans lo
  · have hb : (1-y)^3 ≤ (1/3 : ℝ)^3 :=
      pow_le_pow_left₀ hsub0 (by linarith) _
    have hc := mul_le_mul_of_nonneg_left hb hsub0
    have hu := majority_upper hsub0 hsub1
    rw [majority_symm] at hu
    unfold amplified
    nlinarith only [hc, hu, hsub0]

theorem amplified_low {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ 4/25) :
    amplified y ≤ 2/3 + 35*(4/25 : ℝ)^4 / 3 := by
  have hb : y^4 ≤ (4/25 : ℝ)^4 := pow_le_pow_left₀ h0 hy _
  have hu := majority_upper h0 (by linarith : y ≤ 1)
  unfold amplified
  linarith

theorem amplified_high {y : ℝ} (hy : 21/25 ≤ y) (h1 : y ≤ 1) :
    1 - 35*(4/25 : ℝ)^4 / 3 ≤ amplified y := by
  have hl := amplified_low (y := 1-y) (by linarith) (by linarith)
  unfold amplified at hl ⊢
  rw [majority_symm] at hl
  linarith

end Proof

namespace Proof

open scoped BigOperators
open P4.RobustD1Relay.Proof.Relay (oppAll)
open P4.RobustD1Relay.Proof (opps opp_ne reward_eq winningOpp
  optimal_upper optimal_lower post_dist envelope)

section Values

variable {I : Instance} {x : Profile I.G} {i : I.G.Player}
  (mp : I.G.IsMatchingPennies (1 / 2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t + 3) = 0)

include mp in
theorem typeBackup_binary (h : I.G.History) {a c : ℕ} (ha : a ≤ 1) (hc : c ≤ 1)
    (f : I.G.History → ℝ)
    (hk : I.kernel x i 2 h (oppAll I.G i c) = (1 : ℝ) - I.kernel x i 2 h
      (oppAll I.G i (1-c))) :
    typeBackup x i f h (I.G.decodeAct i a) =
      (I.kernel x i 2 h (oppAll I.G i (winningOpp i a)) +
        I.kernel x i 2 h (oppAll I.G i c) * f (h ++ [I.G.join i (I.G.decodeAct i a) (oppAll I.G i c)]) +
        (1 - I.kernel x i 2 h (oppAll I.G i c)) *
          f (h ++ [I.G.join i (I.G.decodeAct i a) (oppAll I.G i (1-c))])) / 2 := by
  classical
  unfold typeBackup
  rw [reward_eq mp h ha]
  have hsum : (Finset.univ : Finset (I.G.OppAction i)) =
      insert (oppAll I.G i c) {oppAll I.G i (1-c)} := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl
    · exact opps mp i
    · simpa only [Nat.sub_self] using (opps mp i).trans (Finset.pair_comm _ _)
  have hn : oppAll I.G i c ∉ ({oppAll I.G i (1-c)} : Finset (I.G.OppAction i)) := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl
    · simpa using opp_ne mp i
    · simpa using (opp_ne mp i).symm
  rw [hsum, Finset.sum_insert hn, Finset.sum_singleton]
  rw [show I.kernel x i 2 h (oppAll I.G i (1-c)) =
      1 - I.kernel x i 2 h (oppAll I.G i c) by linarith only [hk]]
  ring

include mp hv ht in
theorem constant_band (R : I.G.History → Prop) (closed : ∀ h, R h → ∀ z, R (h ++ [z]))
    {a : ℕ} (ha : a ≤ 1) {v : ℝ} (hhalf : 1/2 ≤ v) (hv1 : v ≤ 1)
    (kernel : ∀ h, R h → I.kernel x i 2 h (oppAll I.G i (winningOpp i a)) = v)
    (h : I.G.History) (hh : R h) :
    envelope x i 0 v h ≤ (I.Vstar x i h).toReal ∧
      (I.Vstar x i h).toReal ≤ envelope x i 1 v h := by
  have B (g : I.G.History) (b : I.G.Act i) :
      typeBackup x i (fun _ => v) g b = (P4.RobustD1Relay.Proof.reward x i g b 2 + v)/2 := by
    unfold typeBackup
    rw [← Finset.sum_mul, (P4.BayesSpine.main_result.2.2.1 I x i 2 g).2, one_mul]
  have he (g : I.G.History) (hg : R g) :
      P4.RobustD1Relay.Proof.reward x i g (I.G.decodeAct i a) 2 = v := by
    rw [reward_eq mp g ha, kernel g hg]
  constructor
  · apply subsolution mp hv ht R (fun _ => v) (fun _ _ => hv1) _ h hh
    intro g hg
    refine ⟨I.G.decodeAct i a, ?_, fun _ => closed g hg _⟩
    rw [B, he g hg]
    linarith
  · apply supersolution mp hv ht R (fun _ => v) closed (fun _ _ => by linarith) _ h hh
    intro g hg b
    rw [B]
    have hn := mp.choose_spec.1 i
    have hb' : (b : ℕ) < 2 := by simpa [Game.Act, hn] using b.isLt
    have hb (j : ℕ) (hj : j ≤ 1) (h : (b : ℕ) = j) :
        b = I.G.decodeAct i j :=
      Fin.ext (h.trans (P4.RobustD1Relay.Proof.action_val mp i hj).symm)
    by_cases e : (b : ℕ) = a
    · rw [hb a ha e, he g hg]
      linarith
    · rw [hb (1-a) (by omega) (by omega)]
      have hc := P4.RobustD1Relay.Proof.reward_complement (x := x) (i := i) mp g ha 2
      rw [he g hg] at hc
      linarith

include mp hv ht in
theorem action_gap (h : I.G.History) {a : ℕ} (ha : a ≤ 1)
    (f g : I.G.History → ℝ)
    (hl : ∀ d, envelope x i 0 (f (h ++ [I.G.join i (I.G.decodeAct i a) d]))
      (h ++ [I.G.join i (I.G.decodeAct i a) d]) ≤
      (I.Vstar x i (h ++ [I.G.join i (I.G.decodeAct i a) d])).toReal)
    (hu : ∀ d, (I.Vstar x i (h ++ [I.G.join i (I.G.decodeAct i (1-a)) d])).toReal ≤
      envelope x i 1 (g (h ++ [I.G.join i (I.G.decodeAct i (1-a)) d]))
        (h ++ [I.G.join i (I.G.decodeAct i (1-a)) d])) :
    I.posterior x i h 2 * (typeBackup x i f h (I.G.decodeAct i a) -
      typeBackup x i g h (I.G.decodeAct i (1-a))) - I.posterior x i h 0 ≤
      I.Qstar x i h (I.G.decodeAct i a) - I.Qstar x i h (I.G.decodeAct i (1-a)) := by
  have h₁ := q_lower mp hv ht f h (I.G.decodeAct i a) hl
  have h₂ := q_upper mp hv ht g h (I.G.decodeAct i (1-a)) hu
  unfold envelope at h₁ h₂
  nlinarith only [h₁, h₂]

end Values

end Proof

namespace Proof

open Encodable
open P4.RobustD1Relay.Proof.Relay (oppAll relayer waiter)
open P4.RobustD1Relay.Proof.Enc (jc zc leafC coinC sampleC fairC eighthC kill jm)
open P4.MainHardness.Proof (buildGame buildInstance bit dead decodedWord)

abbrev RelayState := ℕ × ℕ × ℕ × ℕ

/-- The state stores the phase, spine index, relay level and first move leaving the relay. -/
def scanStep (s : RelayState) (c : ℕ) : RelayState :=
  let (phase, k, u, _) := s
  if phase = 0 then
    if c = jc 0 0 then (1, k, 0, 0) else (3, 0, 0, 0)
  else if phase = 1 then
    if c = jc 1 0 then (0, k+1, 0, 0)
    else if c = jc 1 1 ∧ 6 ≤ k then (2, k, 0, 0)
    else (3, 0, 0, 0)
  else if phase = 2 then
    if c = zc u then (2, k, u+1, 0) else (4, k, u, c)
  else s

def scan (l : List ℕ) : RelayState := l.foldl scanStep (0, 0, 0, 0)

theorem scan_snoc (l : List ℕ) (c : ℕ) : scan (l ++ [c]) = scanStep (scan l) c := by
  simp [scan, List.foldl_append]

def majorityCode (j g c : ℕ) : ℕ → ℕ → ℕ
  | 0, v => leafC (if 4 ≤ v then c else 1-c)
  | n+1, v =>
      let lo := majorityCode j g c n v
      let hi := majorityCode j g c n (v+1)
      if c = 0 then sampleC j g (encode [hi, lo]) else sampleC j g (encode [lo, hi])

def readerCode (j g c : ℕ) : ℕ :=
  coinC (Nat.pair 2 2) (leafC c) (majorityCode j g c 7 0)

def terminalCode (b : Bool) : ℕ :=
  if b then leafC 0 else coinC (Nat.pair 2 2) (leafC 0) (leafC 1)

def relayTree (p : ℕ → ℕ) (i : ℕ) (l : List ℕ) : ℕ :=
  let (phase, k, u, c) := scan l
  let σ := decodedWord (k-6)
  if phase = 0 then
    if i = 0 then coinC eighthC (leafC 0) (leafC 1) else leafC 0
  else if phase = 1 then
    if i = 0 then coinC eighthC (leafC 0) (leafC 1) else leafC 1
  else if phase = 2 ∨ phase = 4 then
    if 1 ≤ u ∧ kill p σ (u-1) = true then terminalCode (dead p (σ ++ [false]) (u-1))
    else if i = (u+1)%2 then readerCode u (encode (l.take (2*k+2+u))) (u%2)
    else if phase = 2 then coinC (Nat.pair 10 13) (leafC 0) (leafC 1)
    else if c = (if u%2 = 0 then jc 0 1 else jc 1 1) then fairC
    else leafC 0
  else leafC 0

def encoder (p : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n.unpair.1 = 6 ∧ n.unpair.2.unpair.2.unpair.1 = 0 then
    relayTree p n.unpair.2.unpair.1 (listOf n.unpair.2.unpair.2.unpair.2)
  else P4.RobustD1Relay.Proof.Enc.encoder (fun _ => 0) n

abbrev G := (P4.RobustD1Relay.Proof.Enc.encoded (fun _ => 0)).G

abbrev encoded (p : ℕ → ℕ) := buildInstance (encoder p) G

theorem encoder_other (p : ℕ → ℕ) {f : ℕ} (hf : f ≠ 6) (n : ℕ) :
    encoder p (Nat.pair f n) =
      P4.RobustD1Relay.Proof.Enc.encoder (fun _ => 0) (Nat.pair f n) := by
  simp only [encoder, Nat.unpair_pair, hf, false_and, ite_false]

theorem gameOf_encoder (p : ℕ → ℕ) : gameOf (encoder p) = G := by
  calc
    gameOf (encoder p) = buildGame (encoder p) 0 (fun _ => 0) := by
      change buildGame (encoder p) 0 (fun j => encoder p (Nat.pair 1 j)) = _
      congr 1
      funext j
      simp only [encoder_other p (by decide : (1 : ℕ) ≠ 6),
        P4.RobustD1Relay.Proof.Enc.encoder, Nat.unpair_pair]
    _ = G := by
      change buildGame (encoder p) 0 (fun _ => 0) =
        buildGame (P4.RobustD1Relay.Proof.Enc.encoder (fun _ => 0)) 0 (fun _ => 0)
      simp only [buildGame, gameOf, encoder_other p (by decide : (2 : ℕ) ≠ 6),
        encoder_other p (by decide : (3 : ℕ) ≠ 6)]

theorem decode_encoder (p : ℕ → ℕ) : decodeInstance (encoder p) = encoded p :=
  congrArg (buildInstance (encoder p)) (gameOf_encoder p)

theorem encoded_mp (p : ℕ → ℕ) : (encoded p).G.IsMatchingPennies (1/2) :=
  P4.RobustD1Relay.Proof.Enc.instance_mp (fun _ => 0)

theorem encoded_weight (p : ℕ → ℕ) (i : G.Player) (t : ℕ) :
    (encoded p).w i t = ratOfNat (P4.MainHardness.Proof.weightCode t) := by
  change ratOfNat (encoder p (Nat.pair 4 (Nat.pair i t))) = _
  simp [encoder, P4.RobustD1Relay.Proof.Enc.encoder]

theorem encoded_tail (p : ℕ → ℕ) (i : G.Player) (n : ℕ) :
    (encoded p).tailMod i n = 3 := by
  change encoder p (Nat.pair 5 (Nat.pair i n)) = _
  simp [encoder, P4.RobustD1Relay.Proof.Enc.encoder]

theorem tree_eq (p : ℕ → ℕ) (i : G.Player) (h : G.History) :
    (encoded p).tree i 0 h = G.decodeTree i (relayTree p i (h.map codeJoint)) := by
  change G.decodeTree i (encoder p (Nat.pair 6 (Nat.pair i (Nat.pair 0 (codeHist h))))) = _
  simp [encoder, codeHist]

theorem code_prefix (h : G.History) (n : ℕ) :
    G.decodeHist (encode ((h.map codeJoint).take n)) = h.take n := by
  rw [← List.map_take]
  exact G.decodeHist_codeHist (h.take n)

end Proof

namespace Proof

open Encodable
open P4.RobustD1Relay.Proof.Relay (oppAll)
open P4.RobustD1Relay.Proof (actions action_ne)
open P4.RobustD1Relay.Proof.Enc (leafC coinC sampleC fairC eighthC
  decode_leafC decode_coinC decode_sampleC)
open P4.Representations.Proof (nth_encode)

def BoundedLocal (h : G.History) (i : G.Player) (n : ℕ) (c : ℕ) : Prop :=
  (G.decodeTree i c).Local 0 h ∧ (G.decodeTree i c).sampleDepth ≤ n

theorem leaf_local (h : G.History) (i : G.Player) (c : ℕ) :
    BoundedLocal h i 0 (leafC c) := by
  unfold BoundedLocal
  rw [decode_leafC]
  exact ⟨trivial, le_rfl⟩

theorem coin_local {h : G.History} {i : G.Player} {n : ℕ} (q : ℕ) {a b : ℕ}
    (ha : BoundedLocal h i n a) (hb : BoundedLocal h i n b) :
    BoundedLocal h i n (coinC q a b) := by
  unfold BoundedLocal at *
  rw [decode_coinC]
  exact ⟨⟨ha.1, hb.1⟩, max_le ha.2 hb.2⟩

theorem local_mono {h : G.History} {i : G.Player} {n m c : ℕ} (hle : n ≤ m)
    (hc : BoundedLocal h i n c) : BoundedLocal h i m c :=
  ⟨hc.1, hc.2.trans hle⟩

theorem sample_local {h : G.History} {i : G.Player} {n : ℕ}
    (j g a b : ℕ) (hg : G.decodeHist g <+: h)
    (ha : BoundedLocal h i n a) (hb : BoundedLocal h i n b) :
    BoundedLocal h i (n+1) (sampleC j g (encode [a,b])) := by
  have kids (e : G.Act (G.decodePlayer j)) :
      BoundedLocal h i n (nth (encode [a,b]) e) := by
    have hl : (e : ℕ) < 2 := e.isLt
    have he : (e : ℕ) = 0 ∨ (e : ℕ) = 1 := by omega
    rcases he with he | he <;>
      rw [he, nth_encode] <;> first | exact ha | exact hb
  unfold BoundedLocal
  rw [decode_sampleC]
  refine ⟨⟨Or.inl hg, fun e => (kids e).1⟩, ?_⟩
  change 1 + Finset.univ.sup
    (fun e : G.Act (G.decodePlayer j) => (G.decodeTree i (nth (encode [a,b]) e)).sampleDepth) ≤ n+1
  have hs : Finset.univ.sup
      (fun e : G.Act (G.decodePlayer j) => (G.decodeTree i (nth (encode [a,b]) e)).sampleDepth) ≤ n := by
    exact Finset.sup_le (fun e _ => (kids e).2)
  omega

theorem majority_local (h : G.History) (i : G.Player) (j g c : ℕ)
    (hg : G.decodeHist g <+: h) (n v : ℕ) :
    BoundedLocal h i n (majorityCode j g c n v) := by
  induction n generalizing v with
  | zero => exact leaf_local _ _ _
  | succ n ih =>
    rw [majorityCode]
    split <;> exact sample_local j g _ _ hg (ih _) (ih _)

theorem tree_local (p : ℕ → ℕ) (i : G.Player) (h : G.History) :
    BoundedLocal h i 7 (relayTree p i (h.map codeJoint)) := by
  have hl (c : ℕ) : BoundedLocal h i 7 (leafC c) :=
    local_mono (Nat.zero_le _) (leaf_local _ _ _)
  have hc (q : ℕ) : BoundedLocal h i 7 (coinC q (leafC 0) (leafC 1)) :=
    coin_local q (hl 0) (hl 1)
  unfold relayTree
  generalize hs : scan (h.map codeJoint) = s
  obtain ⟨phase, k, u, c⟩ := s
  dsimp only
  by_cases h0 : phase = 0
  · rw [ite_eq_left h0]
    split
    · exact hc _
    · exact hl _
  rw [ite_eq_right h0]
  by_cases h1 : phase = 1
  · rw [ite_eq_left h1]
    split
    · exact hc _
    · exact hl _
  rw [ite_eq_right h1]
  split
  · split
    · unfold terminalCode
      split
      · exact hl _
      · exact hc _
    · split
      · unfold readerCode
        apply coin_local _ (hl _)
        apply majority_local
        rw [code_prefix]
        exact List.take_prefix ..
      · split
        · exact hc _
        · split <;> split
          all_goals first | exact hc _ | exact hl _
  · exact hl _

theorem encoded_weights (p : ℕ → ℕ) :
    (∀ i, (encoded p).w i 0 = 1/8) ∧ (∀ i, (encoded p).w i 1 = 1/8) ∧
    (∀ i, (encoded p).w i 2 = 3/4) ∧ (∀ i t, (encoded p).w i (t+3) = 0) := by
  let old := P4.RobustD1Relay.Proof.Enc.encoded (fun _ => 0)
  have hw : (encoded p).w = old.w := by
    funext i t
    rw [encoded_weight, P4.RobustD1Relay.Proof.Enc.weight]
  rw [hw]
  exact ⟨P4.RobustD1Relay.Proof.Enc.weight_zero _, P4.RobustD1Relay.Proof.Enc.weight_one _,
    P4.RobustD1Relay.Proof.Enc.weight_two _, P4.RobustD1Relay.Proof.Enc.weight_rest _⟩

theorem encoded_valid (p : ℕ → ℕ) : (encoded p).Valid := by
  let old := P4.RobustD1Relay.Proof.Enc.encoded (fun _ => 0)
  have hv := P4.RobustD1Relay.Proof.Enc.instance_valid (fun _ => 0)
  have hw : (encoded p).w = old.w := by
    funext i t
    rw [encoded_weight, P4.RobustD1Relay.Proof.Enc.weight]
  have ht : (encoded p).tailMod = old.tailMod := by
    funext i n
    rw [encoded_tail]
    change 3 = P4.RobustD1Relay.Proof.Enc.encoder (fun _ => 0) (Nat.pair 5 (Nat.pair i n))
    simp [P4.RobustD1Relay.Proof.Enc.encoder]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    rw [hw]
    exact hv.w_nonneg i t
  · intro i
    rw [hw]
    exact hv.w_sum i
  · intro i
    rw [hw]
    exact hv.floor_peer i
  · intro i
    rw [hw]
    exact hv.floor_noise i
  · intro i
    rw [hw]
    exact hv.floor_rest i
  · intro i n
    rw [hw, ht]
    exact hv.tail i n

theorem encoder_dom (p : ℕ → ℕ) : encoder p ∈ D0seven := by
  change (decodeInstance (encoder p)).InD 0 (1/2) ∧ _
  rw [decode_encoder]
  obtain ⟨hw0, hw1, hw2, hwr⟩ := encoded_weights p
  have h (i : (encoded p).G.Player) (g : (encoded p).G.History) :
      ((encoded p).tree i 0 g).Local 0 g ∧ ((encoded p).tree i 0 g).sampleDepth ≤ 7 := by
    rw [tree_eq]
    exact tree_local p i g
  exact ⟨⟨encoded_valid p, encoded_mp p, hw0, hw1, hw2, hwr,
    fun i g => (h i g).1, fun i g => (h i g).2.trans (by decide)⟩, fun i g => (h i g).2⟩

end Proof

namespace Proof

open scoped BigOperators
open Encodable
open P4.RobustD1Relay.Proof.Relay (oppAll)
open P4.RobustD1Relay.Proof (actions action_ne)
open P4.RobustD1Relay.Proof.Enc (leafC coinC sampleC fairC eighthC
  decode_leafC decode_coinC decode_sampleC)
open P4.Representations.Proof (nth_encode)

noncomputable def votes (y : ℝ) : ℕ → ℕ → ℝ
  | 0, v => if 4 ≤ v then 1 else 0
  | n+1, v => (1-y)*votes y n v + y*votes y n (v+1)

theorem votes_seven (y : ℝ) : votes y 7 0 = majority y := by
  norm_num [votes, majority]
  ring

theorem eval_sample (x : Profile G) (i : G.Player) (j g a b : ℕ) (d : G.OppAction i) :
    (G.decodeTree i (sampleC j g (encode [a,b]))).eval x d =
      (1 - (x (G.decodePlayer j)).prob (G.decodeHist g) (1 : G.Act (G.decodePlayer j))) *
        (G.decodeTree i a).eval x d +
      (x (G.decodePlayer j)).prob (G.decodeHist g) (1 : G.Act (G.decodePlayer j)) *
        (G.decodeTree i b).eval x d := by
  rw [decode_sampleC, DTree.eval]
  change ∑ e : Fin 2, (x (G.decodePlayer j)).prob (G.decodeHist g) e *
    (G.decodeTree i (nth (encode [a,b]) e)).eval x d = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, nth_encode, List.getD_cons_zero, List.getD_cons_succ]
  have hs := (x (G.decodePlayer j)).sum_one (G.decodeHist g)
  change ∑ e : Fin 2, (x (G.decodePlayer j)).prob (G.decodeHist g) e = 1 at hs
  rw [Fin.sum_univ_two] at hs
  rw [show (x (G.decodePlayer j)).prob (G.decodeHist g) 0 =
      1 - (x (G.decodePlayer j)).prob (G.decodeHist g) 1 by linarith only [hs]]

theorem eval_majority (x : Profile G) (i : G.Player) (j g c : ℕ) (hc : c ≤ 1) (n v : ℕ) :
    (G.decodeTree i (majorityCode j g c n v)).eval x (oppAll G i c) =
      votes ((x (G.decodePlayer j)).prob (G.decodeHist g) (G.decodeAct (G.decodePlayer j) c)) n v := by
  induction n generalizing v with
  | zero =>
    simp only [majorityCode, votes]
    split_ifs with h
    · rw [P4.RobustD1Relay.Proof.Enc.eval_leaf (fun _ => 0) x i hc hc]
      simp
    · rw [P4.RobustD1Relay.Proof.Enc.eval_leaf (fun _ => 0) x i (by omega : 1-c ≤ 1) hc]
      simp [show c ≠ 1-c by omega]
  | succ n ih =>
    rw [majorityCode]
    by_cases hz : c = 0
    · subst c
      rw [ite_eq_left rfl, eval_sample, ih v, ih (v+1), votes]
      have hs := (x (G.decodePlayer j)).sum_one (G.decodeHist g)
      change ∑ e : Fin 2, (x (G.decodePlayer j)).prob (G.decodeHist g) e = 1 at hs
      rw [Fin.sum_univ_two] at hs
      change ((x (G.decodePlayer j)).prob (G.decodeHist g) 0 +
        (x (G.decodePlayer j)).prob (G.decodeHist g) 1) = 1 at hs
      simp only [show G.decodeAct (G.decodePlayer j) 0 = 0 by rfl]
      rw [show (x (G.decodePlayer j)).prob (G.decodeHist g) 1 =
        1 - (x (G.decodePlayer j)).prob (G.decodeHist g) 0 by linarith only [hs]]
      ring
    · have h1 : c = 1 := by omega
      subst c
      rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), eval_sample, ih v, ih (v+1), votes]
      rfl

theorem eval_reader (x : Profile G) (i : G.Player) (j g c : ℕ) (hc : c ≤ 1) :
    (G.decodeTree i (readerCode j g c)).eval x (oppAll G i c) =
      amplified ((x (G.decodePlayer j)).prob (G.decodeHist g) (G.decodeAct (G.decodePlayer j) c)) := by
  rw [readerCode, P4.RobustD1Relay.Proof.Enc.eval_coin (fun _ => 0),
    P4.RobustD1Relay.Proof.Enc.eval_leaf (fun _ => 0) x i hc hc, eval_majority _ _ _ _ _ hc,
    votes_seven]
  norm_num [clamp01, ratOfNat, amplified]
  ring

end Proof

namespace Proof

open Encodable
open P4.RobustD1Relay.Proof.Enc (jc zc leafC coinC sampleC fairC eighthC kill
  primZc primLeafC primBranch onListsKill onListsEncoder)
open P4.MainHardness.Proof (OnLists decodedWord primDecodedWord wordBound primWordBound
  entryHist primEntryHist onListsChild dead dead_agree)

theorem primScanStep : Primrec₂ scanStep := by
  let phase : RelayState × ℕ → ℕ := fun a => a.1.1
  let k : RelayState × ℕ → ℕ := fun a => a.1.2.1
  let u : RelayState × ℕ → ℕ := fun a => a.1.2.2.1
  have hp : Primrec phase := Primrec.fst.comp Primrec.fst
  have hk : Primrec k := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hu : Primrec u := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hc : Primrec (fun a : RelayState × ℕ => a.2) := Primrec.snd
  have tup (t : ℕ) {f g h : RelayState × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g)
      (hh : Primrec h) : Primrec (fun a => ((t, f a, g a, h a) : RelayState)) :=
    (Primrec.const t).pair (hf.pair (hg.pair hh))
  have off : Primrec (fun _ : RelayState × ℕ => ((3, 0, 0, 0) : RelayState)) := Primrec.const _
  have tag (t : ℕ) := Primrec.eq.comp hp (Primrec.const t)
  have move (t : ℕ) := Primrec.eq.comp hc (Primrec.const t)
  have h := Primrec.ite (tag 0)
    (Primrec.ite (move (jc 0 0)) (tup 1 hk (Primrec.const 0) (Primrec.const 0)) off)
    (Primrec.ite (tag 1)
      (Primrec.ite (move (jc 1 0)) (tup 0 (Primrec.succ.comp hk) (Primrec.const 0) (Primrec.const 0))
        (Primrec.ite ((move (jc 1 1)).and (Primrec.nat_le.comp (Primrec.const 6) hk))
          (tup 2 hk (Primrec.const 0) (Primrec.const 0)) off))
      (Primrec.ite (tag 2)
        (Primrec.ite (Primrec.eq.comp hc (primZc.comp hu))
          (tup 2 hk (Primrec.succ.comp hu) (Primrec.const 0)) (tup 4 hk hu hc))
        Primrec.fst))
  exact h.to₂

theorem primScan : Primrec scan :=
  (Primrec.list_foldl Primrec.id (Primrec.const ((0, 0, 0, 0) : RelayState))
    (primScanStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    (fun _ => rfl)

theorem primMajority (n v : ℕ) :
    Primrec (fun a : ℕ × ℕ × ℕ => majorityCode a.1 a.2.1 a.2.2 n v) := by
  have c : Primrec (fun a : ℕ × ℕ × ℕ => a.2.2) := Primrec.snd.comp Primrec.snd
  induction n generalizing v with
  | zero =>
    by_cases h : 4 ≤ v
    · simpa only [majorityCode, ite_eq_left h] using primLeafC.comp c
    · simpa only [majorityCode, ite_eq_right h] using
        primLeafC.comp (Primrec.nat_sub.comp (Primrec.const 1) c)
  | succ n ih =>
    have br {f g : ℕ × ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
        Primrec (fun a : ℕ × ℕ × ℕ => sampleC a.1 a.2.1 (encode [f a, g a])) :=
      (primBranch 2).comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.encode.comp (Primrec.list_cons.comp hf
          (Primrec.list_cons.comp hg (Primrec.const []))))))
    exact (Primrec.ite (Primrec.eq.comp c (Primrec.const 0))
      (br (ih (v+1)) (ih v)) (br (ih v) (ih (v+1)))).of_eq (fun _ => rfl)

theorem primReader : Primrec (fun a : ℕ × ℕ × ℕ => readerCode a.1 a.2.1 a.2.2) :=
  (primBranch 1).comp ((Primrec.const (Nat.pair 2 2)).pair
    ((primLeafC.comp (Primrec.snd.comp Primrec.snd)).pair (primMajority 7 0)))

theorem primTerminal : Primrec terminalCode :=
  (Primrec.cond Primrec.id (Primrec.const (leafC 0))
    (Primrec.const (coinC (Nat.pair 2 2) (leafC 0) (leafC 1)))).of_eq (by intro b; cases b <;> rfl)

theorem onListsRelayTree : OnLists (fun p (a : ℕ × List ℕ) => relayTree p a.1 a.2) := by
  let α := ℕ × List ℕ
  let scan' : α → RelayState := fun a => scan a.2
  have ps : Primrec scan' := primScan.comp Primrec.snd
  have phase : Primrec (fun a => (scan' a).1) := Primrec.fst.comp ps
  have rest : Primrec (fun a => (scan' a).2) := Primrec.snd.comp ps
  have k : Primrec (fun a => (scan' a).2.1) := Primrec.fst.comp rest
  have rest' : Primrec (fun a => (scan' a).2.2) := Primrec.snd.comp rest
  have u : Primrec (fun a => (scan' a).2.2.1) := Primrec.fst.comp rest'
  have c : Primrec (fun a => (scan' a).2.2.2) := Primrec.snd.comp rest'
  have σ := primDecodedWord.comp (Primrec.nat_sub.comp k (Primrec.const 6))
  have prev := Primrec.nat_sub.comp u (Primrec.const 1)
  have reader := primReader.comp (u.pair
    ((Primrec.encode.comp (Primrec.list_take.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) k)
        (Primrec.const 2)) u) Primrec.snd)).pair (Primrec.nat_mod.comp u (Primrec.const 2))))
  have stop := OnLists.map₂ Primrec.and
    (OnLists.pure (Primrec.nat_le.comp (Primrec.const 1) u).decide)
    (onListsKill.comp (OnLists.pure (σ.pair prev)))
  have terminal := OnLists.map primTerminal ((onListsChild false).comp (OnLists.pure (σ.pair prev)))
  have tag (t : ℕ) : PrimrecPred (fun a : List ℕ × α => (scan' a.2).1 = t) :=
    (Primrec.eq.comp phase (Primrec.const t)).comp Primrec.snd
  have row : PrimrecPred (fun a : List ℕ × α => a.2.1 = 0) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)
  have wait : PrimrecPred (fun a : List ℕ × α => a.2.1 = ((scan' a.2).2.2.1+1)%2) := (Primrec.eq.comp (Primrec.fst : Primrec (fun a : α => a.1))
    (Primrec.nat_mod.comp (Primrec.succ.comp u) (Primrec.const 2))).comp Primrec.snd
  have fairMove : PrimrecPred (fun a : List ℕ × α => (scan' a.2).2.2.2 =
      (if (scan' a.2).2.2.1 % 2 = 0 then jc 0 1 else jc 1 1)) := (Primrec.eq.comp c (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp u (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const (jc 0 1)) (Primrec.const (jc 1 1)))).comp Primrec.snd
  let pconst (n : ℕ) : Primrec (fun _ : List ℕ × α => n) := Primrec.const n
  have proof := Primrec.ite (tag 0)
    (Primrec.ite row (pconst (coinC eighthC (leafC 0) (leafC 1))) (pconst (leafC 0)))
    (Primrec.ite (tag 1)
      (Primrec.ite row (pconst (coinC eighthC (leafC 0) (leafC 1))) (pconst (leafC 1)))
      (Primrec.ite ((tag 2).or (tag 4))
        (Primrec.cond stop terminal (Primrec.ite wait (reader.comp Primrec.snd)
          (Primrec.ite (tag 2) (pconst (coinC (Nat.pair 10 13) (leafC 0) (leafC 1)))
            (Primrec.ite fairMove (pconst fairC) (pconst (leafC 0))))))
        (pconst (leafC 0))))
  refine proof.of_eq ?_
  rintro ⟨oracle, i, l⟩
  let p := fun n => oracle.getD n 0
  change _ = relayTree p i l
  rcases hs : scan l with ⟨f, k', u', c'⟩
  by_cases hk : kill p (decodedWord (k'-6)) (u'-1) = true
  all_goals simp [relayTree, hs, scan', hk, p, Bool.cond_eq_ite]

theorem onListsNewEncoder : OnLists encoder := by
  let field := Primrec.fst.comp Primrec.unpair
  let second := Primrec.snd.comp Primrec.unpair
  have test : PrimrecPred (fun n : ℕ => n.unpair.1 = 6 ∧ n.unpair.2.unpair.2.unpair.1 = 0) :=
    (Primrec.eq.comp field (Primrec.const 6)).and
      (Primrec.eq.comp (field.comp (second.comp second)) (Primrec.const 0))
  have old : Primrec (P4.RobustD1Relay.Proof.Enc.encoder (fun _ => 0)) := by
    have he : Primrec (fun a : List ℕ × ℕ =>
        P4.RobustD1Relay.Proof.Enc.encoder (fun j => a.1.getD j 0) a.2) := onListsEncoder
    have h := he.comp ((Primrec.const ([] : List ℕ)).pair (Primrec.id : Primrec (id : ℕ → ℕ)))
    exact h.of_eq (fun _ => rfl)
  have tr := onListsRelayTree.comp (OnLists.pure ((field.comp second).pair primEntryHist))
  exact (Primrec.ite (test.comp Primrec.snd) tr (old.comp Primrec.snd)).of_eq (fun _ => rfl)

def encoderBound (n : ℕ) : ℕ :=
  wordBound ((decodedWord ((scan (entryHist n)).2.1 - 6)).length + 1 + (scan (entryHist n)).2.2.1)

theorem primEncoderBound : Primrec encoderBound := by
  have hs : Primrec (fun n => (scan (entryHist n)).2) :=
    Primrec.snd.comp (primScan.comp primEntryHist)
  exact primWordBound.comp (Primrec.nat_add.comp (Primrec.succ.comp
    (Primrec.list_length.comp (primDecodedWord.comp (Primrec.nat_sub.comp
      (Primrec.fst.comp hs) (Primrec.const 6))))) (Primrec.fst.comp (Primrec.snd.comp hs)))

theorem encoder_agree {p q : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < encoderBound n, p j = q j) : encoder p n = encoder q n := by
  unfold encoder
  split
  · change relayTree p _ (entryHist n) = relayTree q _ (entryHist n)
    rcases hs : scan (entryHist n) with ⟨f,k,u,c⟩
    have hd (b : Bool) : dead p (decodedWord (k-6) ++ [b]) (u-1) =
        dead q (decodedWord (k-6) ++ [b]) (u-1) := by
      apply dead_agree (B := (decodedWord (k-6)).length + 1 + u) (by simp)
      simpa only [encoderBound, hs] using h
    have hk : kill p (decodedWord (k-6)) (u-1) = kill q (decodedWord (k-6)) (u-1) := by
      unfold kill
      rw [hd false, hd true]
    simp only [relayTree, hs, hk, hd false]
  · rfl

theorem realizes_encoder : ∃ H : OCode, ∀ p, Realizes H p (encoder p) :=
  P4.MainHardness.Proof.realizes_of_bound onListsNewEncoder primEncoderBound encoder_agree

end Proof

namespace Proof

open Encodable
open P4.RobustD1Relay.Proof.Relay (oppAll relayer waiter zAct path)
open P4.RobustD1Relay.Proof (roles_ne relayer_val waiter_val path_succ path_length
  z_relay z_wait opp_z_relay opp_z_wait join_own opp_join)
open P4.RobustD1Relay.Proof.Enc (jc zc jm leafC coinC fairC eighthC kill jc_inj)
open P4.MainHardness.Proof (decodedWord dead)

def spineA : ℕ → G.History := P4.RobustD1Relay.Proof.Enc.spineA (fun _ => 0)
def spineB (k : ℕ) : G.History := spineA k ++ [jm G 0 0]
def entrance (k : ℕ) : G.History := spineB k ++ [jm G 1 1]
def level (k u : ℕ) : G.History := path G (entrance k) u
def state (h : G.History) : RelayState := scan (h.map codeJoint)

theorem spineA_succ (k : ℕ) : spineA (k+1) = spineB k ++ [jm G 1 0] :=
  P4.RobustD1Relay.Proof.Enc.spineA_succ (fun _ => 0) k
theorem level_zero (k : ℕ) : level k 0 = entrance k := by simp [level, path]
theorem level_succ (k u : ℕ) : level k (u+1) = level k u ++ [zAct G u] :=
  path_succ _ _
theorem state_snoc (h : G.History) (z : G.JointAction) :
    state (h ++ [z]) = scanStep (state h) (codeJoint z) := by
  simp only [state, List.map_append, List.map_singleton, scan_snoc]

theorem code_jm {r c : ℕ} (hr : r ≤ 1) (hc : c ≤ 1) :
    codeJoint (jm G r c) = jc r c :=
  P4.RobustD1Relay.Proof.Enc.code_jm (fun _ => 0) hr hc

theorem code_z (u : ℕ) : codeJoint (zAct G u) = zc u :=
  P4.RobustD1Relay.Proof.Enc.code_zAct (fun _ => 0) u

theorem state_A (k : ℕ) : state (spineA k) = (0,k,0,0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spineA_succ, state_snoc, spineB, state_snoc, ih, code_jm (by decide) (by decide),
      code_jm (by decide) (by decide)]
    rfl

theorem state_B (k : ℕ) : state (spineB k) = (1,k,0,0) := by
  rw [spineB, state_snoc, state_A, code_jm (by decide) (by decide)]
  rfl

theorem state_level {k : ℕ} (hk : 6 ≤ k) (u : ℕ) : state (level k u) = (2,k,u,0) := by
  induction u with
  | zero =>
    rw [level_zero, entrance, state_snoc, state_B, code_jm (by decide) (by decide)]
    simp [scanStep, hk, jc_inj]
  | succ u ih =>
    rw [level_succ, state_snoc, ih, code_z]
    simp [scanStep]

theorem state_append {h : G.History} {s : RelayState} (hs : state h = s)
    (fixed : ∀ c, scanStep s c = s) (l : G.History) : state (h ++ l) = s := by
  simp only [state, List.map_append, scan, List.foldl_append] at hs ⊢
  rw [hs]
  induction l with
  | nil => rfl
  | cons a t ih => simpa [fixed] using ih

theorem level_length (k u : ℕ) : (level k u).length = 2*k+2+u := by
  rw [level, path_length]
  have h (k : ℕ) : (spineA k).length = 2*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [spineA_succ, spineB]
      simp only [List.length_append, List.length_singleton, ih]
      omega
  simp [entrance, spineB, h]

theorem level_prefix {k u : ℕ} {h : G.History} (hp : level k u <+: h) :
    h.take (2*k+2+u) = level k u := by
  obtain ⟨l, rfl⟩ := hp
  rw [← level_length]
  simp

theorem kernel_tree (p : ℕ → ℕ) (x : Profile G) (i : G.Player) (h : G.History)
    (d : G.OppAction i) :
    (encoded p).kernel x i 2 h d = (G.decodeTree i (relayTree p i (h.map codeJoint))).eval x d := by
  change ((encoded p).tree i 0 h).eval x d = _
  rw [tree_eq]

theorem kernel_complement (p : ℕ → ℕ) (x : Profile G) (i : G.Player) (h : G.History)
    {c : ℕ} (hc : c ≤ 1) :
    (encoded p).kernel x i 2 h (oppAll G i (1-c)) =
      1 - (encoded p).kernel x i 2 h (oppAll G i c) := by
  classical
  have hs := (P4.BayesSpine.main_result.2.2.1 (encoded p) x i 2 h).2
  rw [P4.RobustD1Relay.Proof.opps (encoded_mp p) i, Finset.sum_insert (by
    simp [P4.RobustD1Relay.Proof.opp_ne (encoded_mp p) i]), Finset.sum_singleton] at hs
  have he : c = 0 ∨ c = 1 := by omega
  rcases he with rfl | rfl <;> norm_num at * <;> linarith only [hs]

theorem reader_kernel (p : ℕ → ℕ) (x : Profile G) {k u : ℕ} {h : G.History}
    (hs : state h = (2,k,u,0) ∨ ∃ c, state h = (4,k,u,c))
    (hp : level k u <+: h)
    (ha : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) :
    (encoded p).kernel x (waiter G u) 2 h (oppAll G (waiter G u) (u%2)) =
      amplified ((x (relayer G u)).prob (level k u) (G.decodeAct (relayer G u) (u%2))) := by
  have hh (f c : ℕ) (hs : state h = (f,k,u,c)) (hf : f = 2 ∨ f = 4) :
      relayTree p (waiter G u) (h.map codeJoint) =
        readerCode u (encode ((h.map codeJoint).take (2*k+2+u))) (u%2) := by
    change scan (h.map codeJoint) = _ at hs
    rcases hf with rfl | rfl <;>
      simp [relayTree, hs, ha, waiter_val (encoded_mp p)]
  rw [kernel_tree]
  rcases hs with hs | ⟨c, hs⟩
  · rw [hh 2 0 hs (Or.inl rfl), eval_reader _ _ _ _ _ (by omega), code_prefix, level_prefix hp]
    rfl
  · rw [hh 4 c hs (Or.inr rfl), eval_reader _ _ _ _ _ (by omega), code_prefix, level_prefix hp]
    rfl

theorem move_join (i : G.Player) (a c : ℕ) :
    G.join i (G.decodeAct i a) (oppAll G i c) =
      if i = 0 then jm G a c else jm G c a := by
  have hi := P4.RobustD1Relay.Proof.Enc.player_cases (p := fun _ => 0) i
  rcases hi with rfl | rfl <;> funext j <;> fin_cases j <;> rfl

end Proof

namespace Proof

open scoped BigOperators
open P4.RobustD1Relay.Proof (envelope winningOpp post_dist opps opp_ne
  actions action_ne action_val opp_join optimal_upper)
open P4.RobustD1Relay.Proof.Relay (oppAll)

section ActionBounds

variable {I : Instance} {x : Profile I.G} {i : I.G.Player}

def ValueBand (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (v : ℝ) : Prop :=
  envelope x i 0 v h ≤ (I.Vstar x i h).toReal ∧
  (I.Vstar x i h).toReal ≤ envelope x i 1 v h

noncomputable def play (I : Instance) (i : I.G.Player) (h : I.G.History) (a c : ℕ) :
    I.G.History := h ++ [I.G.join i (I.G.decodeAct i a) (oppAll I.G i c)]

noncomputable def weighted (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (a c : ℕ) (u v : ℝ) : ℝ :=
  (I.kernel x i 2 h (oppAll I.G i (winningOpp i a)) +
    I.kernel x i 2 h (oppAll I.G i c)*u + (1-I.kernel x i 2 h (oppAll I.G i c))*v)/2

variable (mp : I.G.IsMatchingPennies (1/2)) (hv : I.Valid)
  (ht : ∀ i t, I.w i (t+3) = 0)

include mp in
theorem opp_split {c : ℕ} (hc : c ≤ 1) (d : I.G.OppAction i) :
    d = oppAll I.G i c ∨ d = oppAll I.G i (1-c) := by
  classical
  have he : c = 0 ∨ c = 1 := by omega
  have hd : d ∈ (Finset.univ : Finset (I.G.OppAction i)) := Finset.mem_univ _
  rw [opps mp i] at hd
  rcases he with rfl | rfl
  · simpa using hd
  · simpa [or_comm] using hd

include mp in
theorem play_ne (h : I.G.History) (a : ℕ) {c : ℕ} (hc : c ≤ 1) :
    play I i h a c ≠ play I i h a (1-c) := by
  intro e
  have hh := List.append_cancel_left e
  have hj := List.singleton_inj.mp hh
  have ho := congrArg (I.G.opp i) hj
  rw [opp_join, opp_join] at ho
  have he : c = 0 ∨ c = 1 := by omega
  rcases he with rfl | rfl
  · exact opp_ne mp i ho
  · exact opp_ne mp i ho.symm

include mp hv ht in
theorem q_pair_upper (h : I.G.History) {a c : ℕ} (ha : a ≤ 1) (hc : c ≤ 1) (v w : ℝ)
    (hcv : let g := play I i h a c
      (I.Vstar x i g).toReal ≤ envelope x i 1 v g)
    (hcw : let g := play I i h a (1-c)
      (I.Vstar x i g).toReal ≤ envelope x i 1 w g) :
    I.Qstar x i h (I.G.decodeAct i a) ≤ envelope x i 1 (weighted x i h a c v w) h := by
  classical
  let f (g : I.G.History) := if g = play I i h a c then v else w
  have he := play_ne mp (i := i) h a hc
  have hi : ∀ d : I.G.OppAction i, (I.Vstar x i (h ++ [I.G.join i (I.G.decodeAct i a) d])).toReal ≤
      envelope x i 1 (f (h ++ [I.G.join i (I.G.decodeAct i a) d])) (h ++ [I.G.join i (I.G.decodeAct i a) d]) := by
    intro d
    rcases opp_split mp hc d with e | e
    · simpa only [e, ← play.eq_def, f, ite_eq_left rfl] using hcv
    · simpa only [e, ← play.eq_def, f, ite_eq_right he.symm] using hcw
  have hb : I.kernel x i 2 h (oppAll I.G i c) = 1 - I.kernel x i 2 h (oppAll I.G i (1-c)) := by
    have hs := (P4.BayesSpine.main_result.2.2.1 I x i 2 h).2
    rw [opps mp i, Finset.sum_insert (by simpa using opp_ne mp i), Finset.sum_singleton] at hs
    have he' : c = 0 ∨ c = 1 := by omega
    rcases he' with rfl | rfl <;> norm_num at * <;> linarith only [hs]
  have hq := q_upper mp hv ht f h (I.G.decodeAct i a) hi
  rw [typeBackup_binary mp h ha hc f hb] at hq
  simpa only [weighted, ← play.eq_def, f, ite_eq_left rfl, ite_eq_right he.symm] using hq

include mp hv ht in
theorem q_pair_lower (h : I.G.History) {a c : ℕ} (ha : a ≤ 1) (hc : c ≤ 1) (v w : ℝ)
    (hcv : let g := play I i h a c
      envelope x i 0 v g ≤ (I.Vstar x i g).toReal)
    (hcw : let g := play I i h a (1-c)
      envelope x i 0 w g ≤ (I.Vstar x i g).toReal) :
    envelope x i 0 (weighted x i h a c v w) h ≤ I.Qstar x i h (I.G.decodeAct i a) := by
  classical
  let f (g : I.G.History) := if g = play I i h a c then v else w
  have he := play_ne mp (i := i) h a hc
  have hi : ∀ d : I.G.OppAction i, envelope x i 0
      (f (h ++ [I.G.join i (I.G.decodeAct i a) d])) (h ++ [I.G.join i (I.G.decodeAct i a) d]) ≤
      (I.Vstar x i (h ++ [I.G.join i (I.G.decodeAct i a) d])).toReal := by
    intro d
    rcases opp_split mp hc d with e | e
    · simpa only [e, ← play.eq_def, f, ite_eq_left rfl] using hcv
    · simpa only [e, ← play.eq_def, f, ite_eq_right he.symm] using hcw
  have hb : I.kernel x i 2 h (oppAll I.G i c) = 1 - I.kernel x i 2 h (oppAll I.G i (1-c)) := by
    have hs := (P4.BayesSpine.main_result.2.2.1 I x i 2 h).2
    rw [opps mp i, Finset.sum_insert (by simpa using opp_ne mp i), Finset.sum_singleton] at hs
    have he' : c = 0 ∨ c = 1 := by omega
    rcases he' with rfl | rfl <;> norm_num at * <;> linarith only [hs]
  have hq := q_lower mp hv ht f h (I.G.decodeAct i a) hi
  rw [typeBackup_binary mp h ha hc f hb] at hq
  simpa only [weighted, ← play.eq_def, f, ite_eq_left rfl, ite_eq_right he.symm] using hq

include hv in
theorem value_from_q (h : I.G.History) {v : ℝ}
    (hi : ∃ a : I.G.Act i, envelope x i 0 v h ≤ I.Qstar x i h a)
    (hs : ∀ a : I.G.Act i, I.Qstar x i h a ≤ envelope x i 1 v h) :
    ValueBand x i h v := by
  have hV := P4.Bellman.main_result.2.1 I hv x i h
  have hb : BddAbove (Set.range (I.Qstar x i h)) := ⟨_, by rintro _ ⟨a,rfl⟩; exact hs a⟩
  obtain ⟨a, ha⟩ := hi
  unfold ValueBand
  rw [hV, EReal.toReal_coe]
  refine ⟨ha.trans (le_ciSup hb a), ?_⟩
  let _ : Nonempty (I.G.Act i) := ⟨I.G.decodeAct i 0⟩
  exact ciSup_le hs

theorem q_gap_from_band {h : I.G.History} {a b : I.G.Act i} {u v : ℝ}
    (hlo : envelope x i 0 u h ≤ I.Qstar x i h a)
    (hhi : I.Qstar x i h b ≤ envelope x i 1 v h) :
    I.posterior x i h 2 * (u-v) - I.posterior x i h 0 ≤
      I.Qstar x i h a - I.Qstar x i h b := by
  unfold envelope at hlo hhi
  nlinarith only [hlo, hhi]

end ActionBounds

end Proof

namespace Proof

open P4.RobustD1Relay.Proof.Relay (oppAll relayer waiter zAct)
open P4.RobustD1Relay.Proof (envelope winningOpp wait_winningOpp relay_winningOpp
  reward_eq post_dist Ratios gap advance peer noise)
open P4.RobustD1Relay.Proof.Enc (jc zc jm leafC coinC fairC eighthC kill jc_inj
  eval_leaf eval_coin eval_fair half_val eighth_val)
open P4.MainHardness.Proof (decodedWord dead)

variable {p : ℕ → ℕ} {x : Profile G}

abbrev MP := P4.RobustD1Relay.Proof.Enc.instance_mp (fun _ => 0)

noncomputable def relayProb (x : Profile G) (k u : ℕ) : ℝ :=
  (x (relayer G u)).prob (level k u) (G.decodeAct (relayer G u) (u%2))

theorem prob_nonneg (i : G.Player) (h : G.History) (a : G.Act i) :
    0 ≤ (x i).prob h a := (x i).nonneg h a

theorem prob_le_one (i : G.Player) (h : G.History) (a : G.Act i) :
    (x i).prob h a ≤ 1 :=
  P4.RobustD1Relay.Proof.Enc.prob_le_one (p := fun _ => 0) i h a

theorem other_prob (i : G.Player) (h : G.History) {a : ℕ} (ha : a ≤ 1) :
    (x i).prob h (G.decodeAct i (1-a)) = 1 - (x i).prob h (G.decodeAct i a) := by
  have hs := (x i).sum_one h
  change ∑ e : Fin 2, (x i).prob h e = 1 at hs
  rw [Fin.sum_univ_two] at hs
  have he : a = 0 ∨ a = 1 := by omega
  rcases he with rfl | rfl
  · change (x i).prob h 1 = 1 - (x i).prob h 0
    linarith
  · change (x i).prob h 0 = 1 - (x i).prob h 1
    linarith

theorem value_const_state (s : RelayState) (fixed : ∀ c, scanStep s c = s)
    (h : G.History) (hs : state h = s) (i : G.Player) {a : ℕ} (ha : a ≤ 1)
    {v : ℝ} (hv0 : 1/2 ≤ v) (hv1 : v ≤ 1)
    (hk : ∀ g, state g = s → h <+: g →
      (encoded p).kernel x i 2 g (oppAll G i (winningOpp i a)) = v) :
    ValueBand (I := encoded p) x i h v :=
  constant_band (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2
    (fun g => state g = s ∧ h <+: g)
    (fun g hg z => ⟨state_append hg.1 fixed [z], hg.2.trans (List.prefix_append _ _)⟩)
    ha hv0 hv1 (fun g hg => hk g hg.1 hg.2) h ⟨hs, List.prefix_rfl⟩

theorem exit_value (h : G.History) (hs : state h = (3,0,0,0)) (i : G.Player) :
    ValueBand (I := encoded p) x i h 1 := by
  let a := if i.val = 0 then 0 else 1
  have ha : a ≤ 1 := by dsimp [a]; split <;> decide
  apply value_const_state _ (fun _ => rfl) h hs i ha (by norm_num) le_rfl
  intro g hg _
  have e : winningOpp i a = 0 := by by_cases hi : i.val = 0 <;> simp [winningOpp, a, hi]
  change scan (g.map codeJoint) = _ at hg
  rw [kernel_tree, e, show relayTree p i (g.map codeJoint) = leafC 0 by simp [relayTree, hg],
    eval_leaf (fun _ => 0) x i (by decide) (by decide)]
  rfl

theorem reader_exit_value {k u c : ℕ} {h : G.History} (hs : state h = (4,k,u,c))
    (hpre : level k u <+: h)
    (ha : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) :
    ValueBand (I := encoded p) x (waiter G u) h (amplified (relayProb x k u)) := by
  have hb := amplified_bounds (prob_nonneg (x := x) (relayer G u) (level k u) _)
    (prob_le_one (x := x) (relayer G u) (level k u) (G.decodeAct (relayer G u) (u%2)))
  apply value_const_state _ (fun _ => rfl) h hs (waiter G u) (a := 1) (by decide)
    (by linarith [hb.1]) hb.2.1
  intro g hg hprefix
  rw [wait_winningOpp MP]
  exact reader_kernel p x (Or.inr ⟨c, hg⟩) (hpre.trans hprefix) ha

theorem relayer_cases {u : ℕ} (hu : u % 2 = 0) :
    relayer G u = 0 ∧ waiter G u = 1 := by
  constructor
  · exact Fin.ext ((P4.RobustD1Relay.Proof.relayer_val MP u).trans hu)
  · apply Fin.ext
    rw [P4.RobustD1Relay.Proof.waiter_val MP]
    first | (change (u+1)%2 = 1; omega) | (change (u+1)%2 = 0; omega)

theorem relayer_cases' {u : ℕ} (hu : u % 2 ≠ 0) :
    relayer G u = 1 ∧ waiter G u = 0 := by
  constructor
  · apply Fin.ext
    rw [P4.RobustD1Relay.Proof.relayer_val MP]
    change u%2 = 1
    omega
  · apply Fin.ext
    rw [P4.RobustD1Relay.Proof.waiter_val MP]
    first | (change (u+1)%2 = 1; omega) | (change (u+1)%2 = 0; omega)

theorem reader_child_forward (k u : ℕ) :
    play (encoded p) (waiter G u) (level k u) 0 (u%2) = level k (u+1) := by
  rw [play, level_succ]
  congr 2
  rw [move_join, P4.RobustD1Relay.Proof.Enc.zAct_eq]
  by_cases hu : u%2 = 0
  · simp [hu, (relayer_cases hu).2]
  · have h1 : u%2 = 1 := by omega
    simp [h1, (relayer_cases' hu).2]

theorem reader_child_exit {k u : ℕ} (hk : 6 ≤ k) {a c : ℕ}
    (hne : a ≠ 0 ∨ c ≠ u%2) (ha : a ≤ 1) (hc : c ≤ 1) :
    ∃ z, state (play (encoded p) (waiter G u) (level k u) a c) = (4,k,u,z) := by
  unfold play
  rw [state_snoc, state_level hk, move_join]
  have hne' : codeJoint (if waiter G u = 0 then jm G a c else jm G c a) ≠ zc u := by
    by_cases hu : u%2 = 0
    · rw [(relayer_cases hu).2, ite_eq_right (by decide : (1 : G.Player) ≠ 0), code_jm hc ha]
      simpa only [zc, hu, ne_eq, jc_inj, not_and_or, or_comm] using hne
    · rw [(relayer_cases' hu).2, ite_eq_left rfl, code_jm ha hc]
      simpa only [zc, ne_eq, jc_inj, not_and_or] using hne
  exact ⟨codeJoint (if waiter G u = 0 then jm G a c else jm G c a), by simp [scanStep, hne']⟩

theorem reader_play_exit {k u : ℕ} (hk : 6 ≤ k) {a c : ℕ}
    (hne : a ≠ 0 ∨ c ≠ u%2) (ha : a ≤ 1) (hc : c ≤ 1)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) :
    ValueBand (I := encoded p) x (waiter G u) (play (encoded p) (waiter G u) (level k u) a c)
      (amplified (relayProb x k u)) := by
  obtain ⟨z, hz⟩ := reader_child_exit (p := p) hk hne ha hc
  exact reader_exit_value hz (List.prefix_append _ _) halt

theorem reader_band_gap {k u : ℕ} (hk : 6 ≤ k)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) :
    let i := waiter G u
    let h := level k u
    ValueBand (I := encoded p) x i h (amplified (relayProb x k u)) ∧
      (encoded p).posterior x i h 2 * (1/18 : ℝ) - (encoded p).posterior x i h 0 ≤
      (encoded p).Qstar x i h (G.decodeAct i 1) - (encoded p).Qstar x i h (G.decodeAct i 0) := by
  let I := encoded p
  let i := waiter G u
  let h := level k u
  let c := u%2
  let v := amplified (relayProb x k u)
  have hc : c ≤ 1 := by dsimp [c]; omega
  have hc' : 1-c ≤ 1 := by omega
  have hn : 1-c ≠ c := by omega
  have hv := amplified_bounds (prob_nonneg (x := x) (relayer G u) h _)
    (prob_le_one (x := x) (relayer G u) h (G.decodeAct (relayer G u) c))
  change 2/3 ≤ v ∧ v ≤ 1 ∧ relayProb x k u ≤ v at hv
  have he {a b : ℕ} (hab : a ≠ 0 ∨ b ≠ c) (ha : a ≤ 1) (hb : b ≤ 1) :
      ValueBand (I := I) x i (play I i h a b) v := reader_play_exit (p := p) (x := x) hk hab ha hb halt
  have hwin : winningOpp i 1 = c := wait_winningOpp MP u
  have hlose : winningOpp i 0 = 1-c := by
    change winningOpp (waiter G u) 0 = 1-u%2
    by_cases hu : u%2 = 0
    · rw [(relayer_cases hu).2, hu]
      rfl
    · rw [(relayer_cases' hu).2, show u%2 = 1 by omega]
      rfl
  have hkernel : I.kernel x i 2 h (oppAll G i c) = v :=
    reader_kernel p x (Or.inl (state_level hk u)) List.prefix_rfl halt
  have hcomp := kernel_complement p x i h hc
  have hg : weighted (I := I) x i h 1 c v v = v := by
    rw [weighted, hwin, hkernel]
    ring
  have hb : weighted (I := I) x i h 0 c 1 v = (1+v-v^2)/2 := by
    rw [weighted, hlose, hcomp, hkernel]
    ring
  have e1 := he (a := 1) (b := c) (Or.inl (by decide : (1 : ℕ) ≠ 0)) (by decide : 1 ≤ 1) hc
  have e2 := he (a := 1) (b := 1-c) (Or.inl (by decide : (1 : ℕ) ≠ 0)) (by decide : 1 ≤ 1) hc'
  have e3 := he (a := 0) (b := 1-c) (Or.inr hn) (Nat.zero_le _) hc'
  have hlow := q_pair_lower (I := encoded p) (x := x) (i := i) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 h
    (by decide : 1 ≤ 1) hc v v e1.1 e2.1
  have hgood := q_pair_upper (I := encoded p) (x := x) (i := i) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 h
    (by decide : 1 ≤ 1) hc v v e1.2 e2.2
  have hbad := q_pair_upper (I := encoded p) (x := x) (i := i) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 h
    (by decide : 0 ≤ 1) hc 1 v (P4.RobustD1Relay.Proof.optimal_upper (I := encoded p) (x := x) (i := i) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 _) e3.2
  rw [hg] at hlow hgood
  rw [hb] at hbad
  have hgap : (1/18 : ℝ) ≤ v - (1+v-v^2)/2 := by nlinarith only [hv.1, sq_nonneg (v-2/3)]
  have heq : ∀ a : G.Act i, a = G.decodeAct i 1 ∨ a = G.decodeAct i 0 := by
    intro a
    have hlt : (a : ℕ) < 2 := a.isLt
    have he : (a : ℕ) = 1 ∨ (a : ℕ) = 0 := by omega
    exact he.imp Fin.ext Fin.ext
  refine ⟨value_from_q (I := encoded p) (encoded_valid p) h ⟨_, hlow⟩ (fun a => ?_), ?_⟩
  · rcases heq a with rfl | rfl
    · exact hgood
    · exact hbad.trans (backup_band (I := encoded p) (x := x) (i := i) (encoded_valid p) 1 h _ _ (by linarith only [hgap]))
  · have hgap' := q_gap_from_band (I := I) hlow hbad
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hgap
      ((post_dist (I := encoded p) (x := x) (i := i) (encoded_valid p) h).1 2)) _).trans hgap'

end Proof

namespace Proof

open P4.RobustD1Relay.Proof.Relay (oppAll relayer waiter zAct)
open P4.RobustD1Relay.Proof (envelope winningOpp relay_winningOpp post_dist Ratios
  advance peer noise opp_z_wait opp_z_relay)
open P4.RobustD1Relay.Proof.Enc (jc zc jm leafC coinC fairC eighthC kill jc_inj
  eval_leaf eval_coin eval_fair half_val eighth_val)
open P4.MainHardness.Proof (decodedWord dead)

variable {p : ℕ → ℕ} {x : Profile G}

theorem relayer_child_forward (k u : ℕ) :
    play (encoded p) (relayer G u) (level k u) (u%2) 0 = level k (u+1) := by
  rw [play, level_succ]
  congr 2
  rw [move_join, P4.RobustD1Relay.Proof.Enc.zAct_eq]
  by_cases hu : u%2 = 0
  · simp [hu, (relayer_cases hu).1]
  · have h1 : u%2 = 1 := by omega
    simp [h1, (relayer_cases' hu).1]

theorem relayer_child_exit (p : ℕ → ℕ) {k u : ℕ} (hk : 6 ≤ k) {a c : ℕ}
    (hne : a ≠ u%2 ∨ c ≠ 0) (ha : a ≤ 1) (hc : c ≤ 1) :
    ∃ z, state (play (encoded p) (relayer G u) (level k u) a c) = (4,k,u,z) ∧
      (z = (if u%2 = 0 then jc 0 1 else jc 1 1) ↔ a = u%2 ∧ c = 1) := by
  unfold play
  rw [state_snoc, state_level hk, move_join]
  by_cases hu : u%2 = 0
  · rw [(relayer_cases hu).1, ite_eq_left rfl, code_jm ha hc]
    have hn : jc a c ≠ zc u := by simpa only [zc, hu, ne_eq, jc_inj, not_and_or] using hne
    refine ⟨jc a c, by simp [scanStep, hn], ?_⟩
    simp [jc_inj, hu]
  · have h1 : u%2 = 1 := by omega
    rw [(relayer_cases' hu).1, ite_eq_right (by decide : (1 : G.Player) ≠ 0), code_jm hc ha]
    have hn : jc c a ≠ zc u := by simpa only [zc, h1, ne_eq, jc_inj, not_and_or, or_comm] using hne
    refine ⟨jc c a, by simp [scanStep, hn], ?_⟩
    simp [jc_inj, h1, and_comm]

theorem relayer_exit_value {k u : ℕ} (hk : 6 ≤ k) {a c : ℕ}
    (hne : a ≠ u%2 ∨ c ≠ 0) (ha : a ≤ 1) (hc : c ≤ 1)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) :
    ValueBand (I := encoded p) x (relayer G u) (play (encoded p) (relayer G u) (level k u) a c)
      (if a = u%2 ∧ c = 1 then 1/2 else 1) := by
  let i := relayer G u
  obtain ⟨z, hz, he⟩ := relayer_child_exit p hk hne ha hc
  let b := if i.val = 0 then 0 else 1
  have hb : b ≤ 1 := by dsimp [b]; split <;> decide
  apply value_const_state _ (fun _ => rfl) _ hz i hb (by split <;> norm_num) (by split <;> norm_num)
  intro g hg _
  have hw : winningOpp i b = 0 := by by_cases hi : i.val = 0 <;> simp [winningOpp, b, hi]
  have hi : (i : ℕ) ≠ (u+1)%2 := by
    change (relayer G u : ℕ) ≠ _
    rw [P4.RobustD1Relay.Proof.relayer_val MP]
    omega
  change scan (g.map codeJoint) = _ at hg
  rw [kernel_tree, hw]
  have hr : relayTree p i (g.map codeJoint) =
      if a = u%2 ∧ c = 1 then fairC else leafC 0 := by
    simp [relayTree, hg, halt, hi, he]
  rw [hr]
  split
  · exact eval_fair (p := fun _ => 0) (x := x) i (by decide)
  · rw [eval_leaf (fun _ => 0) x i (by decide) (by decide)]
    rfl

theorem relayer_kernel {k u : ℕ} (hk : 6 ≤ k)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) :
    (encoded p).kernel x (relayer G u) 2 (level k u) (oppAll G (relayer G u) 0) = 9/14 := by
  have hi : (relayer G u : ℕ) ≠ (u+1)%2 := by
    rw [P4.RobustD1Relay.Proof.relayer_val MP]
    omega
  have hs : scan ((level k u).map codeJoint) = (2,k,u,0) := state_level hk u
  rw [kernel_tree, show relayTree p (relayer G u) ((level k u).map codeJoint) =
    coinC (Nat.pair 10 13) (leafC 0) (leafC 1) by simp [relayTree, hs, halt, hi]]
  rw [eval_coin (fun _ => 0), eval_leaf (fun _ => 0) x _ (by decide) (by decide),
    eval_leaf (fun _ => 0) x _ (by decide) (by decide)]
  norm_num [clamp01, ratOfNat]

noncomputable def terminalValue (b : Bool) : ℝ := if b then 1 else 2/3

theorem terminal_band {k S : ℕ} (hk : 6 ≤ k) {b : Bool}
    (stable : ∀ d ≥ S, kill p (decodedWord (k-6)) d = true ∧
      dead p (decodedWord (k-6) ++ [false]) d = b) (i : G.Player) :
    ValueBand (I := encoded p) x i (level k (S+1)) (terminalValue b) := by
  let R (h : G.History) := ∃ u ≥ S+1, ∃ f c, (f = 2 ∨ f = 4) ∧ state h = (f,k,u,c)
  have hc : ∀ h, R h → ∀ z, R (h ++ [z]) := by
    rintro h ⟨u, hu, f, c, rfl | rfl, hs⟩ z
    · by_cases hz : codeJoint z = zc u
      · exact ⟨u+1, by omega, 2, 0, Or.inl rfl, by rw [state_snoc, hs]; simp [scanStep,hz]⟩
      · exact ⟨u, hu, 4, codeJoint z, Or.inr rfl, by rw [state_snoc, hs]; simp [scanStep,hz]⟩
    · exact ⟨u, hu, 4, c, Or.inr rfl, by rw [state_snoc, hs]; rfl⟩
  let a := if i.val = 0 then 0 else 1
  have ha : a ≤ 1 := by dsimp [a]; split <;> decide
  have hw : winningOpp i a = 0 := by by_cases hi : i.val = 0 <;> simp [winningOpp, a, hi]
  apply constant_band (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 R hc ha
    (by cases b <;> norm_num [terminalValue]) (by cases b <;> norm_num [terminalValue])
  · rintro h ⟨u, hu, f, c, hf, hs⟩
    have hterm := stable (u-1) (by omega)
    have hpos : 1 ≤ u := by omega
    change scan (h.map codeJoint) = _ at hs
    have ht : relayTree p i (h.map codeJoint) = terminalCode b := by
      rcases hf with rfl | rfl <;> simp [relayTree, hs, hpos, hterm.1, hterm.2]
    rw [kernel_tree, hw, ht]
    cases b
    · rw [show terminalCode false = coinC (Nat.pair 2 2) (leafC 0) (leafC 1) by rfl, eval_coin (fun _ => 0), eval_leaf (fun _ => 0) x i (by decide) (by decide),
        eval_leaf (fun _ => 0) x i (by decide) (by decide)]
      norm_num [clamp01, ratOfNat, terminalValue]
    · rw [show terminalCode true = leafC 0 by rfl, eval_leaf (fun _ => 0) x i (by decide) (by decide)]
      rfl
  · exact ⟨S+1, le_rfl, 2, 0, Or.inl rfl, state_level hk _⟩

theorem relay_gaps {k u : ℕ} (hk : 6 ≤ k)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) (v : ℝ)
    (hv : ValueBand (I := encoded p) x (relayer G u) (level k (u+1)) v) :
    let I := encoded p
    let i := relayer G u
    let h := level k u
    let a := u%2
    let good := I.Qstar x i h (G.decodeAct i a)
    let bad := I.Qstar x i h (G.decodeAct i (1-a))
    (I.posterior x i h 2 * ((9/28)*(v-5/6)) - I.posterior x i h 0 ≤ good-bad) ∧
      (I.posterior x i h 2 * ((9/28)*(5/6-v)) - I.posterior x i h 0 ≤ bad-good) := by
  let I := encoded p
  let i := relayer G u
  let h := level k u
  let a := u%2
  have ha : a ≤ 1 := by dsimp [a]; omega
  have ha' : 1-a ≤ 1 := by omega
  have e0 : ValueBand (I := I) x i (play I i h a 0) v := by
    rw [show play I i h a 0 = level k (u+1) from relayer_child_forward k u]
    exact hv
  have e1 := relayer_exit_value (p := p) (x := x) hk (a := a) (c := 1) (Or.inr (by decide)) ha
    (by decide) halt
  have hyes : a = u%2 ∧ (1 : ℕ) = 1 := ⟨rfl, rfl⟩
  rw [ite_eq_left hyes] at e1
  have e2 := relayer_exit_value (p := p) (x := x) hk (a := 1-a) (c := 0)
    (Or.inl (by omega)) ha' (by decide) halt
  have e3 := relayer_exit_value (p := p) (x := x) hk (a := 1-a) (c := 1)
    (Or.inr (by decide)) ha' (by decide) halt
  have hne : 1-a ≠ u%2 := by change 1-a ≠ a; omega
  simp only [hne, false_and, ite_false] at e2 e3
  have hkernel : I.kernel x i 2 h (oppAll G i 0) = 9/14 := relayer_kernel (p := p) (x := x) hk halt
  have hcomp := kernel_complement p x i h (c := 0) (by decide : 0 ≤ 1)
  have wg : winningOpp i a = 0 := by
    change winningOpp (relayer G u) (u%2) = 0
    by_cases hu : u%2 = 0
    · rw [(relayer_cases hu).1, hu]
      rfl
    · rw [(relayer_cases' hu).1, show u%2 = 1 by omega]
      rfl
  have wb : winningOpp i (1-a) = 1 := by
    change winningOpp (relayer G u) (1-u%2) = 1
    by_cases hu : u%2 = 0
    · rw [(relayer_cases hu).1, hu]
      rfl
    · rw [(relayer_cases' hu).1, show u%2 = 1 by omega]
      rfl
  have eg : weighted (I := I) x i h a 0 v (1/2) = (9/14+(9/14)*v+(5/14)*(1/2))/2 := by
    rw [weighted, wg, hkernel]
    ring
  have eb : weighted (I := I) x i h (1-a) 0 1 1 = (5/14+1)/2 := by
    rw [weighted, wb, show oppAll G i 1 = oppAll G i (1-0) from rfl, hcomp, hkernel]
    ring
  have lo := q_pair_lower (I := encoded p) (x := x) (i := i) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 h ha (by decide : 0 ≤ 1)
    v (1/2) e0.1 e1.1
  have hi := q_pair_upper (I := encoded p) (x := x) (i := i) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 h ha (by decide : 0 ≤ 1)
    v (1/2) e0.2 e1.2
  have lo' := q_pair_lower (I := encoded p) (x := x) (i := i) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 h ha' (by decide : 0 ≤ 1)
    1 1 e2.1 e3.1
  have hi' := q_pair_upper (I := encoded p) (x := x) (i := i) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 h ha' (by decide : 0 ≤ 1)
    1 1 e2.2 e3.2
  rw [eg] at lo hi
  rw [eb] at lo' hi'
  have h1 := q_gap_from_band (I := I) lo hi'
  have h2 := q_gap_from_band (I := I) lo' hi
  constructor <;> nlinarith only [h1, h2]

end Proof

namespace Proof

open P4.RobustD1Relay.Proof.Relay (oppAll relayer waiter zAct)
open P4.RobustD1Relay.Proof (Ratios advance peer noise opp_z_wait opp_z_relay post_dist envelope)
open P4.RobustD1Relay.Proof.Enc (kill)
open P4.MainHardness.Proof (decodedWord dead)

variable {p : ℕ → ℕ} {x : Profile G}

theorem ratios_weaken {i : G.Player} {h : G.History} {r n s t : ℝ}
    (hh : Ratios (I := encoded p) x i h r n) (hr : r ≤ s) (hn : n ≤ t) :
    Ratios (I := encoded p) x i h s t :=
  let hp := (post_dist (I := encoded p) (x := x) (i := i) (encoded_valid p) h).1 2
  ⟨hh.1.trans (mul_le_mul_of_nonneg_right hr hp), hh.2.trans (mul_le_mul_of_nonneg_right hn hp)⟩

theorem update_ratios (i : G.Player) (h : G.History) (z : G.JointAction)
    {r n c₀ c₁ : ℝ} (hR : Ratios (I := encoded p) x i h r n) (hr : 0 ≤ r) (hn : 0 ≤ n)
    (k0 : (encoded p).kernel x i 0 h (G.opp i z) ≤ c₀ * (encoded p).kernel x i 2 h (G.opp i z))
    (k1 : (encoded p).kernel x i 1 h (G.opp i z) ≤ c₁ * (encoded p).kernel x i 2 h (G.opp i z)) :
    Ratios (I := encoded p) x i (h ++ [z]) (r*c₀) (n*c₁) :=
  ⟨advance (I := encoded p) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 i h z 0 hr hR.1 k0,
    advance (I := encoded p) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 i h z 1 hn hR.2 k1⟩

theorem reader_force {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k u : ℕ} (hk : 6 ≤ k)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true))
    (hr : Ratios (I := encoded p) x (waiter G u) (level k u) (1/12500) (1/40)) :
    (x (waiter G u)).prob (level k u) 0 ≤ 4/25 := by
  have hg := (reader_band_gap (p := p) (x := x) hk halt).2
  have hh := force (I := encoded p) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 he hx (level k u)
    (by decide : 1 ≤ 1) hr (by norm_num) (by norm_num) (by norm_num) hg
  exact hh.trans (by norm_num)

theorem relay_ratios_step {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k u : ℕ} (hk : 6 ≤ k)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true))
    (hr : ∀ i, Ratios (I := encoded p) x i (level k u) (1/12500) (1/40)) :
    ∀ i, Ratios (I := encoded p) x i (level k (u+1)) (1/12500) (1/40) := by
  have hi : ∀ i : G.Player, i = relayer G u ∨ i = waiter G u := by
    intro i
    have hc := P4.RobustD1Relay.Proof.Enc.player_cases (p := fun _ => 0) i
    by_cases h : u%2 = 0
    · rw [(relayer_cases h).1, (relayer_cases h).2]
      exact hc
    · rw [(relayer_cases' h).1, (relayer_cases' h).2]
      exact hc.symm
  intro i
  rw [level_succ]
  rcases hi i with rfl | rfl
  · have hh := update_ratios (relayer G u) (level k u) (zAct G u)
      (c₀ := 1) (c₁ := 1) (hr _) (by norm_num) (by norm_num)
    refine ratios_weaken (p := p) (x := x) (hh ?_ ?_) (by norm_num) (by norm_num)
    · rw [opp_z_relay MP, peer (I := encoded p) (encoded_mp p) _ ⟨waiter G u, (P4.RobustD1Relay.Proof.roles_ne MP u).symm⟩,
        relayer_kernel (p := p) (x := x) hk halt, one_mul]
      exact (reader_force (p := p) (x := x) he hx hk halt (hr _)).trans (by norm_num)
    · rw [opp_z_relay MP, noise (I := encoded p) (encoded_mp p), relayer_kernel (p := p) (x := x) hk halt]
      norm_num
  · have hh := update_ratios (waiter G u) (level k u) (zAct G u)
      (c₀ := 1) (c₁ := 1) (hr _) (by norm_num) (by norm_num)
    have hkernel := reader_kernel p x (Or.inl (state_level hk u)) List.prefix_rfl halt
    have hb := amplified_bounds (prob_nonneg (x := x) (relayer G u) (level k u) _)
      (prob_le_one (x := x) (relayer G u) (level k u) (G.decodeAct (relayer G u) (u%2)))
    refine ratios_weaken (p := p) (x := x) (hh ?_ ?_) (by norm_num) (by norm_num)
    · rw [opp_z_wait MP, peer (I := encoded p) (encoded_mp p) _ ⟨relayer G u, P4.RobustD1Relay.Proof.roles_ne MP u⟩,
        hkernel, one_mul]
      exact hb.2.2
    · rw [opp_z_wait MP, noise (I := encoded p) (encoded_mp p), hkernel, one_mul]
      exact (by norm_num : (1/2 : ℝ) ≤ 2/3).trans hb.1

theorem relay_force {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k u : ℕ} (hk : 6 ≤ k)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true))
    (hr : Ratios (I := encoded p) x (relayer G u) (level k u) (1/12500) (1/40))
    (v : ℝ) (hv : ValueBand (I := encoded p) x (relayer G u) (level k (u+1)) v) :
    (1 - 35*(4/25 : ℝ)^4 / 3 ≤ v → 21/25 ≤ relayProb x k u) ∧
    (v ≤ 2/3 + 35*(4/25 : ℝ)^4 / 3 → relayProb x k u ≤ 4/25) := by
  have hg := relay_gaps (p := p) (x := x) hk halt v hv
  let I := encoded p
  let i := relayer G u
  let h := level k u
  let a := u%2
  have ha : a ≤ 1 := by dsimp [a]; omega
  have hh := (post_dist (I := encoded p) (x := x) (i := i) (encoded_valid p) h).1 2
  have quot : (1 + (1/12500 : ℝ) + 1/40)/(128*(51/1000-1/12500)) ≤ 4/25 := by norm_num
  constructor
  · intro hv'
    have hm : (51/1000 : ℝ) ≤ (9/28)*(v-5/6) := by norm_num at hv' ⊢; linarith
    have hgap := (sub_le_sub_right (mul_le_mul_of_nonneg_left hm hh) _).trans hg.1
    have hp := force (I := encoded p) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 he hx h ha hr
      (by norm_num) (by norm_num) (by norm_num) hgap
    have hp' := hp.trans quot
    rw [other_prob i h ha] at hp'
    change 21/25 ≤ (x i).prob h (G.decodeAct i a)
    linarith only [hp']
  · intro hv'
    have hm : (51/1000 : ℝ) ≤ (9/28)*(5/6-v) := by norm_num at hv' ⊢; linarith
    have hgap := (sub_le_sub_right (mul_le_mul_of_nonneg_left hm hh) _).trans hg.2
    have ha' : 1-a ≤ 1 := by omega
    have haa : 1-(1-a) = a := by omega
    have hgap' : I.posterior x i h 2 * (51/1000 : ℝ) - I.posterior x i h 0 ≤
        I.Qstar x i h (G.decodeAct i (1-a)) - I.Qstar x i h (G.decodeAct i (1-(1-a))) := by
      rw [haa]
      exact hgap
    have hp := force (I := encoded p) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 he hx h ha' hr
      (by norm_num) (by norm_num) (by norm_num) hgap'
    rw [haa] at hp
    exact hp.trans quot

private theorem relay_chain_base {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k S : ℕ} (hk : 6 ≤ k) {b : Bool}
    (halt : ¬ (1 ≤ S ∧ kill p (decodedWord (k-6)) (S-1) = true))
    (stable : ∀ d ≥ S, kill p (decodedWord (k-6)) d = true ∧
      dead p (decodedWord (k-6) ++ [false]) d = b)
    (hr : Ratios (I := encoded p) x (relayer G S) (level k S) (1/12500) (1/40)) :
    if b then 21/25 ≤ relayProb x k S else relayProb x k S ≤ 4/25 := by
  have hv := terminal_band (p := p) (x := x) (k := k) (S := S) (b := b) hk stable (relayer G S)
  have hf := relay_force (p := p) (x := x) he hx hk halt hr _ hv
  cases b
  · exact hf.2 (by norm_num [terminalValue])
  · exact hf.1 (by norm_num [terminalValue])

private theorem relay_chain_step {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k u : ℕ} (hk : 6 ≤ k) {b : Bool}
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true))
    (next : ¬ (1 ≤ u+1 ∧ kill p (decodedWord (k-6)) (u+1-1) = true))
    (hr : Ratios (I := encoded p) x (relayer G u) (level k u) (1/12500) (1/40))
    (ih : if b then 21/25 ≤ relayProb x k (u+1) else relayProb x k (u+1) ≤ 4/25) :
    if b then 21/25 ≤ relayProb x k u else relayProb x k u ≤ 4/25 := by
  have roles : waiter G (u+1) = relayer G u := by
    apply Fin.ext
    rw [P4.RobustD1Relay.Proof.waiter_val MP, P4.RobustD1Relay.Proof.relayer_val MP]
    omega
  have hv : ValueBand (I := encoded p) x (relayer G u) (level k (u+1))
      (amplified (relayProb x k (u+1))) := by
    rw [← roles]
    exact (reader_band_gap (p := p) (x := x) hk next).1
  have hf := relay_force (p := p) (x := x) he hx hk halt hr _ hv
  have hp0 : 0 ≤ relayProb x k (u+1) :=
    prob_nonneg (x := x) (relayer G (u+1)) (level k (u+1))
      (G.decodeAct (relayer G (u+1)) ((u+1)%2))
  have hp1 : relayProb x k (u+1) ≤ 1 :=
    prob_le_one (x := x) (relayer G (u+1)) (level k (u+1))
      (G.decodeAct (relayer G (u+1)) ((u+1)%2))
  cases b
  · exact hf.2 (amplified_low hp0 ih)
  · exact hf.1 (amplified_high ih hp1)

theorem relay_chain {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k S : ℕ} (hk : 6 ≤ k) {b : Bool}
    (hmin : ∀ d < S, kill p (decodedWord (k-6)) d = false)
    (stable : ∀ d ≥ S, kill p (decodedWord (k-6)) d = true ∧
      dead p (decodedWord (k-6) ++ [false]) d = b)
    (entry : ∀ i, Ratios (I := encoded p) x i (entrance k) (1/12500) (1/40)) :
    ∀ u ≤ S, if b then 21/25 ≤ relayProb x k u else relayProb x k u ≤ 4/25 := by
  have halt (u : ℕ) (hu : u ≤ S) : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true) := by
    rintro ⟨hpos, hn⟩
    rw [hmin (u-1) (by omega)] at hn
    contradiction
  have hRatios (u : ℕ) (hu : u ≤ S) :
      ∀ i, Ratios (I := encoded p) x i (level k u) (1/12500) (1/40) := by
    induction u with
    | zero => simpa only [level_zero] using entry
    | succ u ih =>
      exact relay_ratios_step (p := p) (x := x) he hx hk (halt u (by omega)) (ih (by omega))
  intro u hu
  refine Nat.decreasingInduction (motive := fun u _ =>
    if b then 21/25 ≤ relayProb x k u else relayProb x k u ≤ 4/25) ?_ ?_ hu
  · intro j hj ih
    have hj' : j ≤ S := Nat.le_of_succ_le hj
    exact relay_chain_step he hx hk (halt j hj') (halt (j+1) hj) (hRatios j hj' _) ih
  · exact relay_chain_base he hx hk (halt S le_rfl) stable (hRatios S le_rfl _)

end Proof

namespace Proof

open P4.RobustD1Relay.Proof.Relay (oppAll)
open P4.RobustD1Relay.Proof (Ratios post_dist peer noise winningOpp reward_eq gap)
open P4.RobustD1Relay.Proof.Enc (jc jm coinC leafC eighthC eval_coin eval_leaf eighth_val
  opp_row opp_col)
open P4.MainHardness.Proof (decodedWord dead)

variable {p : ℕ → ℕ} {x : Profile G}

theorem spine_row_kernel {h : G.History} {k : ℕ}
    (hs : state h = (0,k,0,0) ∨ state h = (1,k,0,0)) :
    (encoded p).kernel x 0 2 h (oppAll G 0 0) = 7/8 := by
  have ht : relayTree p (↑(0 : G.Player)) (h.map codeJoint) = coinC eighthC (leafC 0) (leafC 1) := by
    rcases hs with hs | hs
    all_goals change scan (h.map codeJoint) = _ at hs; simp [relayTree, hs]
  rw [kernel_tree, ht, eval_coin (fun _ => 0), eighth_val,
    eval_leaf (fun _ => 0) x _ (by decide) (by decide), eval_leaf (fun _ => 0) x _ (by decide) (by decide)]
  norm_num

theorem spine_col_kernel {h : G.History} {f k : ℕ} (hf : f = 0 ∨ f = 1)
    (hs : state h = (f,k,0,0)) :
    (encoded p).kernel x 1 2 h (oppAll G 1 f) = 1 := by
  have ht : relayTree p (↑(1 : G.Player)) (h.map codeJoint) = leafC f := by
    change scan (h.map codeJoint) = _ at hs
    rcases hf with rfl | rfl <;> simp [relayTree, hs]
  have hle : f ≤ 1 := by omega
  rw [kernel_tree, ht, eval_leaf (fun _ => 0) x _ hle hle]
  simp

theorem spine_force {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {i : G.Player} (h : G.History) {a : ℕ} (ha : a ≤ 1)
    (hgood : ∀ d : G.OppAction i, state (h ++ [G.join i (G.decodeAct i a) d]) = (3,0,0,0))
    (hk : (7/8 : ℝ) ≤ (encoded p).kernel x i 2 h (oppAll G i (winningOpp i a)))
    {r n : ℝ} (hrat : Ratios (I := encoded p) x i h r n)
    (hr : 0 ≤ r) (hn : 0 ≤ n) (hr' : r ≤ 1/6) (hn' : n ≤ 1/6) :
    (x i).prob h (G.decodeAct i (1-a)) ≤ 1/16 := by
  have hg := gap (I := encoded p) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 h ha (fun d =>
    (exit_value (p := p) (x := x) _ (hgood d) i).1)
  rw [reward_eq (I := encoded p) (encoded_mp p) h ha] at hg
  have hp := (post_dist (I := encoded p) (x := x) (i := i) (encoded_valid p) h).1 2
  have hgap := (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (show (3/8 : ℝ) ≤ (encoded p).kernel x i 2 h (oppAll G i (winningOpp i a)) - 1/2 by linarith)
    hp) _).trans hg
  have hd : 0 < (3/8 : ℝ) - r := by linarith
  have h := force (I := encoded p) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 he hx h ha hrat hr hn
    (by linarith : r < 3/8) hgap
  apply h.trans
  rw [div_le_iff₀ (by positivity : 0 < 128*((3/8 : ℝ)-r))]
  linarith

theorem A_force {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    (k : ℕ) {r n : ℝ} (h : Ratios (I := encoded p) x 1 (spineA k) r n)
    (hr : 0 ≤ r) (hn : 0 ≤ n) (hr' : r ≤ 1/6) (hn' : n ≤ 1/6) :
    (x (1 : G.Player)).prob (spineA k) 0 ≤ 1/16 := by
  apply spine_force he hx (spineA k) (a := 1) (by decide) _ _ h hr hn hr' hn'
  · intro d
    rcases opp_split MP (by decide : 0 ≤ 1) d with rfl | rfl
    · rw [move_join, ite_eq_right (by decide : (1 : G.Player) ≠ 0), state_snoc, state_A,
        code_jm (by decide) (by decide)]
      rfl
    · rw [move_join, ite_eq_right (by decide : (1 : G.Player) ≠ 0), state_snoc, state_A,
        code_jm (by decide) (by decide)]
      rfl
  · change (7/8 : ℝ) ≤ (encoded p).kernel x 1 2 (spineA k) (oppAll G 1 0)
    rw [spine_col_kernel (Or.inl rfl) (state_A k)]
    norm_num

theorem B_force {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    (k : ℕ) {r n : ℝ} (h : Ratios (I := encoded p) x 0 (spineB k) r n)
    (hr : 0 ≤ r) (hn : 0 ≤ n) (hr' : r ≤ 1/6) (hn' : n ≤ 1/6) :
    (x (0 : G.Player)).prob (spineB k) 1 ≤ 1/16 := by
  apply spine_force he hx (spineB k) (a := 0) (by decide) _ _ h hr hn hr' hn'
  · intro d
    rcases opp_split MP (by decide : 0 ≤ 1) d with rfl | rfl
    · rw [move_join, ite_eq_left rfl, state_snoc, state_B, code_jm (by decide) (by decide)]
      rfl
    · rw [move_join, ite_eq_left rfl, state_snoc, state_B, code_jm (by decide) (by decide)]
      rfl
  · exact (spine_row_kernel (Or.inr (state_B k))).ge

theorem spine_update_row (h : G.History) (a c : ℕ) {r n s t : ℝ}
    (hrat : Ratios (I := encoded p) x 0 h r n) (hr : 0 ≤ r) (hn : 0 ≤ n)
    (hpeer : (x (1 : G.Player)).prob h (G.decodeAct 1 c) ≤
      s * (encoded p).kernel x 0 2 h (oppAll G 0 c))
    (hnoise : (1/2 : ℝ) ≤ t * (encoded p).kernel x 0 2 h (oppAll G 0 c)) :
    Ratios (I := encoded p) x 0 (h ++ [jm G a c]) (r*s) (n*t) := by
  apply update_ratios 0 h (jm G a c) hrat hr hn
  · rw [opp_row (p := fun _ => 0), peer (I := encoded p) (encoded_mp p) 0 ⟨1, fun e => by have h : (1 : ℕ) = 0 := congrArg Fin.val e; omega⟩]
    exact hpeer
  · rw [opp_row (p := fun _ => 0), noise (I := encoded p) (encoded_mp p)]
    exact hnoise

theorem spine_update_col (h : G.History) (a c : ℕ) {r n s t : ℝ}
    (hrat : Ratios (I := encoded p) x 1 h r n) (hr : 0 ≤ r) (hn : 0 ≤ n)
    (hpeer : (x (0 : G.Player)).prob h (G.decodeAct 0 a) ≤
      s * (encoded p).kernel x 1 2 h (oppAll G 1 a))
    (hnoise : (1/2 : ℝ) ≤ t * (encoded p).kernel x 1 2 h (oppAll G 1 a)) :
    Ratios (I := encoded p) x 1 (h ++ [jm G a c]) (r*s) (n*t) := by
  apply update_ratios 1 h (jm G a c) hrat hr hn
  · rw [opp_col (p := fun _ => 0), peer (I := encoded p) (encoded_mp p) 1 ⟨0, fun e => by have h : (0 : ℕ) = 1 := congrArg Fin.val e; omega⟩]
    exact hpeer
  · rw [opp_col (p := fun _ => 0), noise (I := encoded p) (encoded_mp p)]
    exact hnoise

theorem root_ratios (i : G.Player) : Ratios (I := encoded p) x i [] (1/6) (1/6) := by
  have hpost (t : ℕ) : (encoded p).posterior x i [] t = ((encoded p).w i t : ℝ) := by
    unfold Instance.posterior Instance.Z Instance.lik
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [((encoded_valid p).w_sum i).tsum_eq, div_one]
  obtain ⟨hw0, hw1, hw2, _⟩ := encoded_weights p
  unfold Ratios
  rw [hpost, hpost, hpost, hw0, hw1, hw2]
  norm_num

theorem spine_ratios {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε) (k : ℕ) :
    let r : ℝ := (1/6)*(1/4)^k
    let n : ℝ := (1/6)*(1/2)^k
    Ratios (I := encoded p) x 0 (spineA k) r n ∧ Ratios (I := encoded p) x 1 (spineA k) r n := by
  induction k with
  | zero =>
    simpa only [pow_zero, mul_one] using ⟨root_ratios (p := p) (x := x) 0, root_ratios (p := p) (x := x) 1⟩
  | succ k ih =>
    let r : ℝ := (1/6)*(1/4)^k
    let n : ℝ := (1/6)*(1/2)^k
    change Ratios (I := encoded p) x 0 (spineA k) r n ∧ Ratios (I := encoded p) x 1 (spineA k) r n at ih
    obtain ⟨h0,h1⟩ := ih
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hn : 0 ≤ n := by dsimp [n]; positivity
    have hr' : r ≤ 1/6 := by dsimp [r]; nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) ≤ 1) (n := k)]
    have hn' : n ≤ 1/6 := by dsimp [n]; nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1) (n := k)]
    have fa := A_force he hx k h1 hr hn hr' hn'
    have b0 := spine_update_row (spineA k) 0 0 (s := 1/8) (t := 4/7) h0 hr hn
      (by rw [spine_row_kernel (Or.inl (state_A k))]; exact fa.trans (by norm_num))
      (by rw [spine_row_kernel (Or.inl (state_A k))]; norm_num)
    have b1 := spine_update_col (spineA k) 0 0 (s := 1) (t := 1/2) h1 hr hn
      (by rw [spine_col_kernel (Or.inl rfl) (state_A k), mul_one]; exact prob_le_one (x := x) _ _ _)
      (by rw [spine_col_kernel (Or.inl rfl) (state_A k)]; norm_num)
    change Ratios (I := encoded p) x 0 (spineB k) _ _ at b0
    change Ratios (I := encoded p) x 1 (spineB k) _ _ at b1
    have fb := B_force he hx k b0 (by positivity) (by positivity)
      (by linarith) (by linarith)
    have a0 := spine_update_row (spineB k) 1 0 (s := 8/7) (t := 4/7) b0
      (by positivity) (by positivity)
      (by rw [spine_row_kernel (Or.inr (state_B k)), show (8/7 : ℝ)*(7/8)=1 by norm_num]; exact prob_le_one (x := x) _ _ _)
      (by rw [spine_row_kernel (Or.inr (state_B k))]; norm_num)
    have a1 := spine_update_col (spineB k) 1 0 (s := 1/16) (t := 1/2) b1
      (by positivity) (by positivity)
      (by rw [spine_col_kernel (Or.inr rfl) (state_B k), mul_one]; exact fb)
      (by rw [spine_col_kernel (Or.inr rfl) (state_B k)]; norm_num)
    dsimp only
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, spineA_succ]
    change Ratios (I := encoded p) x 0 _ (r*(1/4)) (n*(1/2)) ∧
      Ratios (I := encoded p) x 1 _ (r*(1/4)) (n*(1/2))
    exact ⟨ratios_weaken a0 (by linarith) (by linarith), ratios_weaken a1 (by linarith) (by linarith)⟩

theorem entrance_ratios {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k : ℕ} (hk : 6 ≤ k) :
    ∀ i, Ratios (I := encoded p) x i (entrance k) (1/12500) (1/40) := by
  let r : ℝ := (1/6)*(1/4)^k
  let n : ℝ := (1/6)*(1/2)^k
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hr' : r ≤ (1/6)*(1/4)^6 := by
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (a := (1/4 : ℝ)) (by norm_num) (by norm_num) hk) (by norm_num)
  have hn' : n ≤ (1/6)*(1/2)^6 := by
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (a := (1/2 : ℝ)) (by norm_num) (by norm_num) hk) (by norm_num)
  obtain ⟨h0,h1⟩ := spine_ratios he hx k
  change Ratios (I := encoded p) x 0 (spineA k) r n at h0
  change Ratios (I := encoded p) x 1 (spineA k) r n at h1
  have fa := A_force he hx k h1 hr hn (by linarith) (by linarith)
  have b0 := spine_update_row (spineA k) 0 0 (s := 1/8) (t := 4/7) h0 hr hn
    (by rw [spine_row_kernel (Or.inl (state_A k))]; exact fa.trans (by norm_num))
    (by rw [spine_row_kernel (Or.inl (state_A k))]; norm_num)
  have b1 := spine_update_col (spineA k) 0 0 (s := 1) (t := 1/2) h1 hr hn
    (by rw [spine_col_kernel (Or.inl rfl) (state_A k), mul_one]; exact prob_le_one (x := x) _ _ _)
    (by rw [spine_col_kernel (Or.inl rfl) (state_A k)]; norm_num)
  change Ratios (I := encoded p) x 0 (spineB k) _ _ at b0
  change Ratios (I := encoded p) x 1 (spineB k) _ _ at b1
  have r0 : (encoded p).kernel x 0 2 (spineB k) (oppAll G 0 1) = 1/8 := by
    have hc := kernel_complement p x 0 (spineB k) (c := 0) (by decide : 0 ≤ 1)
    rw [spine_row_kernel (Or.inr (state_B k))] at hc
    exact hc.trans (by norm_num)
  have e0 := spine_update_row (spineB k) 1 1 (s := 8) (t := 4) b0 (by positivity) (by positivity)
    (by rw [r0, show (8 : ℝ)*(1/8)=1 by norm_num]; exact prob_le_one (x := x) _ _ _)
    (by rw [r0]; norm_num)
  have e1 := spine_update_col (spineB k) 1 1 (s := 1) (t := 1/2) b1 (by positivity) (by positivity)
    (by rw [spine_col_kernel (Or.inr rfl) (state_B k), mul_one]; exact prob_le_one (x := x) _ _ _)
    (by rw [spine_col_kernel (Or.inr rfl) (state_B k)]; norm_num)
  intro i
  rcases P4.RobustD1Relay.Proof.Enc.player_cases (p := fun _ => 0) i with rfl | rfl
  · exact ratios_weaken e0 (by linarith) (by linarith)
  · exact ratios_weaken e1 (by linarith) (by linarith)

end Proof


namespace Proof

open Encodable
open P4.RobustD1Relay.Proof.Relay (relayer)
open P4.RobustD1Relay.Proof.Enc (jc kill spineCodes primSpineCodes)
open P4.MainHardness.Proof (bit dead dead_mono decodedWord decodedWord_encode event event_spec
  extendible extendible_child extendible_mem root_extendible roundBit roundBit_spec
  primDecodedWord primRoundBit primBit)

theorem force_entrance {p : ℕ → ℕ} {x : Profile G} {ε : ℚ}
    (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    (closed : ∀ s t : List Bool, s <+: t → t ∈ P4.MainHardness.Proof.tree p →
      s ∈ P4.MainHardness.Proof.tree p)
    {σ : List Bool} {b : Bool} (live : extendible p (σ ++ [b]))
    {m : ℕ} (hm : dead p (σ ++ [!b]) m = true) :
    if b then 21/25 ≤ (x 0).prob (entrance (encode σ+6)) 0
    else (x 0).prob (entrance (encode σ+6)) 0 ≤ 4/25 := by
  let k := encode σ+6
  have hw : decodedWord (k-6) = σ := by simp [k, decodedWord_encode]
  have hk : 6 ≤ k := by dsimp [k]; omega
  have existsKill : ∃ d, kill p σ d = true := ⟨m, by cases b <;> simp_all [kill]⟩
  classical
  let S := Nat.find existsKill
  have hS : kill p σ S = true := Nat.find_spec existsKill
  have hmin (d : ℕ) (hd : d < S) : kill p σ d = false :=
    Bool.eq_false_iff.mpr (Nat.find_min existsKill hd)
  have hl (d : ℕ) : dead p (σ ++ [b]) d = false := Bool.eq_false_iff.mpr (live d)
  have hd : dead p (σ ++ [!b]) S = true := by
    have H := hl S
    cases b <;> simp_all [kill]
  have stable (d : ℕ) (hs : S ≤ d) :
      kill p σ d = true ∧ dead p (σ ++ [false]) d = b := by
    have hh := dead_mono closed hs hd
    have H := hl d
    cases b <;> simp_all [kill]
  have H := relay_chain (p := p) (x := x) (k := k) (S := S) (b := b) he hx hk (by simpa only [hw] using hmin)
    (by simpa only [hw] using stable) (entrance_ratios he hx hk) 0 (Nat.zero_le _)
  rw [show relayProb x k 0 = (x 0).prob (entrance k) 0 by rw [relayProb, level_zero]; rfl] at H
  exact H

def entranceCode (k : ℕ) : ℕ := encode (spineCodes k ++ [jc 0 0, jc 1 1])

theorem codeHist_entrance (k : ℕ) : codeHist (entrance k) = entranceCode k := by
  simp only [codeHist, entranceCode, entrance, spineB, List.map_append, List.map_singleton,
    code_jm (by decide : 0 ≤ 1) (by decide : 0 ≤ 1), code_jm (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)]
  rw [List.append_assoc]
  change encode ((P4.RobustD1Relay.Proof.Enc.spineA (fun _ => 0) k).map codeJoint ++ _) = _
  rw [P4.RobustD1Relay.Proof.Enc.spineCodes_eq]
  rfl

def sampleIndex (s : List Bool) : ℕ :=
  Nat.pair 0 (Nat.pair (entranceCode (encode s + 6)) (Nat.pair 0 3))

theorem sampleIndex_query (s : List Bool) :
    sampleIndex s = queryCode (G := G) (0 : G.Player) (entrance (encode s + 6))
      (0 : G.Act 0) 3 := by
  simp [sampleIndex, queryCode, codeHist_entrance]

def nextBit (r : ℕ → ℕ) (s : List Bool) : Bool := roundBit (r (sampleIndex s))

theorem nextBit_forced {r : ℕ → ℕ} {x : Profile G}
    (hr : NamesProfile G r x) {s : List Bool} {b : Bool}
    (h : if b then 21/25 ≤ (x 0).prob (entrance (encode s+6)) 0
        else (x 0).prob (entrance (encode s+6)) 0 ≤ 4/25) :
    nextBit r s = b := by
  have herr := hr (0 : G.Player) (entrance (encode s+6)) (0 : G.Act 0) 3
  rw [← sampleIndex_query s] at herr
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  have hspec := roundBit_spec (r (sampleIndex s))
  cases b
  · apply Bool.eq_false_iff.mpr
    intro ht
    have hh : (1 / 2 : ℝ) ≤ ((ratOfNat (r (sampleIndex s)) : ℚ) : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hspec.mp ht)
    norm_num at hu h
    linarith
  · apply hspec.mpr
    apply (Rat.cast_le (K := ℝ)).mp
    norm_num at hl h ⊢
    linarith

def stem (r : ℕ → ℕ) : ℕ → List Bool :=
  Nat.rec [] (fun _ s => s ++ [nextBit r s])

def pathBits (r : ℕ → ℕ) (n : ℕ) : Bool := nextBit r (stem r n)

theorem stem_eq (r : ℕ → ℕ) (n : ℕ) :
    stem r n = List.ofFn (fun i : Fin n => pathBits r i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change stem r n ++ [pathBits r n] = _
    rw [List.ofFn_succ']
    change stem r n ++ [pathBits r n] = (List.ofFn (fun i : Fin n => pathBits r i)).concat
      (pathBits r n)
    rw [← ih, List.concat_eq_append]

theorem path_sol {p r : ℕ → ℕ} {ε : ℚ} (he : ε ≤ eTol)
    (hdom : P4.MainHardness.Proof.tree p ∈ WKLmv.dom) {x : Profile G}
    (hx : x ∈ (encoded p).Sol ε) (hr : NamesProfile G r x) :
    (fun n => bit (pathBits r n)) ∈ WKL.sol p := by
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
      have hh : dead p (s ++ [!(!b)]) m = true := by simpa using hm
      have hb := nextBit_forced hr (force_entrance he hx hdom.1 other hh)
      change b = !b at hb
      cases hb' : b <;> simp [hb'] at hb
  refine ⟨P4.MainHardness.Proof.tree p, pathBits r, rfl, hdom, fun _ => rfl, fun n => ?_⟩
  rw [← stem_eq]
  exact extendible_mem (extend n)

theorem primSampleIndex : Primrec sampleIndex := by
  have he : Primrec entranceCode :=
    Primrec.encode.comp (Primrec.list_append.comp primSpineCodes (Primrec.const [jc 0 0, jc 1 1]))
  exact Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp
    (he.comp (Primrec.nat_add.comp Primrec.encode (Primrec.const 6))) (Primrec.const (Nat.pair 0 3)))

def decoder (g : ℕ → ℕ) (n : ℕ) : ℕ := bit (pathBits (P4.MainHardness.Proof.oddPart g) n)

open P4.OracleCodes.Proof (eval_comp eval_pair eval_zero eval_left eval_right
  eval_oracle eval_prec_zero eval_prec_succ)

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
      read.eval g (encode s) =
        Part.some (P4.MainHardness.Proof.oddPart g (sampleIndex s)) := by
    rw [eval_comp, hindex, Part.bind_some, eval_oracle]
    simp [index, P4.MainHardness.Proof.oddPart, decodedWord_encode]
  have hp (k : ℕ) :
      prefixCode.eval g (Nat.pair 0 k) =
        Part.some (encode (stem (P4.MainHardness.Proof.oddPart g) k)) := by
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

theorem core_reduction : ∃ H K : OCode, ∀ ε : ℚ, 0 ≤ ε → ε ≤ eTol →
    ReducesVia H K WKL (SolProblem D0seven ε) := by
  obtain ⟨H, hH⟩ := realizes_encoder
  obtain ⟨K, hK⟩ := realizes_decoder
  refine ⟨H, K, fun ε hε he p hp => ?_⟩
  obtain ⟨T, hT, hd⟩ := hp
  change T = P4.MainHardness.Proof.tree p at hT
  subst T
  have hsub : D0seven ⊆ MAIN := fun _ h => Dδ_subset_MAIN 0 _ h.1
  refine ⟨encoder p, hH p, encoder_dom p,
    P4.Existence.Proof.named_total _ hsub ε hε _ (encoder_dom p), ?_⟩
  intro r hr
  change ∃ x ∈ (decodeInstance (encoder p)).Sol ε,
    NamesProfile (decodeInstance (encoder p)).G r x at hr
  rw [decode_encoder] at hr
  obtain ⟨x, hx, hr⟩ := hr
  refine ⟨decoder (pairStream p r), hK _, ?_⟩
  have hodd : P4.MainHardness.Proof.oddPart (pairStream p r) = r := by
    funext j
    simp [P4.MainHardness.Proof.oddPart, pairStream, show (2 * j + 1) / 2 = j by omega]
  change (fun n => bit (pathBits (P4.MainHardness.Proof.oddPart (pairStream p r)) n)) ∈ WKL.sol p
  rw [hodd]
  exact path_sol he hd hx hr

end Proof

theorem main_result : D0RelayStatement := Proof.assembly Proof.core_reduction

end P4.RobustD0Relay
