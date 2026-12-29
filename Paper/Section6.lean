import Paper.Section1

/-! # Section 6. One sample: hardness

`t` is a name of an infinite binary tree `T`, and `hard t` is the instance of Table 2. The row player is player `0`,
the column player is player `1`. -/

namespace Paper

open P4 WKLReducesToRobustSelectionOnCausalOneSampleSlice.Aux_target
open P4.RobustD0Relay.Proof (G MP spineA spineB spineA_succ entrance level level_zero level_succ state state_snoc state_append
  state_A state_B state_level scan scanStep terminalCode play relayProb ValueBand constant_band typeBackup q_lower q_upper force
  code_jm)
open P4.RobustD1Relay.Proof.Relay (oppAll relayer waiter zAct)
open P4.RobustD1Relay.Proof (Ratios winningOpp)
open P4.RobustD1Relay.Proof.Enc (jm jc kill leafC coinC fairC eval_leaf eval_coin eval_fair)
open P4.MainHardness.Proof (decodedWord dead extendible)

/-- The instance that the encoder makes from a name `t` of a tree. -/
abbrev hard (t : ℕ → ℕ) : Instance := encoded t

/-- The string to which branch `k` belongs. -/
abbrev stringOf (k : ℕ) : List Bool := decodedWord (k - 6)

/-- A string is dead at depth `d` if no element of the tree extends it by exactly `d` symbols. -/
theorem dead_iff (t : ℕ → ℕ) (σ : List Bool) (d : ℕ) :
    dead t σ d = true ↔ ∀ τ : List Bool, τ.length = d → t (Encodable.encode (σ ++ τ)) ≠ 1 :=
  WKLLeROTotal.Proof.dead_spec t σ d

/-- Level `u` of branch `k` is terminal: `u ≥ 1`, and `σ0` or `σ1` is dead at depth `u - 1`. -/
def Terminal (t : ℕ → ℕ) (k u : ℕ) : Prop :=
  1 ≤ u ∧ (dead t (stringOf k ++ [false]) (u - 1) = true ∨ dead t (stringOf k ++ [true]) (u - 1) = true)

theorem terminal_iff (t : ℕ → ℕ) (k u : ℕ) : Terminal t k u ↔ 1 ≤ u ∧ kill t (decodedWord (k - 6)) (u - 1) = true := by
  simp [Terminal, kill]

/-! ## The histories -/

/-- `α_k` -/
abbrev alpha (k : ℕ) : G.History := spineA k
/-- `β_k` -/
abbrev beta (k : ℕ) : G.History := spineB k
/-- `γ_{k,u}`, that is, level `u` of branch `k` -/
abbrev gamma (k u : ℕ) : G.History := level k u

theorem alpha_zero : alpha 0 = [] := rfl
theorem beta_eq (k : ℕ) : beta k = alpha k ++ [jm G 0 0] := rfl
theorem alpha_succ (k : ℕ) : alpha (k + 1) = beta k ++ [jm G 1 0] := spineA_succ k
theorem gamma_zero (k : ℕ) : gamma k 0 = beta k ++ [jm G 1 1] := level_zero k
theorem gamma_succ (k u : ℕ) : gamma k (u + 1) = gamma k u ++ [zAct G u] := level_succ k u

/-- The history is off the spine: it left `α_k` with something else than `(0,0)`, or `β_k` with something else than `(1,0)` and
`(1,1)`, or `β_k` with `(1,1)` although there is no branch `k`. -/
def OffSpine (h : G.History) : Prop := ∃ (k : ℕ) (z : G.JointAction) (l : G.History),
  (h = alpha k ++ z :: l ∧ z ≠ jm G 0 0) ∨
  (h = beta k ++ z :: l ∧ z ≠ jm G 1 0 ∧ (z = jm G 1 1 → k < 6))

/-- The history has left level `u` of branch `k`; there the relayer played `a` and the waiter played `c`. -/
def Left (t : ℕ → ℕ) (k u a c : ℕ) (h : G.History) : Prop :=
  a ≤ 1 ∧ c ≤ 1 ∧ (a ≠ u % 2 ∨ c ≠ 0) ∧ ∃ l, h = play (hard t) (relayer G u) (gamma k u) a c ++ l

theorem codeJoint_inj {z w : G.JointAction} (h : codeJoint z = codeJoint w) : z = w := by
  rw [← G.decodeJoint_codeJoint z, h, G.decodeJoint_codeJoint]

theorem state_off {h : G.History} (H : OffSpine h) : state h = (3, 0, 0, 0) := by
  obtain ⟨k, z, l, ⟨rfl, hz⟩ | ⟨rfl, hz, h6⟩⟩ := H
  · rw [show alpha k ++ z :: l = (spineA k ++ [z]) ++ l by simp]
    refine state_append ?_ (fun _ => rfl) l
    have hc : codeJoint z ≠ jc 0 0 := fun e => hz (codeJoint_inj (e.trans (code_jm (by decide) (by decide)).symm))
    rw [state_snoc, state_A]; simp [scanStep, hc]
  · rw [show beta k ++ z :: l = (spineB k ++ [z]) ++ l by simp]
    refine state_append ?_ (fun _ => rfl) l
    have hc : codeJoint z ≠ jc 1 0 := fun e => hz (codeJoint_inj (e.trans (code_jm (by decide) (by decide)).symm))
    have h6' : ¬ (codeJoint z = jc 1 1 ∧ 6 ≤ k) := fun ⟨e, hk⟩ =>
      absurd (h6 (codeJoint_inj (e.trans (code_jm (by decide) (by decide)).symm))) (by omega)
    rw [state_snoc, state_B]; simp only [scanStep]; simp [hc, h6']

theorem state_left {t : ℕ → ℕ} {k u a c : ℕ} (hk : 6 ≤ k) {h : G.History} (H : Left t k u a c h) :
    ∃ z, state h = (4, k, u, z) ∧ (z = (if u % 2 = 0 then jc 0 1 else jc 1 1) ↔ a = u % 2 ∧ c = 1) := by
  obtain ⟨ha, hc, hne, l, rfl⟩ := H
  obtain ⟨z, hz, he⟩ := relayer_child_exit t hk hne ha hc
  exact ⟨z, state_append hz (fun _ => rfl) l, he⟩

/-! ## Table 2, row by row -/

/-- The probability with which the program of player `i` predicts the action `c` at the history `h`. -/
noncomputable abbrev predicts (t : ℕ → ℕ) (x : Profile G) (i : G.Player) (h : G.History) (c : ℕ) : ℝ :=
  (hard t).kernel x i 2 h (oppAll G i c)

/-- **Table 2**, at `α_k`. -/
theorem table_2_alpha (t : ℕ → ℕ) (x : Profile G) (k : ℕ) :
    predicts t x 0 (alpha k) 0 = 7 / 8 ∧ predicts t x 1 (alpha k) 0 = 1 :=
  ⟨spine_row_kernel (Or.inl (state_A k)), spine_col_kernel (Or.inl rfl) (state_A k)⟩

/-- **Table 2**, at `β_k`. -/
theorem table_2_beta (t : ℕ → ℕ) (x : Profile G) (k : ℕ) :
    predicts t x 0 (beta k) 0 = 7 / 8 ∧ predicts t x 1 (beta k) 1 = 1 :=
  ⟨spine_row_kernel (Or.inr (state_B k)), spine_col_kernel (Or.inr rfl) (state_B k)⟩

/-- **Table 2**, off the spine. -/
theorem table_2_off_spine (t : ℕ → ℕ) (x : Profile G) (i : G.Player) (h : G.History) (H : OffSpine h) :
    predicts t x i h 0 = 1 := by
  have hs : scan (h.map codeJoint) = _ := state_off H
  rw [predicts, kernel_tree, show relayTree t i (h.map codeJoint) = leafC 0 by simp [relayTree, hs],
    eval_leaf (fun _ => 0) x i (by decide) (by decide)]
  rfl

/-- **Table 2**, at a terminal level or after having left it. If `σ0` is dead at depth `u - 1`, both programs predict `0` surely,
otherwise with probability `2/3`. -/
theorem table_2_terminal (t : ℕ → ℕ) (x : Profile G) (i : G.Player) (k u : ℕ) (hk : 6 ≤ k) (ht : Terminal t k u)
    (h : G.History) (H : h = gamma k u ∨ ∃ a c, Left t k u a c h) :
    predicts t x i h 0 = if dead t (stringOf k ++ [false]) (u - 1) = true then 1 else 2 / 3 := by
  obtain ⟨hu, hd⟩ := (terminal_iff t k u).mp ht
  have hs : ∃ f c, (f = 2 ∨ f = 4) ∧ scan (h.map codeJoint) = (f, k, u, c) := by
    obtain rfl | ⟨a, c, H⟩ := H
    · exact ⟨2, 0, Or.inl rfl, state_level hk u⟩
    · obtain ⟨z, hz, -⟩ := state_left hk H
      exact ⟨4, z, Or.inr rfl, hz⟩
  obtain ⟨f, c, hf, hs⟩ := hs
  have e : relayTree t i (h.map codeJoint) = terminalCode (dead t (decodedWord (k - 6) ++ [false]) (u - 1)) := by
    rcases hf with rfl | rfl <;> simp [relayTree, hs, hu, hd]
  rw [predicts, kernel_tree, e]
  cases hb : dead t (decodedWord (k - 6) ++ [false]) (u - 1)
  · rw [show terminalCode false = coinC (Nat.pair 2 2) (leafC 0) (leafC 1) by rfl, eval_coin (fun _ => 0),
      eval_leaf (fun _ => 0) x i (by decide) (by decide), eval_leaf (fun _ => 0) x i (by decide) (by decide)]
    norm_num [clamp01, ratOfNat]
  · rw [show terminalCode true = leafC 0 by rfl, eval_leaf (fun _ => 0) x i (by decide) (by decide)]
    simp

/-- `y_u`: the probability with which the relayer of level `u` plays `u mod 2` at `γ_{k,u}`. -/
noncomputable abbrev y (x : Profile G) (k u : ℕ) : ℝ := relayProb x k u

/-- **Table 2**, at a level that is not terminal. -/
theorem table_2_level (t : ℕ → ℕ) (x : Profile G) (k u : ℕ) (hk : 6 ≤ k) (ht : ¬ Terminal t k u) :
    predicts t x (waiter G u) (gamma k u) (u % 2) = 71 / 100 + 29 / 100 * y x k u ∧
    predicts t x (relayer G u) (gamma k u) 0 = 200 / 307 := by
  rw [terminal_iff] at ht
  exact ⟨by simpa [predicted] using reader_kernel t x (state_level hk u) (Or.inl rfl) List.prefix_rfl ht, relayer_kernel hk ht⟩

/-- **Table 2**, after a level that is not terminal has been left, with the relayer playing `a` and the waiter playing `c`. -/
theorem table_2_left (t : ℕ → ℕ) (x : Profile G) (k u a c : ℕ) (hk : 6 ≤ k) (ht : ¬ Terminal t k u)
    (h : G.History) (H : Left t k u a c h) :
    predicts t x (waiter G u) h (u % 2) = 1 / 2 + 1 / 2 * y x k u ∧
    predicts t x (relayer G u) h 0 = if a = u % 2 ∧ c = 1 then 1 / 2 else 1 := by
  rw [terminal_iff] at ht
  obtain ⟨z, hz, he⟩ := state_left hk H
  have hpre : level k u <+: h := by
    obtain ⟨-, -, -, l, rfl⟩ := H
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  constructor
  · have e := reader_kernel t x hz (Or.inr rfl) hpre ht
    simp only [show (4 : ℕ) ≠ 2 by decide, ite_false, signal] at e
    rw [predicts, e]; ring
  · have hi : (relayer G u : ℕ) ≠ (u + 1) % 2 := by
      rw [P4.RobustD1Relay.Proof.relayer_val MP]; omega
    change scan (h.map codeJoint) = _ at hz
    rw [predicts, kernel_tree, show relayTree t (relayer G u) (h.map codeJoint) =
      if a = u % 2 ∧ c = 1 then fairC else leafC 0 by simp [relayTree, hz, ht, hi, he]]
    split
    · exact eval_fair (p := fun _ => 0) (x := x) _ (by decide)
    · rw [eval_leaf (fun _ => 0) x _ (by decide) (by decide)]; rfl

/-- **Lemma 6.1.** The programs of Table 2 make a one-sample causal standard instance, and one algorithm computes a name of it. -/
theorem lemma_6_1 : ∃ E : OCode, ∀ t : ℕ → ℕ, ∃ p, Realizes E t p ∧ p ∈ names (Causal 1) ∧ decodeInstance p = hard t := by
  obtain ⟨E, H⟩ := realizes_encoder
  exact ⟨E, fun t => ⟨_, H t, names_oneSampleCausal.ge (encoder_dom t), decode_encoder t⟩⟩

/-! ## Two tools -/

/-- **Definition 6.2.** `v` is a program value of player `i` at `h`. -/
def ProgramValue {I : Instance} (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (v : ℝ) : Prop :=
  I.posterior x i h 1 / 2 + I.posterior x i h 2 * v ≤ (I.Vstar x i h).toReal ∧
  (I.Vstar x i h).toReal ≤ I.posterior x i h 0 + I.posterior x i h 1 / 2 + I.posterior x i h 2 * v

theorem programValue_iff {I : Instance} (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (v : ℝ) :
    ProgramValue x i h v ↔ ValueBand x i h v := by
  simp [ProgramValue, ValueBand, RobustD1Relay.Proof.envelope]

variable {I : Instance} {x : Profile I.G} {i : I.G.Player}

/-- **Lemma 6.3(a).** -/
theorem lemma_6_3_a (s : Standard I) (h : I.G.History) (b : ℕ) (hb : b ≤ 1) (v : ℝ) (hv : 1 / 2 ≤ v)
    (H : ∀ g, h <+: g → I.kernel x i 2 g (oppAll I.G i b) = v) : ProgramValue x i h v := by
  have h1 : v ≤ 1 := by
    have d := proposition_2_3_a I x i 2 h
    rw [← H h List.prefix_rfl, ← d.2]
    exact Finset.single_le_sum (fun c _ => d.1 c) (Finset.mem_univ _)
  have hw : winningOpp i (winningOpp i b) = b := by unfold winningOpp; split <;> omega
  rw [programValue_iff]
  exact constant_band s.pennies s.valid s.rest (fun g => h <+: g) (fun g hg z => hg.trans (List.prefix_append _ _))
    (a := winningOpp i b) (by unfold winningOpp; split <;> omega) hv h1 (fun g hg => by rw [hw]; exact H g hg) h List.prefix_rfl

/-- The value of the action `a` against the program, computed with the numbers `f`. -/
noncomputable def against (x : Profile I.G) (i : I.G.Player) (h : I.G.History) (a : I.G.Act i) (f : I.G.OppAction i → ℝ) : ℝ :=
  1 / 2 * ∑ b, I.kernel x i 2 h b * ((I.G.u i (I.G.join i a b) : ℝ) + f b)

/-- **Lemma 6.3(b)**, the lower bound. -/
theorem lemma_6_3_b_lower (s : Standard I) (h : I.G.History) (a : I.G.Act i) (f : I.G.History → ℝ)
    (H : ∀ b, I.posterior x i (h ++ [I.G.join i a b]) 1 / 2 + I.posterior x i (h ++ [I.G.join i a b]) 2 * f (h ++ [I.G.join i a b])
      ≤ (I.Vstar x i (h ++ [I.G.join i a b])).toReal) :
    I.posterior x i h 1 / 2 + I.posterior x i h 2 * against x i h a (fun b => f (h ++ [I.G.join i a b])) ≤ I.Qstar x i h a := by
  have e := q_lower (x := x) (i := i) s.pennies s.valid s.rest f h a (fun b => by simpa [RobustD1Relay.Proof.envelope] using H b)
  have e' : typeBackup x i f h a = against x i h a (fun b => f (h ++ [I.G.join i a b])) := by
    simp only [typeBackup, against, RobustD1Relay.Proof.reward, mul_add, Finset.sum_add_distrib]; ring
  simpa [RobustD1Relay.Proof.envelope, e'] using e

/-- **Lemma 6.3(b)**, the upper bound. -/
theorem lemma_6_3_b_upper (s : Standard I) (h : I.G.History) (a : I.G.Act i) (f : I.G.History → ℝ)
    (H : ∀ b, (I.Vstar x i (h ++ [I.G.join i a b])).toReal ≤ I.posterior x i (h ++ [I.G.join i a b]) 0 +
      I.posterior x i (h ++ [I.G.join i a b]) 1 / 2 + I.posterior x i (h ++ [I.G.join i a b]) 2 * f (h ++ [I.G.join i a b])) :
    I.Qstar x i h a ≤ I.posterior x i h 0 + I.posterior x i h 1 / 2 +
      I.posterior x i h 2 * against x i h a (fun b => f (h ++ [I.G.join i a b])) := by
  have e := q_upper (x := x) (i := i) s.pennies s.valid s.rest f h a (fun b => by simpa [RobustD1Relay.Proof.envelope] using H b)
  have e' : typeBackup x i f h a = against x i h a (fun b => f (h ++ [I.G.join i a b])) := by
    simp only [typeBackup, against, RobustD1Relay.Proof.reward, mul_add, Finset.sum_add_distrib]; ring
  simpa [RobustD1Relay.Proof.envelope, e'] using e

/-- **Lemma 6.3(c).** -/
theorem lemma_6_3_c (s : Standard I) (h : I.G.History) :
    (I.Vstar x i h).toReal ≤ I.posterior x i h 0 + I.posterior x i h 1 / 2 + I.posterior x i h 2 := by
  simpa [RobustD1Relay.Proof.envelope] using RelayChain.Proof.optimal_upper (x := x) (i := i) s.pennies s.valid s.rest h

/-- **Lemma 6.4.** The better action is `a`, the other one is `1 - a`. -/
theorem lemma_6_4 (s : Standard I) (hx : x ∈ I.Sol eps0) (h : I.G.History) {a : ℕ} (ha : a ≤ 1) {r n m : ℝ}
    (h0 : I.posterior x i h 0 ≤ r * I.posterior x i h 2) (h1 : I.posterior x i h 1 ≤ n * I.posterior x i h 2)
    (hr : 0 ≤ r) (hn : 0 ≤ n) (hm : r < m)
    (H : I.posterior x i h 2 * m - I.posterior x i h 0 ≤ I.Qstar x i h (I.G.decodeAct i a) - I.Qstar x i h (I.G.decodeAct i (1 - a))) :
    (x i).prob h (I.G.decodeAct i (1 - a)) ≤ (eps0 : ℝ) * ((1 + r + n) / (m - r)) := by
  have e := force (x := x) (i := i) s.pennies s.valid s.rest (ε := eps0) le_rfl hx h ha ⟨h0, h1⟩ hr hn hm H
  refine e.trans (le_of_eq ?_)
  have : m - r ≠ 0 := (sub_pos.mpr hm).ne'
  simp only [eps0]; push_cast; field_simp

/-! ## The chain

`Ratios x i h r n` says that the ratios of player `i` at `h` for the truth type and the noise type are at most `r` and `n`. -/

variable {t : ℕ → ℕ} {z : Profile G}

/-- **Lemma 6.5**, along the spine. -/
theorem lemma_6_5_spine (hz : z ∈ (hard t).Sol eps0) (k : ℕ) (i : G.Player) :
    Ratios (I := hard t) z i (alpha k) (1 / 6 * (1 / 4) ^ k) (1 / 6 * (1 / 2) ^ k) := by
  have H := spine_ratios (p := t) (ε := eps0) le_rfl hz k
  have hi : i = 0 ∨ i = 1 := by
    have := i.2; have e : G.k = 2 := rfl
    rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hi with rfl | rfl
  · exact H.1
  · exact H.2

/-- **Lemma 6.5**, at the entrance of a branch. -/
theorem lemma_6_5_entrance (hz : z ∈ (hard t).Sol eps0) {k : ℕ} (hk : 6 ≤ k) (i : G.Player) :
    Ratios (I := hard t) z i (gamma k 0) (1 / 12500) (1 / 40) := by
  rw [show gamma k 0 = entrance k from level_zero k]
  exact entrance_ratios (p := t) (ε := eps0) le_rfl hz hk i

/-- The function `A` of the paper. -/
noncomputable def A (y : ℝ) : ℝ := (121 + 79 * y) / 200

/-- The relayer is indifferent at the program value `321/400`, and this is halfway between `A (1/4)` and `A (3/4)`. -/
theorem halfway : (A (1 / 4) + A (3 / 4)) / 2 = 321 / 400 := by norm_num [A]

/-- **Lemma 6.6** (the waiter), the value of the position. -/
theorem lemma_6_6_value (z : Profile G) {k u : ℕ} (hk : 6 ≤ k) (ht : ¬ Terminal t k u) :
    ProgramValue (I := hard t) z (waiter G u) (gamma k u) (A (y z k u)) := by
  rw [terminal_iff] at ht
  have H := (reader_band_gap (p := t) (x := z) hk ht).1
  rw [programValue_iff]
  convert H using 1
  simp only [A, amplified, predicted, signal]; ring

/-- **Lemma 6.6** (the waiter), what the waiter does. -/
theorem lemma_6_6 (hz : z ∈ (hard t).Sol eps0) {k u : ℕ} (hk : 6 ≤ k) (ht : ¬ Terminal t k u)
    (H : Ratios (I := hard t) z (waiter G u) (gamma k u) (1 / 12500) (1 / 40)) :
    (z (waiter G u)).prob (gamma k u) 0 ≤ 1 / 4 :=
  reader_force (p := t) (ε := eps0) le_rfl hz hk (by rwa [terminal_iff] at ht) H

/-- **Lemma 6.7** (the relayer). -/
theorem lemma_6_7 (hz : z ∈ (hard t).Sol eps0) {k u : ℕ} (hk : 6 ≤ k) (ht : ¬ Terminal t k u)
    (H : Ratios (I := hard t) z (relayer G u) (gamma k u) (1 / 12500) (1 / 40)) (v : ℝ)
    (hv : ProgramValue (I := hard t) z (relayer G u) (gamma k (u + 1)) v) :
    (721 / 800 ≤ v → 3 / 4 ≤ y z k u) ∧ (v ≤ 563 / 800 → y z k u ≤ 1 / 4) :=
  relay_force (p := t) (ε := eps0) le_rfl hz hk (by rwa [terminal_iff] at ht) H v ((programValue_iff (I := hard t) _ _ _ _).mp hv)

/-- **Lemma 6.8.** -/
theorem lemma_6_8 (hz : z ∈ (hard t).Sol eps0) {k u : ℕ} (hk : 6 ≤ k) (ht : ¬ Terminal t k u)
    (H : ∀ i, Ratios (I := hard t) z i (gamma k u) (1 / 12500) (1 / 40)) (i : G.Player) :
    Ratios (I := hard t) z i (gamma k (u + 1)) (1 / 12500) (1 / 40) :=
  relay_ratios_step (p := t) (ε := eps0) le_rfl hz hk (by rwa [terminal_iff] at ht) H i

/-- **Proposition 6.9.** `t` names a set that contains all prefixes of its elements. (a) If `σ0` is dead at some depth and `σ1` is
extendible, row plays `0` at the entrance of the branch of `σ` with probability at least `3/4`. (b) If `σ1` is dead at some depth
and `σ0` is extendible, with probability at most `1/4`. -/
theorem proposition_6_9 (hz : z ∈ (hard t).Sol eps0)
    (tree : ∀ σ τ : List Bool, σ <+: τ → t (Encodable.encode τ) = 1 → t (Encodable.encode σ) = 1) (σ : List Bool) (d : ℕ) :
    (dead t (σ ++ [false]) d = true → extendible t (σ ++ [true]) →
      3 / 4 ≤ (z 0).prob (gamma (Encodable.encode σ + 6) 0) 0) ∧
    (dead t (σ ++ [true]) d = true → extendible t (σ ++ [false]) →
      (z 0).prob (gamma (Encodable.encode σ + 6) 0) 0 ≤ 1 / 4) := by
  rw [show gamma (Encodable.encode σ + 6) 0 = entrance (Encodable.encode σ + 6) from level_zero _]
  constructor
  · intro hd he
    simpa using force_entrance (p := t) (x := z) (ε := eps0) le_rfl hz tree (σ := σ) (b := true) he (m := d) (by simpa using hd)
  · intro hd he
    simpa using force_entrance (p := t) (x := z) (ε := eps0) le_rfl hz tree (σ := σ) (b := false) he (m := d) (by simpa using hd)

end Paper
