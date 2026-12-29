import Library.P4.Targets


namespace P4.Value

/-!
# Value — value, deviation gap, pure deviations

Conjunction of three frozen targets of `Library/P4/Targets.lean`, unchanged:
the normalized value is a real in `[0,1]`, the truncations increase to it with tail `≤ δ^N`;
the deviation gap is a real in `[0,1]` and `d ≤ ε` means that no behavioral continuation gains more
than `ε`; at every truncation horizon every behavioral continuation is weakly dominated by a pure
one.
-/

open P4

/-- S.11 ∧ S.12 ∧ U.6, each exactly as frozen in `P4.Targets`. -/
def ValueStatement : Prop :=
  SValueStatement ∧ SGapStatement ∧ UDeterministicDeviationStatement

namespace Proof

open scoped BigOperators

private theorem tree_distribution {G : Game} {i : G.Player} (x : Profile G)
    (tree : DTree G i) : (∀ b, 0 ≤ tree.eval x b) ∧ ∑ b, tree.eval x b = 1 := by
  classical
  induction tree with
  | leaf b =>
    constructor
    · intro a
      simp only [DTree.eval]
      split <;> norm_num
    · simp [DTree.eval]
  | coin q hq lo hi hlo hhi =>
    have hq₀ : 0 ≤ (q : ℝ) := by exact_mod_cast hq.1
    have hq₁ : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
    constructor
    · intro b
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq₁) (hlo.1 b))
        (mul_nonneg hq₀ (hhi.1 b))
    · simp only [DTree.eval, Finset.sum_add_distrib, ← Finset.mul_sum, hlo.2, hhi.2, mul_one]
      exact sub_add_cancel _ _
  | sample j g kids ih =>
    constructor
    · intro b
      exact Finset.sum_nonneg fun a _ => mul_nonneg ((x j).nonneg g a) ((ih a).1 b)
    · simp only [DTree.eval]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (ih _).2, mul_one]
      exact (x j).sum_one g

private def firstAction (G : Game) (i : G.Player) : G.Act i :=
  ⟨0, lt_of_lt_of_le Nat.zero_lt_two (G.two_le_nA i)⟩

private theorem kernel_distribution : SKernelStatement := by
  intro I x i t h
  match t with
  | 0 =>
    constructor
    · intro b
      exact Finset.prod_nonneg fun j _ => (x j.1).nonneg h (b j)
    · change ∑ b : I.G.OppAction i, (∏ j : I.G.Opp i, (x j.1).prob h (b j)) = 1
      rw [← Fintype.prod_sum]
      simp only [Strategy.sum_one, Finset.prod_const_one]
  | 1 =>
    have : Nonempty (I.G.OppAction i) := ⟨fun j => firstAction I.G j.1⟩
    have hc : 0 < (Fintype.card (I.G.OppAction i) : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (I.G.OppAction i))
    constructor
    · intro b
      exact (inv_pos.mpr hc).le
    · change ∑ _ : I.G.OppAction i, (Fintype.card (I.G.OppAction i) : ℝ)⁻¹ = 1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc.ne'
  | n + 2 => exact tree_distribution x (I.tree i n h)

variable {I : Instance} (x : Profile I.G) (i : I.G.Player)

private theorem kernel_le_one (h : I.G.History) (t : ℕ) (b : I.G.OppAction i) :
    I.kernel x i t h b ≤ 1 := by
  obtain ⟨hn, hs⟩ := kernel_distribution I x i t h
  rw [← hs]
  exact Finset.single_le_sum (fun b _ => hn b) (Finset.mem_univ b)

private theorem predictive_bounds (valid : I.Valid) (h : I.G.History) :
    (∀ b, 0 ≤ I.pred x i h b) ∧ ∑ b, I.pred x i h b ≤ 1 := by
  let weight (t : ℕ) := (I.w i t : ℝ) * I.lik x i t h
  have hw (t : ℕ) : 0 ≤ (I.w i t : ℝ) := by exact_mod_cast valid.w_nonneg i t
  have hlik (t : ℕ) : 0 ≤ I.lik x i t h ∧ I.lik x i t h ≤ 1 := by
    have hn (s : Fin h.length) :=
      (kernel_distribution I x i t (h.take s)).1 (I.G.opp i (h.get s))
    exact ⟨Finset.prod_nonneg fun s _ => hn s,
      Finset.prod_le_one₀ (fun s _ => hn s)
        (fun s _ => kernel_le_one x i (h.take s) t _)⟩
  have hn (t : ℕ) : 0 ≤ weight t := mul_nonneg (hw t) (hlik t).1
  have hs : Summable weight := Summable.of_nonneg_of_le hn
    (fun t => mul_le_of_le_one_right (hw t) (hlik t).2) (valid.w_sum i).summable
  have hz : 0 ≤ I.Z x i h := tsum_nonneg hn
  have hp (t : ℕ) : 0 ≤ I.posterior x i h t := div_nonneg (hn t) hz
  have hposterior : HasSum (I.posterior x i h) (I.Z x i h / I.Z x i h) :=
    hs.hasSum.div_const _
  have hterm (b : I.G.OppAction i) (t : ℕ) :
      0 ≤ I.posterior x i h t * I.kernel x i t h b :=
    mul_nonneg (hp t) ((kernel_distribution I x i t h).1 b)
  have hsum (b : I.G.OppAction i) :
      Summable (fun t => I.posterior x i h t * I.kernel x i t h b) :=
    Summable.of_nonneg_of_le (hterm b)
      (fun t => mul_le_of_le_one_right (hp t) (kernel_le_one x i h t b)) hposterior.summable
  refine ⟨fun b => tsum_nonneg (hterm b), ?_⟩
  unfold Instance.pred
  rw [← Summable.tsum_finsetSum (fun b _ => hsum b)]
  simp only [← Finset.mul_sum, (kernel_distribution I x i _ h).2, mul_one]
  rw [hposterior.tsum_eq]
  exact div_le_one_of_le₀ le_rfl hz

private theorem discount_nonneg : 0 ≤ (I.G.δ : ℝ) := by
  exact_mod_cast I.G.δ_nonneg

private theorem discount_le_one : (I.G.δ : ℝ) ≤ 1 := by
  exact_mod_cast I.G.δ_lt_one.le

private noncomputable def actionValue (h : I.G.History) (F : I.G.History → ℝ)
    (a : I.G.Act i) : ℝ :=
  ∑ b, I.pred x i h b *
    ((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ) +
      (I.G.δ : ℝ) * F (h ++ [I.G.join i a b]))

private noncomputable def average (ρ : Strategy I.G i) (h : I.G.History)
    (F : I.G.Act i → ℝ) : ℝ :=
  ∑ a, ρ.prob h a * F a

private theorem average_mono (ρ : Strategy I.G i) (h : I.G.History)
    {F H : I.G.Act i → ℝ} (hle : ∀ a, F a ≤ H a) :
    average i ρ h F ≤ average i ρ h H :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (ρ.nonneg h a)

private theorem average_const (ρ : Strategy I.G i) (h : I.G.History) (c : ℝ) :
    average i ρ h (fun _ => c) = c := by
  simp only [average, ← Finset.sum_mul, ρ.sum_one, one_mul]

private theorem average_sub (ρ : Strategy I.G i) (h : I.G.History)
    (F H : I.G.Act i → ℝ) :
    average i ρ h F - average i ρ h H = average i ρ h (fun a => F a - H a) := by
  simp only [average, mul_sub, Finset.sum_sub_distrib]

private theorem actionValue_mono (valid : I.Valid) (h : I.G.History)
    {F H : I.G.History → ℝ} (hle : ∀ g, F g ≤ H g) (a : I.G.Act i) :
    actionValue x i h F a ≤ actionValue x i h H a :=
  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle _) discount_nonneg))
    ((predictive_bounds x i valid h).1 b)

private theorem predictive_expectation_le (valid : I.Valid) (h : I.G.History)
    (F : I.G.OppAction i → ℝ) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ b, F b ≤ c) :
    ∑ b, I.pred x i h b * F b ≤ c := by
  obtain ⟨hn, hs⟩ := predictive_bounds x i valid h
  calc
    ∑ b, I.pred x i h b * F b ≤ ∑ b, I.pred x i h b * c :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hle b) (hn b)
    _ = (∑ b, I.pred x i h b) * c := (Finset.sum_mul ..).symm
    _ ≤ c := mul_le_of_le_one_left hc hs

private theorem truncation_bounds (valid : I.Valid) (ρ : Strategy I.G i) (n : ℕ)
    (h : I.G.History) : 0 ≤ I.VN x i ρ n h ∧ I.VN x i ρ n h ≤ 1 := by
  induction n generalizing h with
  | zero => simp [Instance.VN]
  | succ n ih =>
    change 0 ≤ average i ρ h (actionValue x i h (I.VN x i ρ n)) ∧
      average i ρ h (actionValue x i h (I.VN x i ρ n)) ≤ 1
    have hd := discount_nonneg (I := I)
    have hd' := sub_nonneg.mpr (discount_le_one (I := I))
    constructor
    · rw [← average_const i ρ h 0]
      refine average_mono i ρ h fun a => Finset.sum_nonneg fun b _ => ?_
      have hu : 0 ≤ (I.G.u i (I.G.join i a b) : ℝ) := by exact_mod_cast I.G.u_nonneg i _
      exact mul_nonneg ((predictive_bounds x i valid h).1 b)
        (add_nonneg (mul_nonneg hd' hu) (mul_nonneg hd (ih _).1))
    · rw [← average_const i ρ h 1]
      refine average_mono i ρ h fun a => predictive_expectation_le x i valid h _ zero_le_one
        fun b => ?_
      have hu : (I.G.u i (I.G.join i a b) : ℝ) ≤ 1 := by exact_mod_cast I.G.u_le_one i _
      calc
        _ ≤ (1 - (I.G.δ : ℝ)) * 1 + (I.G.δ : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu hd') (mul_le_mul_of_nonneg_left (ih _).2 hd)
        _ = 1 := by ring

private theorem truncation_step (valid : I.Valid) (ρ : Strategy I.G i) (n : ℕ)
    (h : I.G.History) : I.VN x i ρ n h ≤ I.VN x i ρ (n + 1) h := by
  induction n generalizing h with
  | zero => exact (truncation_bounds x i valid ρ 1 h).1
  | succ n ih =>
    exact average_mono i ρ h (actionValue_mono x i valid h ih)

private theorem truncation_tail (valid : I.Valid) (ρ : Strategy I.G i) (n m : ℕ)
    (h : I.G.History) : I.VN x i ρ (n + m) h - I.VN x i ρ n h ≤ (I.G.δ : ℝ) ^ n := by
  induction n generalizing h with
  | zero => simpa [Instance.VN] using (truncation_bounds x i valid ρ m h).2
  | succ n ih =>
    rw [Nat.succ_add]
    change average i ρ h (actionValue x i h (I.VN x i ρ (n + m))) -
      average i ρ h (actionValue x i h (I.VN x i ρ n)) ≤ (I.G.δ : ℝ) ^ (n + 1)
    rw [average_sub, ← average_const i ρ h ((I.G.δ : ℝ) ^ (n + 1))]
    refine average_mono i ρ h fun a => ?_
    unfold actionValue
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub, add_sub_add_left_eq_sub, pow_succ']
    refine predictive_expectation_le x i valid h _ (mul_nonneg discount_nonneg
      (pow_nonneg discount_nonneg _)) fun b => ?_
    exact mul_le_mul_of_nonneg_left (ih _) discount_nonneg

private theorem real_of_bounds {v : EReal} {a b : ℝ}
    (ha : (a : EReal) ≤ v) (hb : v ≤ (b : EReal)) :
    ∃ r : ℝ, v = (r : EReal) ∧ a ≤ r ∧ r ≤ b := by
  have he := (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top b) hb)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot a) ha)).symm
  refine ⟨v.toReal, he, EReal.coe_le_coe_iff.mp ?_, EReal.coe_le_coe_iff.mp ?_⟩
  · rwa [← he]
  · rwa [← he]

private theorem value : SValueStatement := by
  intro I valid x i ρ h
  have lower (n : ℕ) : (I.VN x i ρ n h : EReal) ≤ I.V x i ρ h :=
    le_iSup (fun n => (I.VN x i ρ n h : EReal)) n
  have h0 : ((0 : ℝ) : EReal) ≤ I.V x i ρ h := lower 0
  have h1 : I.V x i ρ h ≤ ((1 : ℝ) : EReal) :=
    iSup_le fun n => EReal.coe_le_coe_iff.mpr (truncation_bounds x i valid ρ n h).2
  obtain ⟨v, hv, hv0, hv1⟩ := real_of_bounds h0 h1
  refine ⟨v, hv, hv0, hv1, fun n => ⟨truncation_step x i valid ρ n h, ?_, ?_⟩⟩
  · exact EReal.coe_le_coe_iff.mp (hv ▸ lower n)
  · apply sub_le_iff_le_add.mpr
    have hm : Monotone (fun k => I.VN x i ρ k h) :=
      monotone_nat_of_le_succ (fun k => truncation_step x i valid ρ k h)
    have ht : I.V x i ρ h ≤ ((I.VN x i ρ n h + (I.G.δ : ℝ) ^ n : ℝ) : EReal) := by
      refine iSup_le fun k => EReal.coe_le_coe_iff.mpr ?_
      rcases le_total k n with hkn | hnk
      · exact le_add_of_le_of_nonneg (hm hkn) (pow_nonneg discount_nonneg _)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnk
        linarith [truncation_tail x i valid ρ n m h]
    rw [hv] at ht
    simpa only [add_comm] using EReal.coe_le_coe_iff.mp ht

private theorem gap : SGapStatement := by
  intro I valid x i h
  obtain ⟨v, hv, hv0, hv1, _⟩ := value I valid x i (x i) h
  have hlow : (v : EReal) ≤ I.Vstar x i h := by
    rw [← hv]
    exact le_iSup (fun ρ => I.V x i ρ h) (x i)
  have hhigh : I.Vstar x i h ≤ ((1 : ℝ) : EReal) := by
    refine iSup_le fun ρ => ?_
    obtain ⟨w, hw, _, hw1, _⟩ := value I valid x i ρ h
    rw [hw]
    exact EReal.coe_le_coe_iff.mpr hw1
  obtain ⟨s, hs, hvs, hs1⟩ := real_of_bounds hlow hhigh
  have hd : I.d x i h = ((s - v : ℝ) : EReal) := by
    rw [Instance.d, hs, hv, EReal.coe_sub]
  refine ⟨⟨s - v, hd, sub_nonneg.mpr hvs, by linarith⟩, fun ε => ?_⟩
  rw [hd, EReal.coe_le_coe_iff, sub_le_iff_le_add, add_comm ε v, hv, ← EReal.coe_add]
  rw [← EReal.coe_le_coe_iff, ← hs]
  exact iSup_le_iff

private theorem actions_nonempty (i : I.G.Player) :
    (Finset.univ : Finset (I.G.Act i)).Nonempty :=
  ⟨firstAction I.G i, Finset.mem_univ _⟩

private noncomputable def optimalTruncation : ℕ → I.G.History → ℝ
  | 0, _ => 0
  | n + 1, h => Finset.univ.sup' (actions_nonempty i)
      (actionValue x i h (optimalTruncation n))

private theorem truncation_le_optimal (valid : I.Valid) (ρ : Strategy I.G i) (n : ℕ)
    (h : I.G.History) : I.VN x i ρ n h ≤ optimalTruncation x i n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change average i ρ h (actionValue x i h (I.VN x i ρ n)) ≤ optimalTruncation x i (n + 1) h
    rw [← average_const i ρ h (optimalTruncation x i (n + 1) h)]
    refine average_mono i ρ h fun a => (actionValue_mono x i valid h ih a).trans ?_
    exact Finset.le_sup' (actionValue x i h (optimalTruncation x i n)) (Finset.mem_univ a)

private theorem exists_optimal_action (n : ℕ) (h : I.G.History) :
    ∃ a : I.G.Act i, actionValue x i h (optimalTruncation x i n) a =
      optimalTruncation x i (n + 1) h := by
  let Q := actionValue x i h (optimalTruncation x i n)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Finset.univ Q (actions_nonempty i)
  exact ⟨a, le_antisymm (Finset.le_sup' Q ha) (Finset.sup'_le _ _ hmax)⟩

private theorem deterministic : UDeterministicDeviationStatement := by
  intro I valid x i h N ρ
  classical
  let T := h.length + N
  choose a ha using fun g : I.G.History => exists_optimal_action x i (T - g.length - 1) g
  let π : Strategy I.G i :=
    { prob := fun g b => if b = a g then 1 else 0
      nonneg := fun g b => by split <;> norm_num
      sum_one := fun g => by simp }
  have pure : π.IsPure := fun g => ⟨a g, by simp [π]⟩
  have attains (n : ℕ) (g : I.G.History) (hg : g.length + n = T) :
      I.VN x i π n g = optimalTruncation x i n g := by
    induction n generalizing g with
    | zero => rfl
    | succ n ih =>
      have hn : T - g.length - 1 = n := by omega
      change average i π g (actionValue x i g (I.VN x i π n)) =
        optimalTruncation x i (n + 1) g
      have hnext (b : I.G.OppAction i) :=
        ih (g ++ [I.G.join i (a g) b]) (by
          simp only [List.length_append, List.length_singleton]
          omega)
      calc
        _ = actionValue x i g (I.VN x i π n) (a g) := by
          simp [average, π, ite_mul]
        _ = actionValue x i g (optimalTruncation x i n) (a g) := by
          unfold actionValue
          exact Finset.sum_congr rfl fun b _ => by rw [hnext b]
        _ = optimalTruncation x i (n + 1) g := by simpa only [hn] using ha g
  exact ⟨π, pure, (truncation_le_optimal x i valid ρ N h).trans_eq (attains N h rfl).symm⟩

end Proof

theorem main_result : ValueStatement :=
  ⟨Proof.value, Proof.gap, Proof.deterministic⟩

end P4.Value
