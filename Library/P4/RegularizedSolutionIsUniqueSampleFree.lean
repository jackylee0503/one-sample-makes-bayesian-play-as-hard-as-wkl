import Library.P4.Hard.ExactCells

namespace P4.RegularizedSolutionIsUniqueSampleFree

open P4

/-- `x` with values `W` is an exact solution when player `i` gets the extra stage reward
`(1/128) * posterior(noise) * (1 - sum of squares of the own mixed action)`. -/
def Reg (I : Instance) (x : Profile I.G) (W : I.G.Player → I.G.History → ℝ) : Prop :=
  ∀ (i : I.G.Player) (h : I.G.History),
    let κ : ℝ := (1 / 128) * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1
    let Q : I.G.Act i → ℝ := P4.Existence.Proof.actionValue x i h (W i)
    0 ≤ W i h ∧ W i h ≤ 2 ∧
    W i h = ∑ a, (x i).prob h a * Q a + κ * (1 - ∑ a, (x i).prob h a ^ 2) ∧
    ∀ a, Q a - 2 * κ * (x i).prob h a ≤
      ∑ a', (x i).prob h a' * (Q a' - 2 * κ * (x i).prob h a')

namespace Aux_target

open Existence.Proof Filter
open scoped Topology
noncomputable section

variable {I : Instance} {x y : Profile I.G} {W W' : I.G.Player → I.G.History → ℝ}
  {i : I.G.Player} (hd : I.InD 0 (1 / 2))

def K (x : Profile I.G) (i : I.G.Player) (h : I.G.History) :=
  (1 / 128) * (1 - (I.G.δ : ℝ)) * I.posterior x i h 1

def bonus (ρ : Strategy I.G i) (h : I.G.History) :=
  1 - ∑ a, ρ.prob h a ^ 2

def gap (ρ σ : Strategy I.G i) (h : I.G.History) :=
  ∑ a, (ρ.prob h a - σ.prob h a) ^ 2

def T (x : Profile I.G) (i : I.G.Player) (t : ℕ) (ρ : Strategy I.G i) :
    ℕ → I.G.History → ℝ
  | 0, _ => 0
  | n+1, h =>
    average i ρ h (fun a => ∑ b, I.kernel x i t h b *
      ((1 - (I.G.δ : ℝ)) * (I.G.u i (I.G.join i a b) : ℝ) +
        (I.G.δ : ℝ) * T x i t ρ n (h ++ [I.G.join i a b]))) +
      if t = 1 then (1 / 128) * (1 - (I.G.δ : ℝ)) * bonus ρ h else 0

def R (x : Profile I.G) (i : I.G.Player) (ρ : Strategy I.G i) (n : ℕ) (h : I.G.History) :=
  ∑ t ∈ Finset.range 3, I.posterior x i h t * T x i t ρ n h

include hd in
theorem K_pos (x : Profile I.G) (i : I.G.Player) (h : I.G.History) : 0 < K x i h := by
  have hc : 0 < Fintype.card (I.G.OppAction i) := Fintype.card_pos
  have hz : 0 < I.Z x i h := lt_of_lt_of_le (by positivity)
    (BayesSpine.main_result.1 I hd.valid x i h)
  have hd' := discount_lt_one I
  unfold K Instance.posterior Instance.lik
  simp only [hd.w1, Instance.kernel, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  positivity

include hd in
theorem R_step (x : Profile I.G) (i : I.G.Player) (ρ : Strategy I.G i)
    (n : ℕ) (h : I.G.History) :
    R x i ρ (n+1) h = average i ρ h (actionValue x i h (R x i ρ n)) +
      K x i h * bonus ρ h := by
  have hp (b : I.G.OppAction i) : I.pred x i h b =
      ∑ t ∈ Finset.range 3, I.posterior x i h t * I.kernel x i t h b := by
    unfold Instance.pred
    exact tsum_eq_sum (fun t ht => by
      have ht' : 3 ≤ t := by simpa using ht
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'
      simp [Instance.posterior, Nat.add_comm 3, hd.w_rest])
  have hb (a : I.G.Act i) (b : I.G.OppAction i) (t : ℕ) :
      I.pred x i h b * I.posterior x i (h ++ [I.G.join i a b]) t =
        I.posterior x i h t * I.kernel x i t h b := by
    have he : I.G.opp i (I.G.join i a b) = b := by
      funext j
      simp [Game.opp, Game.join, j.property]
    simpa only [he, mul_comm (I.pred x i h b)] using
      Bellman.main_result.2.2.2.2.2.1 I hd.valid x i h (I.G.join i a b) t
  unfold R
  simp only [T, mul_add (I.posterior x i h _), Finset.sum_add_distrib]
  congr 1
  · simp only [average, actionValue, Finset.mul_sum, mul_left_comm (I.posterior x i h _) (ρ.prob h _)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [hp b, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    · apply Finset.sum_congr rfl
      intro t _
      rw [mul_left_comm (I.pred x i h b) (I.G.δ : ℝ), ← mul_assoc (I.pred x i h b), hb]
      ring
  · simp [K, mul_ite, mul_assoc, mul_comm, mul_left_comm]

theorem local_bound (hx : Reg I x W) (i : I.G.Player) (h : I.G.History)
    (ρ : Strategy I.G i) :
    average i ρ h (actionValue x i h (W i)) + K x i h * bonus ρ h +
      K x i h * gap (x i) ρ h ≤ W i h := by
  let Q := actionValue x i h (W i)
  let k := K x i h
  let p := (x i).prob h
  let q := ρ.prob h
  have H := average_mono i ρ h (hx i h).2.2.2
  rw [average_const] at H
  change (∑ a, q a * (Q a - 2 * k * p a)) ≤ ∑ a, p a * (Q a - 2 * k * p a) at H
  rw [(hx i h).2.2.1]
  change (∑ a, q a * Q a) + k * (1 - ∑ a, q a ^ 2) +
    k * (∑ a, (p a - q a)^2) ≤ (∑ a, p a * Q a) + k * (1 - ∑ a, p a ^ 2)
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib] at H ⊢
  have he : (∑ a, k * (p a - q a)^2) =
      (∑ a, k * p a ^ 2) + (∑ a, k * q a ^ 2) - ∑ a, q a * (2 * k * p a) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have he' : (∑ a, p a * (2 * k * p a)) = 2 * ∑ a, k * p a ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  linarith


def err (I : Instance) (n : ℕ) := 2 * (I.G.δ : ℝ)^n

include hd in
theorem bounds (hx : Reg I x W) (i : I.G.Player) (ρ : Strategy I.G i)
    (n : ℕ) (h : I.G.History) :
    R x i ρ n h + K x i h * gap (x i) ρ h ≤ W i h + err I n +
      (if n = 0 then K x i h * gap (x i) ρ h else 0) ∧
    W i h ≤ R x i (x i) n h + err I n := by
  induction n generalizing h with
  | zero =>
    simp [R, T, err, (hx i h).2.1, add_nonneg (hx i h).1 (by norm_num : (0:ℝ) ≤ 2)]
  | succ n ih =>
    have he : err I (n+1) = (I.G.δ : ℝ) * err I n := by unfold err; rw [pow_succ]; ring
    rw [R_step hd, R_step hd, he, ite_eq_right (Nat.succ_ne_zero _), add_zero]
    constructor
    · have hle (g : I.G.History) : R x i ρ n g ≤ W i g + err I n := by
        have h0 : 0 ≤ K x i g * gap (x i) ρ g :=
          mul_nonneg (K_pos hd x i g).le (Finset.sum_nonneg fun a _ => sq_nonneg _)
        have H := (ih g).1
        split at H <;> linarith
      have A := average_mono i ρ h (fun a => actionValue_le_add hd.valid x i h a hle)
      rw [average_add_const] at A
      linarith [local_bound hx i h ρ]
    · have A := average_mono i (x i) h
        (fun a => actionValue_le_add hd.valid x i h a (fun g => (ih g).2))
      rw [average_add_const] at A
      have E : W i h = average i (x i) h (actionValue x i h (W i)) +
          K x i h * bonus (x i) h := (hx i h).2.2.1
      linarith

def D (x y : Profile I.G) (i : I.G.Player) (n : ℕ) (h : I.G.History) :=
  R x i (x i) n h - R x i (y i) n h + (R y i (y i) n h - R y i (x i) n h)

include hd in
theorem D_bound (hx : Reg I x W) (hy : Reg I y W') (i : I.G.Player)
    (n : ℕ) (hn : n ≠ 0) (h : I.G.History) :
    K x i h * gap (x i) (y i) h ≤ D x y i n h + 4 * err I n := by
  have A := bounds hd hx i (y i) n h
  have B := bounds hd hy i (x i) n h
  simp only [ite_eq_right hn, add_zero] at A B
  have h0 : 0 ≤ K y i h * gap (y i) (x i) h :=
    mul_nonneg (K_pos hd y i h).le (Finset.sum_nonneg fun a _ => sq_nonneg _)
  unfold D
  linarith

include hd in
theorem identify (hx : Reg I x W) (hy : Reg I y W') (i : I.G.Player)
    (h : I.G.History) (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (j : I.G.Player) (H : ∀ n, p * D x y i n h + q * D x y j n h = 0) :
    (x i).prob h = (y i).prob h := by
  have lim : Tendsto (fun n => (p+q) * (4 * err I (n+1))) atTop (𝓝 0) := by
    simpa [err] using (((discount_limit I).comp (tendsto_add_atTop_nat 1)).const_mul 2
      |>.const_mul 4 |>.const_mul (p+q))
  have L : p * (K x i h * gap (x i) (y i) h) ≤ 0 := by
    apply ge_of_tendsto' lim
    intro n
    have A := mul_le_mul_of_nonneg_left (D_bound hd hx hy i (n+1) (by omega) h) hp.le
    have B := mul_le_mul_of_nonneg_left (D_bound hd hx hy j (n+1) (by omega) h) hq
    have h0 : 0 ≤ K x j h * gap (x j) (y j) h :=
      mul_nonneg (K_pos hd x j h).le (Finset.sum_nonneg fun a _ => sq_nonneg _)
    linarith [H (n+1), mul_nonneg hq h0]
  have hg : gap (x i) (y i) h ≤ 0 :=
    nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right L hp) (K_pos hd x i h)
  funext a
  have ha := Finset.single_le_sum (f := fun b => ((x i).prob h b - (y i).prob h b)^2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  unfold gap at hg
  nlinarith

def splitEquiv (G : Game) (i : G.Player) :
    G.JointAction ≃ G.Act i × G.OppAction i where
  toFun e := (e i, G.opp i e)
  invFun ab := G.join i ab.1 ab.2
  left_inv e := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [Game.join]
    · simp [Game.join, Game.opp, hj]
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · simp [Game.join]
    · funext j
      simp [Game.opp, Game.join, j.property]

theorem joint_sum (x : Profile I.G) (i : I.G.Player) (h : I.G.History)
    (f : I.G.JointAction → ℝ) :
    (∑ e, (∏ j, (x j).prob h (e j)) * f e) =
      ∑ a, (x i).prob h a * ∑ b, I.kernel x i 0 h b * f (I.G.join i a b) := by
  rw [← (splitEquiv I.G i).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  let e := I.G.join i a b
  let w := fun j => (x j).prob h (e j)
  change (∏ j, w j) * f e = _
  rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i),
    Finset.prod_subtype (p := fun j => j ≠ i) (F := inferInstance) _ (by simp) w]
  have own : w i = (x i).prob h a := by simp [w, e, Game.join]
  have opp : (∏ j : I.G.Opp i, w j.1) = I.kernel x i 0 h b := by
    rw [Instance.kernel]
    apply Finset.prod_congr rfl
    intro j _
    simp [w, e, Game.join, j.property]
  rw [own, opp, mul_assoc]

theorem peer_sum (x : Profile I.G) (i j : I.G.Player)
    (hu : ∀ e, (I.G.u i e : ℝ) + (I.G.u j e : ℝ) = 1)
    (n : ℕ) (g : I.G.History) :
    T x i 0 (x i) n g + T x j 0 (x j) n g = 1 - (I.G.δ : ℝ)^n := by
  have mass (g : I.G.History) : ∑ e : I.G.JointAction, ∏ k, (x k).prob g (e k) = 1 := by
    have H := joint_sum x i g (fun _ => 1)
    have A := (BayesSpine.main_result.2.2.1 I x i 0 g).2
    simpa [A, (x i).sum_one g] using H
  have step (k : I.G.Player) (m : ℕ) (h : I.G.History) :
      T x k 0 (x k) (m+1) h =
        ∑ e, (∏ l, (x l).prob h (e l)) *
          ((1 - (I.G.δ : ℝ)) * (I.G.u k e : ℝ) +
            (I.G.δ : ℝ) * T x k 0 (x k) m (h ++ [e])) := by
    rw [T, ite_eq_right (by decide : (0:ℕ) ≠ 1), add_zero]
    exact (joint_sum x k h (fun e => (1 - (I.G.δ : ℝ)) * (I.G.u k e : ℝ) +
      (I.G.δ : ℝ) * T x k 0 (x k) m (h ++ [e]))).symm
  induction n generalizing g with
  | zero => simp [T]
  | succ n ih =>
    rw [step, step, ← Finset.sum_add_distrib, ← one_mul (1 - (I.G.δ : ℝ)^(n+1)),
      ← mass g, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_add, add_add_add_comm, ← mul_add, ← mul_add, hu, ih, pow_succ]
    ring

def Free (I : Instance) := ∀ i n h, (I.tree i n h).sampleDepth = 0

theorem tree_eq {G : Game} {i : G.Player} (x y : Profile G) (t : DTree G i)
    (ht : t.sampleDepth = 0) (b : G.OppAction i) : t.eval x b = t.eval y b := by
  induction t with
  | leaf => simp [DTree.eval]
  | coin q hq lo hi ihlo ihhi =>
    simp [DTree.sampleDepth] at ht
    rw [DTree.eval, DTree.eval, ihlo ht.1, ihhi ht.2]
  | sample => simp [DTree.sampleDepth] at ht

theorem fixed_kernel (sf : Free I) (x y : Profile I.G) (i : I.G.Player)
    (t : ℕ) (ht : t ≠ 0) (g : I.G.History) (b : I.G.OppAction i) :
    I.kernel x i t g b = I.kernel y i t g b := by
  match t with
  | 0 => contradiction
  | 1 => rfl
  | m+2 => exact tree_eq x y _ (sf i m g) b

theorem T_eq (ρ : Strategy I.G i) (t : ℕ) (n : ℕ) (h : I.G.History)
    (hk : ∀ g, h <+: g → ∀ b, I.kernel x i t g b = I.kernel y i t g b) :
    T x i t ρ n h = T y i t ρ n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [T, T]
    congr 1
    unfold average
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    have hl : h <+: h ++ [I.G.join i a b] := ⟨_, rfl⟩
    rw [hk h List.prefix_rfl, ih _ (fun g hg => hk g (hl.trans hg))]

def Past (x y : Profile I.G) (h : I.G.History) :=
  ∀ g, g <+: h → g.length < h.length → ∀ i, (x i).prob g = (y i).prob g

theorem post_eq (sf : Free I) {h : I.G.History} (hp : Past x y h)
    (i : I.G.Player) (t : ℕ) :
    I.posterior x i h t = I.posterior y i h t := by
  have E (u : ℕ) : I.lik x i u h = I.lik y i u h := by
    unfold Instance.lik
    apply Finset.prod_congr rfl
    intro s _
    by_cases hz : u = 0
    · subst u
      rw [Instance.kernel, Instance.kernel]
      apply Finset.prod_congr rfl
      intro j _
      rw [hp _ (List.take_prefix _ _) (by simp [s.isLt])]
    · exact fixed_kernel sf x y i u hz _ _
  simp only [Instance.posterior, Instance.Z, E]

def cross (x y : Profile I.G) (i : I.G.Player) (n : ℕ) (h : I.G.History) :=
  T x i 0 (x i) n h - T x i 0 (y i) n h + (T y i 0 (y i) n h - T y i 0 (x i) n h)

theorem exchange (sf : Free I) {h : I.G.History} (i : I.G.Player)
    (hp : ∀ t, I.posterior x i h t = I.posterior y i h t) (n : ℕ) :
    D x y i n h = I.posterior x i h 0 * cross x y i n h := by
  have E (ρ : Strategy I.G i) (t : ℕ) (ht : t ≠ 0) :
      T x i t ρ n h = T y i t ρ n h :=
    T_eq ρ t n h (fun g _ => fixed_kernel sf x y i t ht g)
  simp only [D, R, cross, hp, Finset.sum_range_succ, Finset.sum_range_zero,
    E _ 1 (by decide), E _ 2 (by decide)]
  ring

theorem peer_eq (x y : Profile I.G) (i : I.G.Player) (g : I.G.History)
    (he : ∀ j, j ≠ i → (x j).prob g = (y j).prob g)
    (b : I.G.OppAction i) : I.kernel x i 0 g b = I.kernel y i 0 g b := by
  rw [Instance.kernel, Instance.kernel]
  exact Finset.prod_congr rfl fun j _ => congrFun (he j.1 j.property) _

theorem cross_sum (x y : Profile I.G) (i j : I.G.Player) (hij : i ≠ j)
    (hall : ∀ k, k = i ∨ k = j)
    (hu : ∀ e, (I.G.u i e : ℝ) + (I.G.u j e : ℝ) = 1)
    (n : ℕ) (h : I.G.History) :
    cross x y i n h + cross x y j n h = 0 := by
  let z (x y : Profile I.G) : Profile I.G := Function.update x i (y i)
  have A (x y : Profile I.G) :
      T x i 0 (y i) n h + T y j 0 (x j) n h = 1 - (I.G.δ : ℝ)^n := by
    have H := peer_sum (z x y) i j hu n h
    have zi : z x y i = y i := by simp [z]
    have zj : z x y j = x j := by simp [z, hij.symm]
    rw [zi, zj] at H
    rw [← T_eq (y := z x y) (y i) 0 n h (fun g _ => peer_eq x (z x y) i g
      (fun k hk => by simp [z, hk])), ← T_eq (y := z x y) (x j) 0 n h
      (fun g _ => peer_eq y (z x y) j g (fun k hk => by
        have : k = i := (hall k).resolve_right hk
        subst k
        rw [zi]))] at H
    exact H
  unfold cross
  linarith [A x y, A y x, peer_sum x i j hu n h, peer_sum y i j hu n h]

include hd in
theorem zero_lik (x : Profile I.G) (i : I.G.Player) {h : I.G.History}
    (hz : I.posterior x i h 0 = 0) {g : I.G.History} (hg : h <+: g) :
    I.lik x i 0 g = 0 := by
  obtain ⟨l, rfl⟩ := hg
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    have hc : 0 < Fintype.card (I.G.OppAction i) := Fintype.card_pos
    have H : 0 < I.Z x i h := lt_of_lt_of_le (by positivity)
      (BayesSpine.main_result.1 I hd.valid x i h)
    rw [Instance.posterior, div_eq_zero_iff, hd.w0, mul_eq_zero] at hz
    exact (hz.resolve_right H.ne').resolve_left (by norm_num)
  | append_singleton l e ih =>
    rw [← List.append_assoc, ExactCells.Proof.likelihood_append, ih, zero_mul]

include hd in
theorem zero_agree (sf : Free I) (hx : Reg I x W) (hy : Reg I y W')
    (i : I.G.Player) {h : I.G.History}
    (hz : I.posterior x i h 0 = 0) (hz' : I.posterior y i h 0 = 0)
    (g : I.G.History) (hg : h <+: g) :
    (x i).prob g = (y i).prob g := by
  have E (t : ℕ) : I.lik x i t g = I.lik y i t g := by
    by_cases ht : t = 0
    · subst t
      rw [zero_lik hd x i hz hg, zero_lik hd y i hz' hg]
    · unfold Instance.lik
      exact Finset.prod_congr rfl fun s _ => fixed_kernel sf x y i t ht _ _
  have P (t : ℕ) : I.posterior x i g t = I.posterior y i g t := by
    simp only [Instance.posterior, Instance.Z, E]
  apply identify hd hx hy i g 1 0 (by norm_num) le_rfl i
  intro n
  rw [exchange sf i P, Instance.posterior, zero_lik hd x i hz hg]
  simp

include hd in
theorem agree (sf : Free I) (hx : Reg I x W) (hy : Reg I y W')
    (i j : I.G.Player) (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j)
    (hu : ∀ e, (I.G.u i e : ℝ) + (I.G.u j e : ℝ) = 1)
    (h : I.G.History) (hp : Past x y h) :
    (x i).prob h = (y i).prob h := by
  have A := (BayesSpine.main_result.2.2.2.1 I hd.valid x i h).1 0
  have B := (BayesSpine.main_result.2.2.2.1 I hd.valid x j h).1 0
  rcases B.eq_or_lt with hz | hz
  · have H := zero_agree hd sf hx hy j hz.symm ((post_eq sf hp j 0).symm.trans hz.symm)
    apply identify hd hx hy i h 1 0 (by norm_num) le_rfl i
    intro n
    have E (ρ : Strategy I.G i) : T x i 0 ρ n h = T y i 0 ρ n h := by
      apply T_eq
      intro g hg
      apply peer_eq
      intro k hk
      rw [(hall k).resolve_left hk]
      exact H g hg
    rw [exchange sf i (post_eq sf hp i)]
    simp [cross, E]
  · apply identify hd hx hy i h _ _ hz A j
    intro n
    rw [exchange sf i (post_eq sf hp i), exchange sf j (post_eq sf hp j)]
    linear_combination I.posterior x i h 0 * I.posterior x j h 0 * cross_sum x y i j hij hall hu n h

theorem strategy_eq (ρ σ : Strategy I.G i) (E : ρ.prob = σ.prob) : ρ = σ := by
  cases ρ
  cases σ
  cases E
  rfl

include hd in
theorem unique (sf : Free I) (hx : Reg I x W) (hy : Reg I y W') :
    x = y ∧ W = W' := by
  obtain ⟨hk, _, _, hu⟩ := hd.mp
  let r : I.G.Player := ⟨0, by omega⟩
  let c : I.G.Player := ⟨1, by omega⟩
  have hall (i : I.G.Player) : i = r ∨ i = c := by
    have hi : i.val < 2 := hk ▸ i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hrc : r ≠ c := fun he => by
    have H := congrArg Fin.val he
    exact Nat.zero_ne_one H
  have pay (e : I.G.JointAction) : (I.G.u r e : ℝ) + (I.G.u c e : ℝ) = 1 := by
    rw [(hu e).1, (hu e).2]
    split <;> norm_num
  have A (n : ℕ) (h : I.G.History) (hn : h.length = n) :
      ∀ i, (x i).prob h = (y i).prob h := by
    induction n using Nat.strong_induction_on generalizing h with
    | ind n ih =>
      have hp : Past x y h := fun g _ hg => ih g.length (hg.trans_eq hn) g rfl
      intro i
      rcases hall i with rfl | rfl
      · exact agree hd sf hx hy r c hrc hall pay h hp
      · exact agree hd sf hx hy c r hrc.symm (fun k => (hall k).symm)
          (fun e => by rw [add_comm]; exact pay e) h hp
  have he : x = y := by
    funext i
    exact strategy_eq _ _ (funext fun h => A h.length h rfl i)
  subst y
  refine ⟨rfl, ?_⟩
  funext i h
  have lim : Tendsto (fun n => 2 * err I n) atTop (𝓝 0) := by
    simpa [err] using ((discount_limit I).const_mul 2).const_mul 2
  have L (U V : I.G.Player → I.G.History → ℝ) (hu : Reg I x U) (hv : Reg I x V) :
      U i h - V i h ≤ 0 := by
    apply ge_of_tendsto' lim
    intro n
    have H := (bounds hd hv i (x i) n h).1
    simp [gap] at H
    linarith [(bounds hd hu i (x i) n h).2]
  linarith [L W W' hx hy, L W' W hy hx]

end
end Aux_target

open Aux_target

theorem target : ∀ (I : Instance), I.InD 0 (1 / 2) →
    (∀ (i : I.G.Player) (n : ℕ) (h : I.G.History), (I.tree i n h).sampleDepth = 0) →
    ∀ (x y : Profile I.G) (W W' : I.G.Player → I.G.History → ℝ),
      Reg I x W → Reg I y W' → x = y ∧ W = W' := by
  intro I hd sf x y W W' hx hy
  exact unique hd sf hx hy
