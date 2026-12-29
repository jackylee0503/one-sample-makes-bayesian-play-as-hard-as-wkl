import Library.P4.Hard.ExactCells
import Library.P4.Upper.TreeReduction

namespace P4.UniqueZeroInHilbertCubeIsComputable

open P4

namespace Aux_target

open P4.TreeReduction.Proof P4.OracleCodes.Proof P4.OracleCodes
open P4.Representations.Proof (primLeft primRight)
open Filter

abbrev Data := List ℕ × List ℕ

def input (d : Data) (n : ℕ) : Option ℕ :=
  (if n % 2 = 0 then d.1 else d.2)[n / 2]?

def stop (u : Option ℕ) : Bool := decide (u = none ∨ u = some 0)

def seek (t : ℕ) (f : ℕ → Option ℕ) : Option ℕ :=
  let k := (List.range t).findIdx (fun i => stop (f i))
  if k < t ∧ f k = some 0 then some k else none

theorem seek_iff (t : ℕ) (f : ℕ → Option ℕ) (k : ℕ) :
    seek t f = some k ↔ k < t ∧ f k = some 0 ∧ ∀ j < k, ∃ u, f j = some u ∧ u ≠ 0 := by
  unfold seek
  dsimp only
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hh := (List.findIdx_eq (p := fun i => stop (f i))
        (xs := List.range t) (by simpa using h.1)).mp rfl
      refine ⟨h.1, h.2, fun j hj => ?_⟩
      have hj' := hh.2 j hj
      cases he : f j <;> simp [stop, he] at hj' ⊢
      exact hj'
    · rintro ⟨hk, hzero, hp⟩
      apply (List.findIdx_eq (by simpa using hk : k < (List.range t).length)).mpr
      refine ⟨by simp [stop, hzero], fun j hj => ?_⟩
      obtain ⟨u, hu, hn⟩ := hp j hj
      simp [stop, hu, hn]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hk, hzero, hp⟩
    have he : (List.range t).findIdx (fun i => stop (f i)) = k := by
      apply (List.findIdx_eq (by simpa using hk : k < (List.range t).length)).mpr
      refine ⟨by simp [stop, hzero], fun j hj => ?_⟩
      obtain ⟨u, hu, hn⟩ := hp j hj
      simp [stop, hu, hn]
    exact h (he.symm ▸ And.intro hk hzero)

def run (d : Data) : OCode → ℕ → Option ℕ
  | .zero, _ => some 0
  | .succ, n => some (n+1)
  | .left, n => some n.unpair.1
  | .right, n => some n.unpair.2
  | .oracle, n => input d n
  | .pair f g, n => (run d f n).bind fun a => (run d g n).map (Nat.pair a)
  | .comp f g, n => (run d g n).bind (run d f)
  | .prec f g, n => n.unpair.2.rec (motive := fun _ => Option ℕ) (run d f n.unpair.1)
      fun i u => u.bind fun v => run d g (Nat.pair n.unpair.1 (Nat.pair i v))
  | .rfind' f, n => (seek d.1.length fun i =>
      run d f (Nat.pair n.unpair.1 (i + n.unpair.2))).map (· + n.unpair.2)

theorem prim_run (c : OCode) : Primrec₂ (fun d n => run d c n) := by
  induction c with
  | zero => exact Primrec₂.mk (Primrec.const _)
  | succ => exact Primrec₂.mk (Primrec.option_some.comp (Primrec.succ.comp Primrec.snd))
  | left => exact Primrec₂.mk (Primrec.option_some.comp (primLeft.comp Primrec.snd))
  | right => exact Primrec₂.mk (Primrec.option_some.comp (primRight.comp Primrec.snd))
  | oracle =>
    exact Primrec₂.mk (Primrec.list_getElem?.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0)) (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
  | pair f g hf hg =>
    exact Primrec₂.mk (Primrec.option_bind hf (Primrec₂.mk (Primrec.option_map
      (hg.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (Primrec₂.mk (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))))
  | comp f g hf hg =>
    exact Primrec₂.mk (Primrec.option_bind hg (Primrec₂.mk
      (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))
  | prec f g hf hg =>
    exact Primrec₂.mk (Primrec.nat_rec' (h := fun (x : Data × ℕ) (u : ℕ × Option ℕ) =>
      u.2.bind fun v => run x.1 g (Nat.pair x.2.unpair.1 (Nat.pair u.1 v))) (primRight.comp Primrec.snd)
      (hf.comp Primrec.fst (primLeft.comp Primrec.snd))
      (Primrec₂.mk (Primrec.option_bind (Primrec.snd.comp Primrec.snd)
        (Primrec₂.mk (hg.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec₂.natPair.comp (primLeft.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))))))
  | rfind' f hf =>
    have h : Primrec₂ (fun (x : Data × ℕ) i =>
        run x.1 f (Nat.pair x.2.unpair.1 (i + x.2.unpair.2))) :=
      Primrec₂.mk (hf.comp (Primrec.fst.comp Primrec.fst)
        (Primrec₂.natPair.comp (primLeft.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_add.comp Primrec.snd (primRight.comp (Primrec.snd.comp Primrec.fst)))))
    have ht : Primrec (fun x : Data × ℕ => x.1.1.length) :=
      Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
    have hs : Primrec stop := ((Primrec.eq.comp Primrec.id (Primrec.const none)).or
      (Primrec.eq.comp Primrec.id (Primrec.const (some 0)))).decide
    have hi := Primrec.list_findIdx (Primrec.list_range.comp ht)
      (p := fun x i => stop (run x.1 f (Nat.pair x.2.unpair.1 (i + x.2.unpair.2))))
      (Primrec.to₂ (hs.comp h))
    exact Primrec₂.mk (Primrec.option_map
      (Primrec.ite ((Primrec.nat_lt.comp hi ht).and
        (Primrec.eq.comp (h.comp Primrec.id hi) (Primrec.const (some 0))))
        (Primrec.option_some.comp hi) (Primrec.const none))
      (Primrec₂.mk (Primrec.nat_add.comp Primrec.snd (primRight.comp (Primrec.snd.comp Primrec.fst)))))

def data (p q : ℕ → ℕ) (t : ℕ) : Data := (prefixOf p t, prefixOf q t)

theorem read_prefix (q : ℕ → ℕ) (t n : ℕ) (h : n < t) :
    (prefixOf q t)[n]? = some (q n) := by
  simp [prefixOf, List.getElem?_map, List.getElem?_range h]

theorem sound (p q : ℕ → ℕ) (t : ℕ) (c : OCode) (n v : ℕ)
    (h : run (data p q t) c n = some v) : v ∈ c.eval (pairStream p q) n := by
  induction c generalizing n v with
  | zero | succ | left | right => simpa [run, OCode.eval, eq_comm] using h
  | oracle =>
    simp only [run, input, data, OCode.eval, Part.mem_some_iff, pairStream] at h ⊢
    split at h <;> simp_all [prefixOf, List.getElem?_map, Option.map_eq_some_iff,
      List.getElem?_eq_some_iff]
  | pair f g hf hg =>
    simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rw [eval_pair, Part.mem_bind_iff]
    exact ⟨a, hf _ _ ha, (Part.mem_map_iff _).mpr ⟨b, hg _ _ hb, rfl⟩⟩
  | comp f g hf hg =>
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp h
    rw [eval_comp, Part.mem_bind_iff]
    exact ⟨a, hg _ _ ha, hf _ _ hb⟩
  | prec f g hf hg =>
    rw [← Nat.pair_unpair n] at h ⊢
    generalize n.unpair.1 = a at h ⊢
    generalize n.unpair.2 = k at h ⊢
    induction k generalizing v with
    | zero =>
      rw [eval_prec_zero]
      exact hf _ _ (by simpa [run] using h)
    | succ k ih =>
      rw [eval_prec_succ, Part.mem_bind_iff]
      simp only [run, Nat.unpair_pair, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hv⟩ := h
      exact ⟨u, ih _ (by simpa [run] using hu), hg _ _ hv⟩
  | rfind' f hf =>
    simp only [run, Option.map_eq_some_iff, seek_iff] at h
    obtain ⟨k, ⟨_, hz, hp⟩, rfl⟩ := h
    apply (Part.mem_map_iff _).mpr
    refine ⟨k, Nat.mem_rfind.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (Part.mem_map_iff _).mpr ⟨0, hf _ _ hz, by simp⟩
    · intro j hj
      obtain ⟨u, hu, hn⟩ := hp j hj
      exact (Part.mem_map_iff _).mpr ⟨u, hf _ _ hu, by simp [hn]⟩

theorem complete (p q : ℕ → ℕ) (c : OCode) (n v : ℕ)
    (h : v ∈ c.eval (pairStream p q) n) :
    ∀ᶠ t in atTop, run (data p q t) c n = some v := by
  induction c generalizing n v with
  | zero | succ | left | right =>
    exact Eventually.of_forall (fun t => by simpa [run, OCode.eval, eq_comm] using h)
  | oracle =>
    simp only [OCode.eval, Part.mem_some_iff, pairStream] at h
    filter_upwards [eventually_gt_atTop (n / 2)] with t ht
    simp only [run, input, data, h]
    split <;> exact read_prefix _ _ _ ht
  | pair f g hf hg =>
    simp only [eval_pair, Part.mem_bind_iff, Part.mem_map_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    filter_upwards [hf _ _ ha, hg _ _ hb] with t ht hu
    simp [run, ht, hu]
  | comp f g hf hg =>
    rw [eval_comp, Part.mem_bind_iff] at h
    obtain ⟨a, ha, hb⟩ := h
    filter_upwards [hg _ _ ha, hf _ _ hb] with t ht hu
    simp [run, ht, hu]
  | prec f g hf hg =>
    rw [← Nat.pair_unpair n] at h ⊢
    generalize n.unpair.1 = a at h ⊢
    generalize n.unpair.2 = k at h ⊢
    induction k generalizing v with
    | zero =>
      rw [eval_prec_zero] at h
      simpa [run] using hf _ _ h
    | succ k ih =>
      rw [eval_prec_succ, Part.mem_bind_iff] at h
      obtain ⟨u, hu, hv⟩ := h
      filter_upwards [ih _ hu, hg _ _ hv] with t ht hs
      simp only [run, Nat.unpair_pair] at ht ⊢
      simp [ht, hs]
  | rfind' f hf =>
    obtain ⟨k, hk, rfl⟩ := (Part.mem_map_iff _).mp h
    obtain ⟨u, hu, hz⟩ := (Part.mem_map_iff _).mp (Nat.rfind_spec hk)
    have hzero : u = 0 := by simpa using hz
    subst u
    have hp : ∀ᶠ t in atTop, ∀ j ∈ Set.Iio k, ∃ w,
        run (data p q t) f (Nat.pair n.unpair.1 (j + n.unpair.2)) = some w ∧ w ≠ 0 := by
      apply (eventually_all_finite (Set.finite_Iio k)).mpr
      intro j hj
      obtain ⟨w, hw, hn⟩ := (Part.mem_map_iff _).mp (Nat.rfind_min hk hj)
      filter_upwards [hf _ _ hw] with t ht
      exact ⟨w, ht, by simpa using hn⟩
    filter_upwards [eventually_gt_atTop k, hf _ _ hu, hp] with t ht hs hp'
    rw [run, Option.map_eq_some_iff]
    exact ⟨k, (seek_iff _ _ _).mpr ⟨by simpa [data, prefixOf] using ht, hs, hp'⟩, rfl⟩

def dyad (s j : ℕ) : ℕ := Nat.pair (2 * j) (2^(s+1) - 1)

def alphabet (i : ℕ) : List ℕ :=
  (List.range (2^(i.unpair.2 + 1) + 1)).map (dyad i.unpair.2)

def K : Set (ℕ → ℕ) := {q | ∀ i, q i ∈ alphabet i}

theorem prim_dyad : Primrec₂ dyad :=
  Primrec₂.mk (Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    (Primrec.pred.comp (Hilbert.prim_twoPow.comp (Primrec.succ.comp Primrec.fst))))

theorem prim_alphabet : Primrec alphabet :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp
    (Hilbert.prim_twoPow.comp (Primrec.succ.comp primRight))))
    (Primrec₂.mk (prim_dyad.comp (primRight.comp Primrec.fst) Primrec.snd))

def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | t+1 => (words t).flatMap fun l => (alphabet t).map fun a => l ++ [a]

theorem prim_words : Primrec words := by
  have hs : Primrec₂ (fun t (L : List (List ℕ)) =>
      L.flatMap fun l => (alphabet t).map fun a => l ++ [a]) :=
    Primrec₂.mk (Primrec.list_flatMap Primrec.snd (Primrec₂.mk
      (Primrec.list_map (prim_alphabet.comp (Primrec.fst.comp Primrec.fst))
        (Primrec₂.mk (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))))
  exact (Primrec.nat_rec₁ [[]] hs).of_eq (fun t => by
    induction t with
    | zero => rfl
    | succ t ih => simp only [words, ih])

theorem prefix_succ (q : ℕ → ℕ) (t : ℕ) :
    prefixOf q (t+1) = prefixOf q t ++ [q t] := by
  simp [prefixOf, List.range_succ]

theorem mem_words (q : ℕ → ℕ) (hq : q ∈ K) (t : ℕ) : prefixOf q t ∈ words t := by
  induction t with
  | zero => simp [prefixOf, words]
  | succ t ih =>
    rw [words, prefix_succ, List.mem_flatMap]
    exact ⟨_, ih, List.mem_map.mpr ⟨_, hq t, rfl⟩⟩

theorem extend_word (t : ℕ) (l : List ℕ) (hl : l ∈ words t) :
    ∃ q ∈ K, prefixOf q t = l := by
  induction t generalizing l with
  | zero =>
    simp [words] at hl
    exact ⟨fun i => dyad i.unpair.2 0, fun i => List.mem_map.mpr
      ⟨0, by simp, rfl⟩, by simp [prefixOf, hl]⟩
  | succ t ih =>
    rw [words, List.mem_flatMap] at hl
    obtain ⟨w, hw, ha⟩ := hl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := ih w hw
    refine ⟨fun i => if i = t then a else q i, fun i => ?_, ?_⟩
    · by_cases hi : i = t
      · simpa [hi] using ha
      · simpa [hi] using hq i
    · rw [prefix_succ, ite_eq_left rfl]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ite_eq_right (Nat.ne_of_lt (List.mem_range.mp hi))

theorem take_prefix (q : ℕ → ℕ) {s t : ℕ} (h : s ≤ t) :
    (prefixOf q t).take s = prefixOf q s := by
  rw [prefixOf, ← List.map_take, List.take_range, min_eq_left h]
  rfl

theorem uniform (P : ℕ → List ℕ → Prop) (h : ∀ q ∈ K, ∃ t, P t (prefixOf q t)) :
    ∃ t, ∀ l ∈ words t, ∃ s < t+1, P s (l.take s) := by
  have hc : IsCompact K := isCompact_pi_infinite (s := fun i => {x | x ∈ alphabet i})
    (fun i => (List.finite_toSet (alphabet i)).isCompact)
  let U (t : ℕ) := {q : ℕ → ℕ | ∃ s ≤ t, P s (prefixOf q s)}
  have ho : ∀ t, IsOpen (U t) := by
    intro t
    apply isOpen_iff_forall_mem_open.mpr
    rintro q ⟨s, hs, hp⟩
    refine ⟨⋂ i ∈ Finset.range s, {x : ℕ → ℕ | x i = q i}, ?_,
      isOpen_biInter_finset (fun i _ => (isOpen_discrete ({q i} : Set ℕ)).preimage
        (continuous_apply (A := fun _ : ℕ => ℕ) i)), by simp⟩
    intro x hx
    refine ⟨s, hs, ?_⟩
    have he : prefixOf x s = prefixOf q s := by
      apply List.map_congr_left
      intro i hi
      exact Set.mem_iInter₂.mp hx i (Finset.mem_range.mpr (List.mem_range.mp hi))
    rwa [he]
  obtain ⟨t, ht⟩ := hc.elim_directed_cover U ho (fun q hq => by
    obtain ⟨s, hs⟩ := h q hq
    exact Set.mem_iUnion.mpr ⟨s, s, le_rfl, hs⟩)
    (fun a b => ⟨max a b, fun _ ⟨s, hs, hp⟩ => ⟨s, hs.trans (le_max_left _ _), hp⟩,
      fun _ ⟨s, hs, hp⟩ => ⟨s, hs.trans (le_max_right _ _), hp⟩⟩)
  refine ⟨t, fun l hl => ?_⟩
  obtain ⟨q, hq, rfl⟩ := extend_word t l hl
  obtain ⟨s, hs, hp⟩ := ht hq
  exact ⟨s, Nat.lt_succ_of_le hs, by rwa [take_prefix q hs]⟩

open Fraction

def val (n : ℕ) : ℝ := (ratOfNat n : ℝ)

noncomputable def eps (s : ℕ) : ℝ := (1 / 2 : ℝ)^s

theorem eps_nonneg (s : ℕ) : 0 ≤ eps s := by unfold eps; positivity

theorem dyad_val (s j : ℕ) : val (dyad s j) = (j : ℝ) / 2^(s+1) := by
  have h : 2^(s+1) - 1 + 1 = (2 : ℕ)^(s+1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  simp [val, dyad, ratOfNat, Nat.unpair_pair, Nat.mul_mod_right, Nat.cast_sub
    (show 1 ≤ (2 : ℕ)^(s+1) from Nat.one_le_pow _ _ (by decide))]

theorem alphabet_bounds {q : ℕ → ℕ} (hq : q ∈ K) (i : ℕ) :
    0 ≤ val (q i) ∧ val (q i) ≤ 1 := by
  obtain ⟨j, hj, he⟩ := List.mem_map.mp (hq i)
  rw [← he, dyad_val]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ (List.mem_range.mp hj)

theorem approx (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (s : ℕ) :
    ∃ j ≤ 2^(s+1), |val (dyad s j) - x| ≤ eps (s+1) := by
  let d := (2 : ℝ)^(s+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨⌊x * d⌋₊, ?_, ?_⟩
  · have h := Nat.floor_mono (mul_le_of_le_one_left hd.le hx.2)
    rw [show d = ((2^(s+1) : ℕ) : ℝ) by simp [d], Nat.floor_natCast] at h
    simpa [d] using h
  · rw [dyad_val, eps, div_pow, one_pow, abs_le]
    change -(1 / d) ≤ _ / d - x ∧ _ / d - x ≤ 1 / d
    have h₁ := Nat.floor_le (mul_nonneg hx.1 hd.le)
    have h₂ := Nat.lt_floor_add_one (x * d)
    constructor
    · have hh : x - 1 / d ≤ (⌊x*d⌋₊ : ℝ) / d := by
        rw [le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
        linarith
      linarith
    · exact (sub_nonpos.mpr ((div_le_iff₀ hd).mpr h₁)).trans (by positivity)

theorem names (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    ∃ q ∈ K, NamesTable q z := by
  choose j hj he using fun i : ℕ => approx (z i.unpair.1) (hz i.unpair.1) i.unpair.2
  refine ⟨fun i => dyad i.unpair.2 (j i), fun i => List.mem_map.mpr
    ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (hj i)), rfl⟩, fun n s => ?_⟩
  have h := he (Nat.pair n s)
  simp only [Nat.unpair_pair] at h ⊢
  exact h.trans (by unfold eps; rw [pow_succ]; nlinarith [show 0 ≤ (1/2:ℝ)^s by positivity])

theorem consistent (q : ℕ → ℕ) (hq : q ∈ K)
    (h : ∀ n i j, |val (q (Nat.pair n i)) - val (q (Nat.pair n j))| ≤ eps i + eps j) :
    ∃ z, (∀ n, 0 ≤ z n ∧ z n ≤ 1) ∧ NamesTable q z := by
  let L (n i : ℕ) := val (q (Nat.pair n i)) - eps i
  let U (n i : ℕ) := val (q (Nat.pair n i)) + eps i
  let A (n : ℕ) := insert (0 : ℝ) (Set.range (L n))
  have ha (n : ℕ) : (A n).Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hb (n : ℕ) : ∀ x ∈ A n, x ≤ 1 := by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact zero_le_one
    · exact (sub_le_self _ (eps_nonneg i)).trans (alphabet_bounds hq _).2
  refine ⟨fun n => sSup (A n), fun n => ⟨le_csSup ⟨1, hb n⟩ (Set.mem_insert _ _),
    csSup_le (ha n) (hb n)⟩, fun n i => ?_⟩
  have hl : L n i ≤ sSup (A n) := le_csSup ⟨1, hb n⟩ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hu : sSup (A n) ≤ U n i := by
    apply csSup_le (ha n)
    rintro x (rfl | ⟨j, rfl⟩)
    · exact add_nonneg (alphabet_bounds hq _).1 (eps_nonneg i)
    · have hh := (abs_le.mp (h n j i)).2
      unfold L U
      linarith
  change |val (q (Nat.pair n i)) - sSup (A n)| ≤ eps i
  unfold L at hl
  unfold U at hu
  rw [abs_le]
  constructor <;> linarith

def close (a b : ℕ) (e : Q) : Bool :=
  !(decide (less (add (unpack a) e) (unpack b)) ||
    decide (less (add (unpack b) e) (unpack a)))

theorem close_iff (a b : ℕ) (e : Q) :
    close a b e = true ↔ |val a - val b| ≤ value e := by
  simp only [close, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, less_iff,
    value_add, value_unpack, val, abs_le, not_lt]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem prim_close {α : Type} [Primcodable α] {a b : α → ℕ} {e : α → Q}
    (ha : Primrec a) (hb : Primrec b) (he : Primrec e) :
    Primrec (fun x => close (a x) (b x) (e x)) :=
  Primrec.not.comp (Primrec.or.comp
    (prim_less.comp (prim_add.comp (prim_unpack.comp ha) he) (prim_unpack.comp hb)).decide
    (prim_less.comp (prim_add.comp (prim_unpack.comp hb) he) (prim_unpack.comp ha)).decide)

def entry (l : List ℕ) (i : ℕ) := l.getD i 0

theorem entry_prefix (q : ℕ → ℕ) (t i : ℕ) (h : i < t) :
    entry (prefixOf q t) i = q i := by
  simp [entry, List.getD_eq_getElem?_getD, read_prefix q t i h]

def bad (t : ℕ) (l : List ℕ) : Bool :=
  (List.range t).any fun i => (List.range t).any fun j =>
    decide (i.unpair.1 = j.unpair.1) &&
      !close (entry l i) (entry l j) (add (err i.unpair.2) (err j.unpair.2))

def near (n a t : ℕ) (l : List ℕ) : Bool :=
  let i := Nat.pair n.unpair.1 (n.unpair.2 + 2)
  decide (i < t) && close (entry l i) a (err (n.unpair.2 + 1))

def positive (c : OCode) (d : Data) (t : ℕ) : Bool :=
  (List.range t).any fun i =>
    decide (less (err i.unpair.2) (unpack ((run d c i).getD 0)))

def good (c : OCode) (n a t : ℕ) (d : Data) : Bool :=
  bad t d.2 || near n a t d.2 || positive c d t

theorem prim_bad : Primrec₂ bad := by
  refine Primrec₂.mk (Primrec.list_any (Primrec.list_range.comp Primrec.fst) (Primrec₂.mk
    (Primrec.list_any (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) (Primrec₂.mk ?_))))
  have i : Primrec (fun x : ((ℕ × List ℕ) × ℕ) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
  have l : Primrec (fun x : ((ℕ × List ℕ) × ℕ) × ℕ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  exact Primrec.and.comp (Primrec.eq.comp (primLeft.comp i) (primLeft.comp Primrec.snd)).decide
    (Primrec.not.comp (prim_close ((Primrec.list_getD 0).comp l i)
      ((Primrec.list_getD 0).comp l Primrec.snd)
      (prim_add.comp (prim_err.comp (primRight.comp i)) (prim_err.comp (primRight.comp Primrec.snd)))))

theorem prim_good (c : OCode) : Primrec (fun x : ℕ × ℕ × ℕ × Data =>
    good c x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let X := ℕ × ℕ × ℕ × Data
  have n : Primrec (fun x : X => x.1) := Primrec.fst
  have a : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have t : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have d : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have l := Primrec.snd.comp d
  have i := Primrec₂.natPair.comp (primLeft.comp n) (Primrec.succ.comp (Primrec.succ.comp (primRight.comp n)))
  exact Primrec.or.comp (Primrec.or.comp (prim_bad.comp t l)
    (Primrec.and.comp (Primrec.nat_lt.comp i t).decide
      (prim_close ((Primrec.list_getD 0).comp l i) a (prim_err.comp (Primrec.succ.comp (primRight.comp n))))))
    (Primrec.list_any (Primrec.list_range.comp t) (Primrec₂.mk
      (prim_less.comp (prim_err.comp (primRight.comp Primrec.snd))
        (prim_unpack.comp (Primrec.option_getD.comp
          ((prim_run c).comp (d.comp Primrec.fst) Primrec.snd) (Primrec.const 0)))).decide))

def check (c : OCode) (n w : ℕ) (p : List ℕ) : Bool :=
  (words w.unpair.2).all fun l => (List.range (w.unpair.2 + 1)).any fun t =>
    good c n w.unpair.1 t (p.take t, l.take t)

abbrev Args := ℕ × ℕ × List ℕ

def args (y : (Args × List ℕ) × ℕ) : ℕ × ℕ × ℕ × Data :=
  (y.1.1.1, y.1.1.2.1.unpair.1, y.2, y.1.1.2.2.take y.2, y.1.2.take y.2)

theorem prim_args : Primrec args := by
  let Y := Args × List ℕ
  have x : Primrec (fun y : Y × ℕ => y.1.1) := Primrec.fst.comp Primrec.fst
  have w : Primrec (fun y : Y × ℕ => y.1.1.2.1) := (Primrec.fst.comp Primrec.snd).comp x
  have p : Primrec (fun y : Y × ℕ => y.1.1.2.2) := (Primrec.snd.comp Primrec.snd).comp x
  have l : Primrec (fun y : Y × ℕ => y.1.2) := Primrec.snd.comp Primrec.fst
  have t : Primrec (fun y : Y × ℕ => y.2) := Primrec.snd
  have hp := Primrec.list_take.comp t p
  have hl := Primrec.list_take.comp t l
  exact (Primrec.fst.comp x).pair ((primLeft.comp w).pair (t.pair (hp.pair hl)))

def step (c : OCode) (y : Args × List ℕ) (t : ℕ) :=
  let v := args (y,t)
  good c v.1 v.2.1 v.2.2.1 v.2.2.2

theorem prim_step (c : OCode) : Primrec₂ (step c) :=
  Primrec.to₂ ((prim_good c).comp prim_args)

def inner (c : OCode) (x : Args) (l : List ℕ) :=
  (List.range (x.2.1.unpair.2 + 1)).any (step c (x,l))

theorem prim_inner (c : OCode) : Primrec₂ (inner c) := by
  have w : Primrec (fun y : Args × List ℕ => y.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec₂.mk (Primrec.list_any (Primrec.list_range.comp
    (Primrec.succ.comp (primRight.comp w))) (prim_step c))

theorem prim_check (c : OCode) : Primrec (fun x : Args => check c x.1 x.2.1 x.2.2) := by
  have w : Primrec (fun x : Args => x.2.1) := Primrec.fst.comp Primrec.snd
  exact Primrec.list_all (prim_words.comp (primRight.comp w)) (prim_inner c)

theorem check_sound (c : OCode) (p : ℕ → ℕ) (n w : ℕ) :
    check c n w (prefixOf p w.unpair.2) = true →
      ∀ q ∈ K, ∃ t, good c n w.unpair.1 t (data p q t) = true := by
  · intro h q hq
    obtain ⟨t, ht, hg⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ (mem_words q hq w.unpair.2))
    have ht' := Nat.le_of_lt_succ (List.mem_range.mp ht)
    rw [take_prefix p ht', take_prefix q ht'] at hg
    exact ⟨t, hg⟩


theorem bad_iff (q : ℕ → ℕ) (t : ℕ) :
    bad t (prefixOf q t) = true ↔ ∃ i < t, ∃ j < t, i.unpair.1 = j.unpair.1 ∧
      eps i.unpair.2 + eps j.unpair.2 < |val (q i) - val (q j)| := by
  simp only [bad, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.eq_false_iff, Ne, close_iff, value_add, value_err, not_le, eps]
  constructor <;> rintro ⟨i, hi, j, hj, he, hh⟩ <;> refine ⟨i, hi, j, hj, he, ?_⟩
  · rwa [entry_prefix q t i hi, entry_prefix q t j hj] at hh
  · rwa [entry_prefix q t i hi, entry_prefix q t j hj]

theorem near_iff (q : ℕ → ℕ) (m s a t : ℕ) :
    near (Nat.pair m s) a t (prefixOf q t) = true ↔
      Nat.pair m (s+2) < t ∧ |val (q (Nat.pair m (s+2))) - val a| ≤ eps (s+1) := by
  simp only [near, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq, close_iff, value_err, eps]
  exact and_congr_right (fun h => by rw [entry_prefix _ _ _ h])

theorem positive_iff (c : OCode) (p q : ℕ → ℕ) (t : ℕ) :
    positive c (data p q t) t = true ↔ ∃ i < t, eps i.unpair.2 <
      val ((run (data p q t) c i).getD 0) := by
  simp [positive, less_iff, eps, val]

theorem cover (c : OCode) (p : ℕ → ℕ) (f : (ℕ → ℝ) → ℕ → ℝ) (r : ℕ → ℝ)
    (hf : ∀ z, (∀ i, 0 ≤ z i ∧ z i ≤ 1) → ∀ q, NamesTable q z →
      ∃ v, Realizes c (pairStream p q) v ∧ NamesTable v (f z))
    (hu : ∀ z, (∀ i, 0 ≤ z i ∧ z i ≤ 1) → (∀ k, f z k ≤ 0) → z = r)
    (m s a : ℕ) (ha : |val a - r m| ≤ eps (s+2)) :
    ∃ w, check c (Nat.pair m s) w (prefixOf p w.unpair.2) = true := by
  let P (t : ℕ) (l : List ℕ) := good c (Nat.pair m s) a t (prefixOf p t, l) = true
  have hp : ∀ q ∈ K, ∃ t, P t (prefixOf q t) := by
    intro q hq
    by_cases h : ∀ n i j, |val (q (Nat.pair n i)) - val (q (Nat.pair n j))| ≤ eps i + eps j
    · obtain ⟨z, hz, hn⟩ := consistent q hq h
      by_cases he : ∀ k, f z k ≤ 0
      · have hzr := hu z hz he
        subst z
        refine ⟨Nat.pair m (s+2) + 1, ?_⟩
        unfold P good
        apply Bool.or_eq_true_iff.mpr
        left
        apply Bool.or_eq_true_iff.mpr
        right
        apply (near_iff _ _ _ _ _).mpr
        refine ⟨Nat.lt_succ_self _, ?_⟩
        have hb : |val (q (Nat.pair m (s+2))) - r m| ≤ eps (s+2) := hn m (s+2)
        rw [abs_le] at hb ha ⊢
        unfold eps at *
        rw [pow_succ (1/2:ℝ) (s+1)] at hb ha
        constructor <;> linarith
      · obtain ⟨k, hk⟩ := not_forall.mp he
        obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos (lt_of_not_ge hk)) (by norm_num : (1/2:ℝ) < 1)
        obtain ⟨v, hv, hname⟩ := hf z hz q hn
        obtain ⟨t, ht, hr⟩ := ((eventually_gt_atTop (Nat.pair k j)).and
          (complete p q c _ _ (hv (Nat.pair k j)))).exists
        refine ⟨t, Bool.or_eq_true_iff.mpr (Or.inr ((positive_iff c p q t).mpr ⟨_, ht, ?_⟩))⟩
        rw [hr, Nat.unpair_pair]
        have hb := (abs_le.mp (hname k j)).1
        unfold eps val
        simp only [Option.getD_some]
        linarith
    · push Not at h
      obtain ⟨n, i, j, hh⟩ := h
      let t := max (Nat.pair n i) (Nat.pair n j) + 1
      refine ⟨t, Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl
        ((bad_iff q t).mpr ⟨Nat.pair n i, by unfold t; omega, Nat.pair n j, by unfold t; omega, ?_⟩))))⟩
      simpa using hh
  obtain ⟨t, ht⟩ := uniform P hp
  refine ⟨Nat.pair a t, ?_⟩
  simp only [check, Nat.unpair_pair, List.all_eq_true, List.any_eq_true, List.mem_range]
  intro l hl
  obtain ⟨b, hb, hg⟩ := ht l hl
  exact ⟨b, hb, by rw [take_prefix p (Nat.le_of_lt_succ hb)]; exact hg⟩

theorem correct (c : OCode) (p : ℕ → ℕ) (r y : ℕ → ℝ)
    (hz : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hy : ∀ i, y i ≤ 0)
    (hf : ∀ q, NamesTable q r → ∃ v, Realizes c (pairStream p q) v ∧ NamesTable v y)
    (m s w : ℕ) (hw : check c (Nat.pair m s) w (prefixOf p w.unpair.2) = true) :
    |val w.unpair.1 - r m| ≤ eps s := by
  obtain ⟨q, hq, hn⟩ := names r hz
  obtain ⟨v, hv, hname⟩ := hf q hn
  obtain ⟨t, ht⟩ := check_sound c p _ _ hw q hq
  rcases Bool.or_eq_true_iff.mp ht with h | h
  · rcases Bool.or_eq_true_iff.mp h with hb | ha
    · obtain ⟨i, _, j, _, he, hh⟩ := (bad_iff q t).mp hb
      have hi := hn i.unpair.1 i.unpair.2
      have hj := hn j.unpair.1 j.unpair.2
      rw [Nat.pair_unpair, he] at hi
      rw [Nat.pair_unpair] at hj
      unfold eps val at hh
      rw [lt_abs] at hh
      rw [abs_le] at hi hj
      exfalso
      rcases hh with hh | hh <;> linarith
    · have ha' := ((near_iff q m s _ t).mp ha).2
      have hb : |val (q (Nat.pair m (s+2))) - r m| ≤ eps (s+2) := hn m (s+2)
      rw [abs_le] at ha' hb ⊢
      unfold eps at *
      rw [pow_succ (1/2:ℝ) (s+1), pow_succ (1/2:ℝ) s] at hb
      rw [pow_succ (1/2:ℝ) s] at ha'
      constructor <;> nlinarith [show 0 ≤ (1/2:ℝ)^s by positivity]
  · obtain ⟨i, _, hi⟩ := (positive_iff c p q t).mp h
    have hh := (abs_le.mp (hname i.unpair.1 i.unpair.2)).2
    rw [Nat.pair_unpair] at hh
    cases he : run (data p q t) c i with
    | none =>
      simp [he, val, ratOfNat] at hi
      exact False.elim ((not_lt_of_ge (eps_nonneg _)) hi)
    | some u =>
      have hu := Part.mem_unique (sound p q t c i u he) (hv i)
      simp only [he, Option.getD_some, hu, val, eps] at hi
      linarith [hy i.unpair.1]


end Aux_target

open Aux_target P4.TreeReduction.Proof P4.OracleCodes.Proof P4.OracleCodes
open P4.Representations.Proof (primRight)

theorem target : ∀ (D : Set (ℕ → ℕ)) (c : OCode) (f : (ℕ → ℕ) → (ℕ → ℝ) → ℕ → ℝ)
    (r : (ℕ → ℕ) → ℕ → ℝ),
    (∀ p ∈ D, ∀ z : ℕ → ℝ, (∀ m, 0 ≤ z m ∧ z m ≤ 1) →
      ∀ q, NamesTable q z → ∃ v, Realizes c (pairStream p q) v ∧ NamesTable v (f p z)) →
    (∀ p ∈ D, (∀ m, 0 ≤ r p m ∧ r p m ≤ 1) ∧ ∀ k, f p (r p) k ≤ 0) →
    (∀ p ∈ D, ∀ z : ℕ → ℝ, (∀ m, 0 ≤ z m ∧ z m ≤ 1) → (∀ k, f p z k ≤ 0) → z = r p) →
    ∃ c' : OCode, ∀ p ∈ D, ∃ v, Realizes c' p v ∧ NamesTable v (r p) := by
  intro D c f r hf hr hu
  have hp : Program.Runs (fun p t => prefixOf p t) := prefixCode
  have hw : Program.Runs (fun _ (x : ℕ × ℕ) => x.2.unpair.2) :=
    Program.pure (primRight.comp Primrec.snd)
  have hc : Program.Runs (fun p (x : ℕ × ℕ) =>
      check c x.1 x.2 (prefixOf p x.2.unpair.2)) :=
    Program.map (prim_check c) (Program.pair (Program.pure Primrec.fst)
      (Program.pair (Program.pure Primrec.snd) (Program.comp hp hw)))
  obtain ⟨b, hb⟩ := Program.find (Program.map
    (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)) hc)
  refine ⟨.comp .left b, fun p hp' => ?_⟩
  have ht (n : ℕ) : ∃ w, w ∈ b.eval p n := by
    rw [hb]
    apply Part.dom_iff_mem.mp
    apply Nat.rfind_dom.mpr
    obtain ⟨j, _, hj⟩ := approx (r p n.unpair.1) ((hr p hp').1 _) (n.unpair.2 + 1)
    obtain ⟨w, hw'⟩ := cover c p (f p) (r p) (hf p hp') (hu p hp') _ _ _ hj
    rw [Nat.pair_unpair] at hw'
    exact ⟨w, by simp [hw'], fun {_} _ => trivial⟩
  choose w hw' using ht
  refine ⟨fun n => (w n).unpair.1, fun n => ?_, fun m s => ?_⟩
  · rw [eval_comp, Part.mem_bind_iff]
    exact ⟨_, hw' n, by simp [OCode.eval]⟩
  · have h := hw' (Nat.pair m s)
    rw [hb] at h
    have hs := Nat.rfind_spec h
    simp at hs
    exact correct c p (r p) (f p (r p)) (hr p hp').1 (hr p hp').2
      (hf p hp' _ (hr p hp').1) m s _ hs
