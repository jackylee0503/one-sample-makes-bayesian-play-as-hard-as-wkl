import Library.P4.Cells.AssembledConstructive
import Library.P4.Hard.RobustD0Relay

namespace P4.CausalOneSampleSlice

open P4 Encodable
open P4.AssembledConstructive (D1one)

/-- The belief program (decision tree) used at current history `h` is causal: every policy query
`x_j(· | g)` in it, on every branch, is at `h` itself or at an ancestor of `h` (`g <+: h`, prefix
order). No strict descendant of `h` and no history incomparable to `h` is queried. Nothing else is
asked of the tree. -/
def CausalAt {G : Game} {i : G.Player} (h : G.History) : DTree G i → Prop
  | .leaf _ => True
  | .coin _ _ lo hi => CausalAt h lo ∧ CausalAt h hi
  | .sample _ g kids => g <+: h ∧ ∀ a, CausalAt h (kids a)

/-- `S_causal`: the names in `S = P4.AssembledConstructive.D1one` all of whose belief programs are
causal, for every player and every current history. The program slot is the single tree type
(index `0`), exactly the slot that `D1one` and `Instance.InD` constrain; all later slots have
weight zero in `S` and are padding. -/
def S_causal : Set (ℕ → ℕ) :=
  {p | p ∈ D1one ∧ ∀ (i : (decodeInstance p).G.Player) (h : (decodeInstance p).G.History),
    CausalAt h ((decodeInstance p).tree i 0 h)}

/-! ## Agreement with the notions of the Library -/

/-- Causal is the Library's LOCAL-0. -/
theorem causalAt_iff_local_zero {G : Game} {i : G.Player} (h : G.History) (t : DTree G i) :
    CausalAt h t ↔ t.Local 0 h := by
  induction t with
  | leaf b => exact Iff.rfl
  | coin q hq lo hi h1 h2 => exact and_congr h1 h2
  | sample j g kids ih =>
    refine and_congr ⟨Or.inl, ?_⟩ (forall_congr' ih)
    rintro (hg | ⟨hg, hl⟩)
    · exact hg
    · rw [hg.eq_of_length_le (by simpa using hl)]

/-- `S_causal` is the intersection of `S` with the Library's slice `D 0`. -/
theorem mem_iff (p : ℕ → ℕ) : p ∈ S_causal ↔ p ∈ D1one ∧ p ∈ D 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, { h1.1 with isLocal := fun i h => (causalAt_iff_local_zero h _).mp (h2 i h) }⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i h => (causalAt_iff_local_zero h _).mpr (h2.isLocal i h)⟩

theorem subset_MAIN : S_causal ⊆ MAIN := fun _ h => Dδ_subset_MAIN 1 _ h.1.1

/-- Every instance in `S_causal` has a named solution, so nothing about the selection problem is
won or lost through an instance without solutions. -/
theorem sel_total : (SolProblem S_causal eTol).Total :=
  P4.Existence.Proof.named_total _ subset_MAIN eTol (by norm_num [eTol])

/-- The selection problem reduces to `WKL`. -/
theorem sel_le_WKL : SolProblem S_causal eTol ≤W WKL :=
  P4.TreeReduction.main_result.2.2.2.2.2.1 _ subset_MAIN eTol (by norm_num [eTol]) le_rfl

/-! ## Concrete names -/

open P4.RobustD0Relay.Proof (G)
open P4.RobustD1Relay.Proof.Enc (jc leafC sampleC decode_leafC decode_sampleC)
open P4.MainHardness.Proof (buildInstance buildGame)

/-- The name of the matching-pennies instance (discount `1/2`, weights `1/8, 1/8, 3/4`) whose tree
at the history with code `c` has code `T c`, for both players. -/
def name (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n.unpair.1 = 6 ∧ n.unpair.2.unpair.2.unpair.1 = 0 then T n.unpair.2.unpair.2.unpair.2
  else P4.RobustD1Relay.Proof.Enc.encoder (fun _ => 0) n

theorem name_other (T : ℕ → ℕ) {f : ℕ} (hf : f ≠ 6) (n : ℕ) :
    name T (Nat.pair f n) = P4.RobustD1Relay.Proof.Enc.encoder (fun _ => 0) (Nat.pair f n) := by
  simp only [name, Nat.unpair_pair, hf, false_and, ite_false]

theorem gameOf_name (T : ℕ → ℕ) : gameOf (name T) = G := by
  calc
    gameOf (name T) = buildGame (name T) 0 (fun _ => 0) := by
      change buildGame (name T) 0 (fun j => name T (Nat.pair 1 j)) = _
      congr 1
      funext j
      simp only [name_other T (by decide : (1 : ℕ) ≠ 6),
        P4.RobustD1Relay.Proof.Enc.encoder, Nat.unpair_pair]
    _ = G := by
      change buildGame (name T) 0 (fun _ => 0) =
        buildGame (P4.RobustD1Relay.Proof.Enc.encoder (fun _ => 0)) 0 (fun _ => 0)
      simp only [buildGame, gameOf, name_other T (by decide : (2 : ℕ) ≠ 6),
        name_other T (by decide : (3 : ℕ) ≠ 6)]

theorem decode_name (T : ℕ → ℕ) : decodeInstance (name T) = buildInstance (name T) G :=
  congrArg (buildInstance (name T)) (gameOf_name T)

theorem tree_name (T : ℕ → ℕ) (i : G.Player) (h : G.History) :
    (buildInstance (name T) G).tree i 0 h = G.decodeTree i (T (codeHist h)) := by
  change G.decodeTree i (name T (Nat.pair 6 (Nat.pair i (Nat.pair 0 (codeHist h))))) = _
  simp [name]

/-- Such a name lies in `D L` as soon as its trees are LOCAL-`L` with at most eight samples. -/
theorem name_inD {T : ℕ → ℕ} {L : ℕ}
    (hT : ∀ (i : G.Player) (h : G.History), (G.decodeTree i (T (codeHist h))).Local L h ∧
      (G.decodeTree i (T (codeHist h))).sampleDepth ≤ 8) : name T ∈ D L := by
  change (decodeInstance (name T)).InD L (1 / 2)
  rw [decode_name]
  have hw : (buildInstance (name T) G).w = (P4.RobustD1Relay.Proof.Enc.encoded (fun _ => 0)).w := by
    funext i t
    exact congrArg ratOfNat (name_other T (by decide : (4 : ℕ) ≠ 6) _)
  have ht : (buildInstance (name T) G).tailMod =
      (P4.RobustD1Relay.Proof.Enc.encoded (fun _ => 0)).tailMod := by
    funext i n
    exact name_other T (by decide : (5 : ℕ) ≠ 6) _
  have hv := P4.RobustD1Relay.Proof.Enc.instance_valid (fun _ => 0)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, P4.RobustD1Relay.Proof.Enc.instance_mp (fun _ => 0),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw]; exact hv.w_nonneg
  · rw [hw]; exact hv.w_sum
  · rw [hw]; exact hv.floor_peer
  · rw [hw]; exact hv.floor_noise
  · rw [hw]; exact hv.floor_rest
  · rw [hw, ht]; exact hv.tail
  · rw [hw]; exact P4.RobustD1Relay.Proof.Enc.weight_zero _
  · rw [hw]; exact P4.RobustD1Relay.Proof.Enc.weight_one _
  · rw [hw]; exact P4.RobustD1Relay.Proof.Enc.weight_two _
  · rw [hw]; exact P4.RobustD1Relay.Proof.Enc.weight_rest _
  · intro i h; rw [tree_name]; exact (hT i h).1
  · intro i h; rw [tree_name]; exact (hT i h).2

theorem name_mem_D1one {T : ℕ → ℕ} : name T ∈ D1one ↔ name T ∈ D 1 ∧
    ∀ (i : G.Player) (h : G.History), (G.decodeTree i (T (codeHist h))).sampleDepth ≤ 1 := by
  change (_ ∧ ∀ (i : (decodeInstance (name T)).G.Player) (h : (decodeInstance (name T)).G.History),
    ((decodeInstance (name T)).tree i 0 h).sampleDepth ≤ 1) ↔ _
  rw [decode_name]
  simp only [← tree_name]

theorem name_mem {T : ℕ → ℕ} : name T ∈ S_causal ↔ name T ∈ D1one ∧
    ∀ (i : G.Player) (h : G.History), CausalAt h (G.decodeTree i (T (codeHist h))) := by
  change (_ ∧ ∀ (i : (decodeInstance (name T)).G.Player) (h : (decodeInstance (name T)).G.History),
    CausalAt h ((decodeInstance (name T)).tree i 0 h)) ↔ _
  rw [decode_name]
  simp only [← tree_name]

/-- Code of the tree "draw one sample of player 0 at the history with code `g`, and predict that
the opponent plays the sampled action". -/
def once (g : ℕ) : ℕ := sampleC 0 g (encode [leafC 0, leafC 1])

theorem kids_leaf (i : G.Player) (a : G.Act (G.decodePlayer 0)) :
    ∃ b, G.decodeTree i (nth (encode [leafC 0, leafC 1]) a) = .leaf b := by
  have hl : (a : ℕ) < 2 := a.isLt
  have ha : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega
  rcases ha with ha | ha <;> rw [ha, P4.Representations.Proof.nth_encode]
  · exact ⟨_, decode_leafC G i 0⟩
  · exact ⟨_, decode_leafC G i 1⟩

theorem once_depth (i : G.Player) (g : ℕ) : (G.decodeTree i (once g)).sampleDepth = 1 := by
  rw [once, decode_sampleC]
  have hz : ∀ a : G.Act (G.decodePlayer 0),
      (G.decodeTree i (nth (encode [leafC 0, leafC 1]) a)).sampleDepth = 0 := by
    intro a
    obtain ⟨b, hb⟩ := kids_leaf i a
    rw [hb]; rfl
  change 1 + Finset.univ.sup (fun a : G.Act (G.decodePlayer 0) =>
    (G.decodeTree i (nth (encode [leafC 0, leafC 1]) a)).sampleDepth) = 1
  simp only [hz]
  rfl

theorem once_local (i : G.Player) (h : G.History) (L g : ℕ) :
    (G.decodeTree i (once g)).Local L h ↔
      (G.decodeHist g <+: h ∨ (h <+: G.decodeHist g ∧ (G.decodeHist g).length ≤ h.length + L)) := by
  rw [once, decode_sampleC]
  refine and_iff_left fun a => ?_
  obtain ⟨b, hb⟩ := kids_leaf i a
  beta_reduce
  rw [hb]; trivial

theorem once_causal (i : G.Player) (h : G.History) (g : ℕ) :
    CausalAt h (G.decodeTree i (once g)) ↔ G.decodeHist g <+: h := by
  rw [once, decode_sampleC]
  refine and_iff_left fun a => ?_
  obtain ⟨b, hb⟩ := kids_leaf i a
  beta_reduce
  rw [hb]; trivial

theorem once_mem_D1one {F : ℕ → ℕ} (hF : ∀ (i : G.Player) (h : G.History),
    (G.decodeTree i (once (F (codeHist h)))).Local 1 h) :
    name (fun c => once (F c)) ∈ D1one :=
  name_mem_D1one.mpr ⟨name_inD fun i h => ⟨hF i h, by rw [once_depth]; decide⟩,
    fun i h => (once_depth i _).le⟩

/-- IN: at every history one sample is drawn at the current history itself. -/
theorem current_query_mem : name (fun c => once c) ∈ S_causal :=
  name_mem.mpr ⟨once_mem_D1one (F := id) fun i h => (once_local i h 1 _).mpr
      (Or.inl (by rw [id, G.decodeHist_codeHist])),
    fun i h => (once_causal i h _).mpr (by rw [G.decodeHist_codeHist])⟩

/-- IN: at every history one sample is drawn at the root, an ancestor arbitrarily far back. -/
theorem root_query_mem : name (fun _ => once (codeHist ([] : G.History))) ∈ S_causal := by
  have hr (h : G.History) : G.decodeHist (codeHist ([] : G.History)) <+: h := by
    rw [G.decodeHist_codeHist]; exact List.nil_prefix
  exact name_mem.mpr ⟨once_mem_D1one (F := fun _ => codeHist ([] : G.History))
      fun i h => (once_local i h 1 _).mpr (Or.inl (hr h)),
    fun i h => (once_causal i h _).mpr (hr h)⟩

/-- A joint action of the concrete game. -/
def z : G.JointAction := G.decodeJoint 0

/-- Code of the history one round after the one with code `c`. -/
def next (c : ℕ) : ℕ := codeHist (G.decodeHist c ++ [z])

/-- OUT, at the border: at every history one sample is drawn one round ahead. This name is in `S`,
and the causality clause alone excludes it. -/
theorem next_query_not_mem :
    name (fun c => once (next c)) ∈ D1one ∧ name (fun c => once (next c)) ∉ S_causal := by
  have hn (h : G.History) : G.decodeHist (next (codeHist h)) = h ++ [z] := by
    rw [next, G.decodeHist_codeHist, G.decodeHist_codeHist]
  refine ⟨once_mem_D1one fun i h => (once_local i h 1 _).mpr (Or.inr ?_), fun hm => ?_⟩
  · rw [hn]; exact ⟨List.prefix_append _ _, by simp⟩
  · have hc := (once_causal (G.decodePlayer 0) [] _).mp ((name_mem.mp hm).2 _ [])
    rw [hn] at hc
    simpa using hc.length_le

/-- Code of the tree that draws two samples of player 0, both at the history with code `g`. -/
def twice (g : ℕ) : ℕ := sampleC 0 g (encode [once g, once g])

theorem twice_kid (i : G.Player) (g : ℕ) (a : G.Act (G.decodePlayer 0)) :
    G.decodeTree i (nth (encode [once g, once g]) a) = G.decodeTree i (once g) := by
  have hl : (a : ℕ) < 2 := a.isLt
  have ha : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega
  rcases ha with ha | ha <;> rw [ha, P4.Representations.Proof.nth_encode] <;> rfl

theorem twice_depth (i : G.Player) (g : ℕ) : (G.decodeTree i (twice g)).sampleDepth = 2 := by
  rw [twice, decode_sampleC]
  change 1 + Finset.univ.sup (fun a : G.Act (G.decodePlayer 0) =>
    (G.decodeTree i (nth (encode [once g, once g]) a)).sampleDepth) = 2
  simp only [twice_kid, once_depth]
  rfl

/-- OUT, at the border: two samples on a branch, both at the current history. The queries are
causal and the name is in `D 0`, but it is not in `S`. -/
theorem two_samples_not_mem :
    name (fun c => twice c) ∈ D 0 ∧ name (fun c => twice c) ∉ S_causal := by
  constructor
  · refine name_inD fun i h => ⟨?_, by rw [twice_depth]; decide⟩
    rw [twice, decode_sampleC]
    refine ⟨Or.inl (by rw [G.decodeHist_codeHist]), fun a => ?_⟩
    beta_reduce
    rw [twice_kid, once_local, G.decodeHist_codeHist]
    exact Or.inl List.prefix_rfl
  · intro hm
    have hd := (name_mem_D1one.mp hm.1).2 (G.decodePlayer 0) []
    rw [twice_depth] at hd
    omega

/-- OUT: a query at a history incomparable to the current one, even if the answer is thrown away
(both children are the same leaf) and even below a coin. -/
theorem incomparable_query_not_causal (a b : G.JointAction) (hab : a ≠ b) (i j : G.Player)
    (l : G.OppAction i) :
    ¬ CausalAt [a] (DTree.coin (1 / 2) (by norm_num) (.leaf l) (.sample j [b] fun _ => .leaf l)) := by
  rintro ⟨-, hg, -⟩
  have := hg.eq_of_length rfl
  simp only [List.cons.injEq, and_true] at this
  exact hab this.symm
