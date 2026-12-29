import Library.P4.CausalOneSampleSlice

namespace P4.WKLReducesToRobustSelectionOnCausalOneSampleSlice

open P4
open P4.CausalOneSampleSlice (S_causal)

namespace Aux_target

open Encodable
open P4.RobustD0Relay.Proof
open P4.RobustD1Relay.Proof.Relay (oppAll relayer waiter zAct)
open P4.RobustD1Relay.Proof (envelope winningOpp wait_winningOpp relay_winningOpp
  reward_eq post_dist Ratios gap advance peer noise opp_z_wait opp_z_relay waiter_val)
open P4.RobustD1Relay.Proof.Enc (jc zc jm leafC coinC sampleC fairC halfC eighthC kill jc_inj
  eval_leaf eval_coin eval_fair half_val eighth_val opp_row opp_col
  primZc primLeafC primBranch onListsKill onListsEncoder)
open P4.MainHardness.Proof (OnLists decodedWord primDecodedWord wordBound primWordBound
  entryHist primEntryHist onListsChild dead dead_agree buildInstance buildGame
  bit dead_mono decodedWord_encode extendible extendible_child extendible_mem root_extendible
  roundBit_spec)

def readerCode (j g c q : ℕ) : ℕ :=
  coinC q (leafC c) (sampleC j g (encode [leafC 0, leafC 1]))

def relayTree (p : ℕ → ℕ) (i : ℕ) (l : List ℕ) : ℕ :=
  let (phase, k, u, c) := scan l
  let σ := decodedWord (k-6)
  if phase = 0 then
    if i = 0 then coinC eighthC (leafC 0) (leafC 1) else leafC 0
  else if phase = 1 then
    if i = 0 then coinC eighthC (leafC 0) (leafC 1) else leafC 1
  else if phase = 2 ∨ phase = 4 then
    if 1 ≤ u ∧ kill p σ (u-1) = true then terminalCode (dead p (σ ++ [false]) (u-1))
    else if i = (u+1)%2 then readerCode u (encode (l.take (2*k+2+u))) (u%2) (if phase = 2 then Nat.pair 58 99 else halfC)
    else if phase = 2 then coinC (Nat.pair 214 306) (leafC 0) (leafC 1)
    else if c = (if u%2 = 0 then jc 0 1 else jc 1 1) then fairC
    else leafC 0
  else leafC 0

def encoder (p : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n.unpair.1 = 6 ∧ n.unpair.2.unpair.2.unpair.1 = 0 then
    relayTree p n.unpair.2.unpair.1 (listOf n.unpair.2.unpair.2.unpair.2)
  else P4.RobustD1Relay.Proof.Enc.encoder (fun _ => 0) n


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

theorem tree_local (p : ℕ → ℕ) (i : G.Player) (h : G.History) :
    BoundedLocal h i 1 (relayTree p i (h.map codeJoint)) := by
  have hl (c : ℕ) : BoundedLocal h i 1 (leafC c) :=
    local_mono (Nat.zero_le _) (leaf_local _ _ _)
  have hc (q : ℕ) : BoundedLocal h i 1 (coinC q (leafC 0) (leafC 1)) :=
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
        apply sample_local
        rw [code_prefix]
        exact List.take_prefix ..
        all_goals exact leaf_local _ _ _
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


theorem encoder_dom (p : ℕ → ℕ) : encoder p ∈ S_causal := by
  change ((decodeInstance (encoder p)).InD 1 (1/2) ∧ _) ∧ _
  rw [decode_encoder]
  obtain ⟨hw0, hw1, hw2, ht⟩ := encoded_weights p
  have hl (i : G.Player) (h : G.History) :
      ((encoded p).tree i 0 h).Local 0 h ∧ ((encoded p).tree i 0 h).sampleDepth ≤ 1 := by
    rw [tree_eq]
    exact tree_local p i h
  refine ⟨⟨⟨encoded_valid p, encoded_mp p, hw0, hw1, hw2, ht, ?_,
    fun i h => (hl i h).2.trans (by decide)⟩, fun i h => (hl i h).2⟩,
    fun i h => (P4.CausalOneSampleSlice.causalAt_iff_local_zero h _).mpr (hl i h).1⟩
  intro i h
  have H := (hl i h).1
  generalize (encoded p).tree i 0 h = t at *
  induction t with
  | leaf => trivial
  | coin _ _ _ _ a b => exact ⟨a H.1, b H.2⟩
  | sample _ _ _ ih =>
    refine ⟨H.1.imp id (fun e => ⟨e.1, by omega⟩), fun a => ih a (H.2 a)⟩

theorem primReader (q : ℕ) : Primrec (fun a : ℕ × ℕ × ℕ => readerCode a.1 a.2.1 a.2.2 q) :=
  (primBranch 1).comp ((Primrec.const q).pair
    ((primLeafC.comp (Primrec.snd.comp Primrec.snd)).pair
      ((primBranch 2).comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.const (encode [leafC 0, leafC 1])))))))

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
  have args := (u.pair
    ((Primrec.encode.comp (Primrec.list_take.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) k)
        (Primrec.const 2)) u) Primrec.snd)).pair (Primrec.nat_mod.comp u (Primrec.const 2))))
  have reader := Primrec.ite (Primrec.eq.comp phase (Primrec.const 2))
    ((primReader (Nat.pair 58 99)).comp args) ((primReader halfC).comp args)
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
          (Primrec.ite (tag 2) (pconst (coinC (Nat.pair 214 306) (leafC 0) (leafC 1)))
            (Primrec.ite fairMove (pconst fairC) (pconst (leafC 0))))))
        (pconst (leafC 0))))
  refine proof.of_eq ?_
  rintro ⟨oracle, i, l⟩
  let p := fun n => oracle.getD n 0
  change _ = relayTree p i l
  rcases hs : scan l with ⟨f, k', u', c'⟩
  simp [relayTree, hs, scan', p, Bool.cond_eq_ite]
  split_ifs <;> rfl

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

variable {p : ℕ → ℕ} {x : Profile G}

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


noncomputable def predicted (y : ℝ) := 71/100 + (29/100)*y
noncomputable def signal (y : ℝ) := (1+y)/2
noncomputable def amplified (y : ℝ) := (predicted y + signal y)/2

theorem eval_reader (x : Profile G) (i : G.Player) (j g c q : ℕ) (hc : c ≤ 1) :
    (G.decodeTree i (readerCode j g c q)).eval x (oppAll G i c) =
      let t := ((clamp01 (ratOfNat q) : ℚ) : ℝ)
      (1-t) + t * (x (G.decodePlayer j)).prob (G.decodeHist g) (G.decodeAct (G.decodePlayer j) c) := by
  rw [readerCode, eval_coin (fun _ => 0), eval_leaf (fun _ => 0) x i hc hc,
    eval_sample, eval_leaf (fun _ => 0) x i (by decide) hc,
    eval_leaf (fun _ => 0) x i (by decide) hc]
  have h : c = 0 ∨ c = 1 := by omega
  rcases h with rfl | rfl
  · rw [show G.decodeAct (G.decodePlayer j) 0 = 0 by rfl]
    have e := other_prob (x := x) (G.decodePlayer j) (G.decodeHist g) (a := 0) (by decide)
    change (x _).prob _ 1 = 1 - (x _).prob _ 0 at e
    rw [e]
    simp
  · simp [show G.decodeAct (G.decodePlayer j) 1 = 1 by rfl]

theorem reader_kernel (p : ℕ → ℕ) (x : Profile G) {k u f c : ℕ} {h : G.History}
    (hs : state h = (f,k,u,c)) (hf : f = 2 ∨ f = 4)
    (hp : level k u <+: h)
    (ha : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) :
    (encoded p).kernel x (waiter G u) 2 h (oppAll G (waiter G u) (u%2)) =
      if f = 2 then predicted (relayProb x k u) else signal (relayProb x k u) := by
  change scan (h.map codeJoint) = _ at hs
  rw [kernel_tree, show relayTree p (waiter G u) (h.map codeJoint) =
      readerCode u (encode ((h.map codeJoint).take (2*k+2+u))) (u%2)
        (if f = 2 then Nat.pair 58 99 else halfC) by
    rcases hf with rfl | rfl <;> simp [relayTree, hs, ha, waiter_val (encoded_mp p)]]
  rw [eval_reader _ _ _ _ _ _ (by omega), code_prefix, level_prefix hp]
  change (let t := ((clamp01 (ratOfNat (if f = 2 then Nat.pair 58 99 else halfC)) : ℚ) : ℝ)
    (1-t) + t * relayProb x k u) = _
  rcases hf with rfl | rfl
  · norm_num [predicted, clamp01, ratOfNat, Nat.unpair_pair] <;> ring
  · simp only [show (4 : ℕ) ≠ 2 by decide, ite_false, half_val, signal]
    ring

theorem signal_bounds (x : Profile G) (k u : ℕ) :
    1/2 ≤ signal (relayProb x k u) ∧ signal (relayProb x k u) ≤ 1 := by
  have h0 : 0 ≤ relayProb x k u := prob_nonneg _ _ _
  have h1 : relayProb x k u ≤ 1 := prob_le_one _ _ _
  unfold signal
  constructor <;> linarith

theorem reader_exit_value {k u c : ℕ} {h : G.History} (hs : state h = (4,k,u,c))
    (hpre : level k u <+: h)
    (ha : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) :
    ValueBand (I := encoded p) x (waiter G u) h (signal (relayProb x k u)) := by
  have hb := signal_bounds x k u
  apply value_const_state _ (fun _ => rfl) h hs (waiter G u) (a := 1) (by decide)
    (by linarith [hb.1]) hb.2
  intro g hg hprefix
  rw [wait_winningOpp MP]
  simpa using reader_kernel p x hg (Or.inr rfl) (hpre.trans hprefix) ha

theorem reader_play_exit {k u : ℕ} (hk : 6 ≤ k) {a c : ℕ}
    (hne : a ≠ 0 ∨ c ≠ u%2) (ha : a ≤ 1) (hc : c ≤ 1)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) :
    ValueBand (I := encoded p) x (waiter G u) (play (encoded p) (waiter G u) (level k u) a c)
      (signal (relayProb x k u)) := by
  obtain ⟨z, hz⟩ := reader_child_exit (p := p) hk hne ha hc
  exact reader_exit_value hz (List.prefix_append _ _) halt

theorem reader_band_gap {k u : ℕ} (hk : 6 ≤ k)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true)) :
    let i := waiter G u
    let h := level k u
    ValueBand (I := encoded p) x i h (amplified (relayProb x k u)) ∧
      (encoded p).posterior x i h 2 * (13/400 : ℝ) - (encoded p).posterior x i h 0 ≤
      (encoded p).Qstar x i h (G.decodeAct i 1) - (encoded p).Qstar x i h (G.decodeAct i 0) := by
  let I := encoded p
  let i := waiter G u
  let h := level k u
  let c := u%2
  let v := signal (relayProb x k u)
  have hc : c ≤ 1 := by dsimp [c]; omega
  have hc' : 1-c ≤ 1 := by omega
  have hn : 1-c ≠ c := by omega
  have hp0 : 0 ≤ relayProb x k u := prob_nonneg _ _ _
  have hv := signal_bounds x k u
  have hq : 71/100 ≤ predicted (relayProb x k u) := by unfold predicted; linarith
  let q := predicted (relayProb x k u)
  change 1/2 ≤ v ∧ v ≤ 1 at hv
  change 71/100 ≤ q at hq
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
  have hkernel : I.kernel x i 2 h (oppAll G i c) = q := by
    exact (reader_kernel p x (state_level hk u) (Or.inl rfl) List.prefix_rfl halt).trans (if_pos rfl)
  have hcomp := kernel_complement p x i h hc
  have hg : weighted (I := I) x i h 1 c v v = amplified (relayProb x k u) := by
    rw [weighted, hwin, hkernel]
    unfold amplified
    dsimp [v,q]
    ring
  have hb : weighted (I := I) x i h 0 c 1 v = (1+(1-q)*v)/2 := by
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
  have hgap : (13/400 : ℝ) ≤ amplified (relayProb x k u) - (1+(1-q)*v)/2 := by
    change (13/400 : ℝ) ≤ (q+v)/2 - (1+(1-q)*v)/2
    nlinarith only [hq, hv.1, mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hv.1)]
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
    (encoded p).kernel x (relayer G u) 2 (level k u) (oppAll G (relayer G u) 0) = 200/307 := by
  have hi : (relayer G u : ℕ) ≠ (u+1)%2 := by
    rw [P4.RobustD1Relay.Proof.relayer_val MP]
    omega
  have hs : scan ((level k u).map codeJoint) = (2,k,u,0) := state_level hk u
  rw [kernel_tree, show relayTree p (relayer G u) ((level k u).map codeJoint) =
    coinC (Nat.pair 214 306) (leafC 0) (leafC 1) by simp [relayTree, hs, halt, hi]]
  rw [eval_coin (fun _ => 0), eval_leaf (fun _ => 0) x _ (by decide) (by decide),
    eval_leaf (fun _ => 0) x _ (by decide) (by decide)]
  norm_num [clamp01, ratOfNat, Nat.unpair_pair]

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
    (I.posterior x i h 2 * ((100/307)*(v-321/400)) - I.posterior x i h 0 ≤ good-bad) ∧
      (I.posterior x i h 2 * ((100/307)*(321/400-v)) - I.posterior x i h 0 ≤ bad-good) := by
  let I := encoded p
  let i := relayer G u
  let h := level k u
  let a := u%2
  have ha : a ≤ 1 := by dsimp [a]; omega
  have ha' : 1-a ≤ 1 := by omega
  have e0 : ValueBand (I := I) x i (play I i h a 0) v := by
    have hf := relayer_child_forward (p := p) k u
    change play I i h a 0 = level k (u+1) at hf
    rw [hf]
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
  have hkernel : I.kernel x i 2 h (oppAll G i 0) = 200/307 := relayer_kernel (p := p) (x := x) hk halt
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
  have eg : weighted (I := I) x i h a 0 v (1/2) = (200/307+(200/307)*v+(107/307)*(1/2))/2 := by
    rw [weighted, wg, hkernel]
    ring
  have eb : weighted (I := I) x i h (1-a) 0 1 1 = (107/307+1)/2 := by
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

theorem predicted_bounds {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    2/3 ≤ predicted y ∧ predicted y ≤ 1 ∧ y ≤ predicted y := by
  unfold predicted
  constructor
  · linarith
  constructor <;> linarith

theorem reader_force {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k u : ℕ} (hk : 6 ≤ k)
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true))
    (hr : Ratios (I := encoded p) x (waiter G u) (level k u) (1/12500) (1/40)) :
    (x (waiter G u)).prob (level k u) 0 ≤ 1/4 := by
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
    have hkernel := reader_kernel p x (state_level hk u) (Or.inl rfl) List.prefix_rfl halt
    rw [if_pos rfl] at hkernel
    have hb := predicted_bounds (prob_nonneg (x := x) (relayer G u) (level k u) _)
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
    (721/800 ≤ v → 3/4 ≤ relayProb x k u) ∧
    (v ≤ 563/800 → relayProb x k u ≤ 1/4) := by
  have hg := relay_gaps (p := p) (x := x) hk halt v hv
  let I := encoded p
  let i := relayer G u
  let h := level k u
  let a := u%2
  have ha : a ≤ 1 := by dsimp [a]; omega
  have hh := (post_dist (I := encoded p) (x := x) (i := i) (encoded_valid p) h).1 2
  have quot : (1 + (1/12500 : ℝ) + 1/40)/(128*(3215/100000-1/12500)) ≤ 1/4 := by norm_num
  constructor
  · intro hv'
    have hm : (3215/100000 : ℝ) ≤ (100/307)*(v-321/400) := by norm_num at hv' ⊢; linarith
    have hgap := (sub_le_sub_right (mul_le_mul_of_nonneg_left hm hh) _).trans hg.1
    have hp := force (I := encoded p) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 he hx h ha hr
      (by norm_num) (by norm_num) (by norm_num) hgap
    have hp' := hp.trans quot
    rw [other_prob i h ha] at hp'
    change 3/4 ≤ (x i).prob h (G.decodeAct i a)
    linarith only [hp']
  · intro hv'
    have hm : (3215/100000 : ℝ) ≤ (100/307)*(321/400-v) := by norm_num at hv' ⊢; linarith
    have hgap := (sub_le_sub_right (mul_le_mul_of_nonneg_left hm hh) _).trans hg.2
    have ha' : 1-a ≤ 1 := by omega
    have haa : 1-(1-a) = a := by omega
    have hgap' : I.posterior x i h 2 * (3215/100000 : ℝ) - I.posterior x i h 0 ≤
        I.Qstar x i h (G.decodeAct i (1-a)) - I.Qstar x i h (G.decodeAct i (1-(1-a))) := by
      rw [haa]
      exact hgap
    have hp := force (I := encoded p) (encoded_mp p) (encoded_valid p) (encoded_weights p).2.2.2 he hx h ha' hr
      (by norm_num) (by norm_num) (by norm_num) hgap'
    rw [haa] at hp
    exact hp.trans quot

theorem relay_chain_base {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k S : ℕ} (hk : 6 ≤ k) {b : Bool}
    (halt : ¬ (1 ≤ S ∧ kill p (decodedWord (k-6)) (S-1) = true))
    (stable : ∀ d ≥ S, kill p (decodedWord (k-6)) d = true ∧
      dead p (decodedWord (k-6) ++ [false]) d = b)
    (hr : Ratios (I := encoded p) x (relayer G S) (level k S) (1/12500) (1/40)) :
    if b then 3/4 ≤ relayProb x k S else relayProb x k S ≤ 1/4 := by
  have hv := terminal_band (p := p) (x := x) (k := k) (S := S) (b := b) hk stable (relayer G S)
  have hf := relay_force (p := p) (x := x) he hx hk halt hr _ hv
  cases b
  · exact hf.2 (by norm_num [terminalValue])
  · exact hf.1 (by norm_num [terminalValue])

theorem relay_chain_step {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k u : ℕ} (hk : 6 ≤ k) {b : Bool}
    (halt : ¬ (1 ≤ u ∧ kill p (decodedWord (k-6)) (u-1) = true))
    (next : ¬ (1 ≤ u+1 ∧ kill p (decodedWord (k-6)) (u+1-1) = true))
    (hr : Ratios (I := encoded p) x (relayer G u) (level k u) (1/12500) (1/40))
    (ih : if b then 3/4 ≤ relayProb x k (u+1) else relayProb x k (u+1) ≤ 1/4) :
    if b then 3/4 ≤ relayProb x k u else relayProb x k u ≤ 1/4 := by
  have roles : waiter G (u+1) = relayer G u := by
    apply Fin.ext
    rw [P4.RobustD1Relay.Proof.waiter_val MP, P4.RobustD1Relay.Proof.relayer_val MP]
    omega
  have hv : ValueBand (I := encoded p) x (relayer G u) (level k (u+1))
      (amplified (relayProb x k (u+1))) := by
    rw [← roles]
    exact (reader_band_gap (p := p) (x := x) hk next).1
  have hf := relay_force (p := p) (x := x) he hx hk halt hr _ hv
  cases b
  · apply hf.2; unfold amplified predicted signal; norm_num at ih ⊢; linarith
  · apply hf.1; unfold amplified predicted signal; norm_num at ih ⊢; linarith

theorem relay_chain {ε : ℚ} (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    {k S : ℕ} (hk : 6 ≤ k) {b : Bool}
    (hmin : ∀ d < S, kill p (decodedWord (k-6)) d = false)
    (stable : ∀ d ≥ S, kill p (decodedWord (k-6)) d = true ∧
      dead p (decodedWord (k-6) ++ [false]) d = b)
    (entry : ∀ i, Ratios (I := encoded p) x i (entrance k) (1/12500) (1/40)) :
    ∀ u ≤ S, if b then 3/4 ≤ relayProb x k u else relayProb x k u ≤ 1/4 := by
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
    if b then 3/4 ≤ relayProb x k u else relayProb x k u ≤ 1/4) ?_ ?_ hu
  · intro j hj ih
    have hj' : j ≤ S := Nat.le_of_succ_le hj
    exact relay_chain_step he hx hk (halt j hj') (halt (j+1) hj) (hRatios j hj' _) ih
  · exact relay_chain_base he hx hk (halt S le_rfl) stable (hRatios S le_rfl _)

theorem force_entrance {p : ℕ → ℕ} {x : Profile G} {ε : ℚ}
    (he : ε ≤ eTol) (hx : x ∈ (encoded p).Sol ε)
    (closed : ∀ s t : List Bool, s <+: t → t ∈ P4.MainHardness.Proof.tree p →
      s ∈ P4.MainHardness.Proof.tree p)
    {σ : List Bool} {b : Bool} (live : extendible p (σ ++ [b]))
    {m : ℕ} (hm : dead p (σ ++ [!b]) m = true) :
    if b then 3/4 ≤ (x 0).prob (entrance (encode σ+6)) 0
    else (x 0).prob (entrance (encode σ+6)) 0 ≤ 1/4 := by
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

theorem nextBit_forced {r : ℕ → ℕ} {x : Profile G}
    (hr : NamesProfile G r x) {s : List Bool} {b : Bool}
    (h : if b then 3/4 ≤ (x 0).prob (entrance (encode s+6)) 0
        else (x 0).prob (entrance (encode s+6)) 0 ≤ 1/4) :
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

end Aux_target

/-- A (hardness). There are two oracle codes, one encoder and one decoder for all inputs: the
encoder computes from every name of an infinite binary tree a name in `S_causal`, and the decoder
computes, from the tree name and ANY name of ANY profile in `Sol_{1/128}` (optimal at all
histories) of that instance, an infinite path through the tree. -/
theorem target : WKL ≤W SolProblem S_causal eTol := by
  obtain ⟨H, hH⟩ := Aux_target.realizes_encoder
  obtain ⟨K, hK⟩ := P4.RobustD0Relay.Proof.realizes_decoder
  refine ⟨H, K, fun p hp => ?_⟩
  obtain ⟨T, hT, hd⟩ := hp
  change T = P4.MainHardness.Proof.tree p at hT
  subst T
  refine ⟨Aux_target.encoder p, hH p, Aux_target.encoder_dom p,
    P4.CausalOneSampleSlice.sel_total _ (Aux_target.encoder_dom p), ?_⟩
  intro r hr
  change ∃ x ∈ (decodeInstance (Aux_target.encoder p)).Sol eTol,
    NamesProfile (decodeInstance (Aux_target.encoder p)).G r x at hr
  rw [Aux_target.decode_encoder] at hr
  obtain ⟨x, hx, hr⟩ := hr
  refine ⟨_, hK (pairStream p r), ?_⟩
  have hodd : P4.MainHardness.Proof.oddPart (pairStream p r) = r := by
    funext j
    simp [P4.MainHardness.Proof.oddPart, pairStream, show (2 * j + 1) / 2 = j by omega]
  unfold P4.RobustD0Relay.Proof.decoder
  rw [hodd]
  exact Aux_target.path_sol le_rfl hd hx hr
