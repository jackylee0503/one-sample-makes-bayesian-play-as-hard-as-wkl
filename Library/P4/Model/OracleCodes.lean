import Library.P4.Targets


namespace P4.OracleCodes

/-!
# OracleCodes — the machine model is the class of computable prefix functionals

Two frozen targets of `Library/P4/Targets.lean`, unchanged — adequacy of oracle codes (S.15) and
finite use (S.22) — together with the converse of finite use: every computable function on finite
prefixes of the oracle is computed by an oracle code.  Contract §8.2 requires every realizer to be
an explicit effective transformation; the third conjunct is the bridge from Mathlib's `Computable`
to `OCode` that makes this feasible for the realizers of U, H, R, B and C.

`φ σ n = some v` means: "from the finite prefix `σ` of the oracle the answer at input `n` is `v`".
No monotonicity of `φ` is assumed; the conclusion is stated at every pair `(g, n)` at which the
defined values of `φ` along the prefixes of `g` agree.
-/

open P4

/-- The prefix of length `m` of a stream, as a list. -/
def prefixOf (g : ℕ → ℕ) (m : ℕ) : List ℕ := (List.range m).map g

/-- For every computable `φ : List ℕ → ℕ → Option ℕ` there is **one** oracle code `c` such that,
at every oracle `g` and input `n` where the defined values of `φ` on prefixes of `g` are
consistent, `c.eval g n` is defined exactly when some prefix gives a value, and it is that value.
-/
def PrefixRealizerStatement : Prop :=
  ∀ φ : List ℕ → ℕ → Option ℕ, Computable₂ φ →
    ∃ c : OCode, ∀ (g : ℕ → ℕ) (n : ℕ),
      (∀ m m' v v' : ℕ, φ (prefixOf g m) n = some v → φ (prefixOf g m') n = some v' → v = v') →
      ∀ v : ℕ, v ∈ c.eval g n ↔ ∃ m : ℕ, φ (prefixOf g m) n = some v

/-- S.15 ∧ S.22 (each exactly as frozen in `P4.Targets`) ∧ the prefix-realizer theorem. -/
def OCodeStatement : Prop :=
  SOracleCodeStatement ∧ SOracleFiniteUseStatement ∧ PrefixRealizerStatement

namespace Proof

def embed : Nat.Partrec.Code → OCode
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair f g => .pair (embed f) (embed g)
  | .comp f g => .comp (embed f) (embed g)
  | .prec f g => .prec (embed f) (embed g)
  | .rfind' f => .rfind' (embed f)

theorem eval_embed (g : ℕ → ℕ) (c : Nat.Partrec.Code) :
    (embed c).eval g = c.eval := by
  induction c <;> simp only [embed, OCode.eval, Nat.Partrec.Code.eval, *] <;> rfl

def substitute (oracleCode : Nat.Partrec.Code) : OCode → Nat.Partrec.Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => oracleCode
  | .pair f g => .pair (substitute oracleCode f) (substitute oracleCode g)
  | .comp f g => .comp (substitute oracleCode f) (substitute oracleCode g)
  | .prec f g => .prec (substitute oracleCode f) (substitute oracleCode g)
  | .rfind' f => .rfind' (substitute oracleCode f)

theorem eval_substitute (c : OCode) {g : ℕ → ℕ} {d : Nat.Partrec.Code}
    (hd : d.eval = fun n => Part.some (g n)) : (substitute d c).eval = c.eval g := by
  induction c <;> simp only [substitute, OCode.eval, Nat.Partrec.Code.eval, *] <;> rfl

theorem oracleCode : SOracleCodeStatement := by
  constructor
  · intro c g hg
    obtain ⟨d, hd⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
    exact Nat.Partrec.Code.exists_code.mpr ⟨substitute d c, eval_substitute c hd⟩
  · intro f hf
    obtain ⟨c, rfl⟩ := Nat.Partrec.Code.exists_code.mp hf
    exact ⟨embed c, fun g => eval_embed g c⟩

theorem totalCode {f : ℕ → ℕ} (hf : _root_.Computable f) :
    ∃ c : OCode, ∀ g n, c.eval g n = Part.some (f n) := by
  obtain ⟨c, hc⟩ := oracleCode.2 _ (Partrec.nat_iff.mp hf.partrec)
  exact ⟨c, fun g n => congrFun (hc g) n⟩

def AgreesBelow (g g' : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ m < b, g' m = g m

theorem AgreesBelow.mono {g g' : ℕ → ℕ} {a b : ℕ}
    (h : AgreesBelow g g' b) (hab : a ≤ b) : AgreesBelow g g' a :=
  fun m hm => h m (lt_of_lt_of_le hm hab)

theorem boundedAgreement {g : ℕ → ℕ} {P : ℕ → (ℕ → ℕ) → Prop} (k : ℕ)
    (h : ∀ j ≤ k, ∃ b, ∀ g', AgreesBelow g g' b → P j g') :
    ∃ b, ∀ g', AgreesBelow g g' b → ∀ j ≤ k, P j g' := by
  induction k with
  | zero =>
      obtain ⟨b, hb⟩ := h 0 le_rfl
      exact ⟨b, fun g' hg' j hj => Nat.le_zero.mp hj ▸ hb g' hg'⟩
  | succ k ih =>
      obtain ⟨b, hb⟩ := ih (fun j hj => h j (Nat.le_succ_of_le hj))
      obtain ⟨d, hd⟩ := h (k + 1) le_rfl
      refine ⟨max b d, fun g' hg' j hj => ?_⟩
      rcases lt_or_eq_of_le hj with hj | rfl
      · exact hb g' (hg'.mono (le_max_left _ _)) j (Nat.le_of_lt_succ hj)
      · exact hd g' (hg'.mono (le_max_right _ _))

theorem eval_comp (g : ℕ → ℕ) (f h : OCode) (n : ℕ) :
    (OCode.comp f h).eval g n = (h.eval g n).bind (fun a => f.eval g a) := rfl

theorem eval_pair (g : ℕ → ℕ) (f h : OCode) (n : ℕ) :
    (OCode.pair f h).eval g n =
      (f.eval g n).bind (fun a => (h.eval g n).map (Nat.pair a)) := by
  simp [OCode.eval, Seq.seq, ← Part.bind_some_eq_map, Part.bind_assoc, Part.bind_some]

theorem eval_prec_zero (g : ℕ → ℕ) (f h : OCode) (a : ℕ) :
    (.prec f h : OCode).eval g (Nat.pair a 0) = f.eval g a := by
  simp [OCode.eval, Nat.unpaired]

theorem eval_prec_succ (g : ℕ → ℕ) (f h : OCode) (a k : ℕ) :
    (.prec f h : OCode).eval g (Nat.pair a (k + 1)) =
      ((.prec f h : OCode).eval g (Nat.pair a k)).bind
        (fun v => h.eval g (Nat.pair a (Nat.pair k v))) := by
  simp [OCode.eval, Nat.unpaired]

theorem finiteUse : SOracleFiniteUseStatement := by
  intro c g n v hv
  change ∃ b, ∀ g', AgreesBelow g g' b → v ∈ c.eval g' n
  induction c generalizing n v with
  | zero | succ | left | right =>
      exact ⟨0, fun _ _ => hv⟩
  | oracle =>
      refine ⟨n + 1, fun g' hg' => ?_⟩
      simpa only [OCode.eval, hg' n (Nat.lt_succ_self n)] using hv
  | pair f h ihf ihh =>
      simp only [eval_pair, Part.mem_bind_iff, Part.mem_map_iff] at hv ⊢
      obtain ⟨a, ha, d, hd, rfl⟩ := hv
      obtain ⟨b, hb⟩ := ihf n a ha
      obtain ⟨e, he⟩ := ihh n d hd
      exact ⟨max b e, fun g' hg' =>
        ⟨a, hb g' (hg'.mono (le_max_left _ _)),
          d, he g' (hg'.mono (le_max_right _ _)), rfl⟩⟩
  | comp f h ihf ihh =>
      simp only [eval_comp, Part.mem_bind_iff] at hv ⊢
      obtain ⟨a, ha, hf⟩ := hv
      obtain ⟨b, hb⟩ := ihh n a ha
      obtain ⟨d, hd⟩ := ihf a v hf
      exact ⟨max b d, fun g' hg' =>
        ⟨a, hb g' (hg'.mono (le_max_left _ _)), hd g' (hg'.mono (le_max_right _ _))⟩⟩
  | prec f h ihf ihh =>
      have hn := Nat.pair_unpair n
      rw [← hn] at hv ⊢
      generalize n.unpair.1 = a at hv ⊢
      generalize n.unpair.2 = k at hv ⊢
      induction k generalizing v with
      | zero =>
          simp only [eval_prec_zero] at hv ⊢
          exact ihf a v hv
      | succ k ih =>
          simp only [eval_prec_succ, Part.mem_bind_iff] at hv ⊢
          obtain ⟨u, hu, hs⟩ := hv
          obtain ⟨b, hb⟩ := ih u hu
          obtain ⟨d, hd⟩ := ihh _ v hs
          exact ⟨max b d, fun g' hg' =>
            ⟨u, hb g' (hg'.mono (le_max_left _ _)), hd g' (hg'.mono (le_max_right _ _))⟩⟩
  | rfind' f ih =>
      let p (g' : ℕ → ℕ) (j : ℕ) : Part Bool :=
        (fun w : ℕ => decide (w = 0)) <$> f.eval g' (Nat.pair n.unpair.1 (j + n.unpair.2))
      change v ∈ (Nat.rfind (p g)).map (· + n.unpair.2) at hv
      obtain ⟨k, hk, rfl⟩ := (Part.mem_map_iff _).mp hv
      have transfer (j : ℕ) (w : Bool) (hw : w ∈ p g j) :
          ∃ b, ∀ g', AgreesBelow g g' b → w ∈ p g' j := by
        obtain ⟨u, hu, hwu⟩ := (Part.mem_map_iff _).mp hw
        obtain ⟨b, hb⟩ := ih _ u hu
        exact ⟨b, fun g' hg' => (Part.mem_map_iff _).mpr ⟨u, hb g' hg', hwu⟩⟩
      obtain ⟨b, hb⟩ := boundedAgreement (P := fun j g' => decide (j = k) ∈ p g' j) k
        (fun j hj => by
          apply transfer
          rcases lt_or_eq_of_le hj with hj | rfl
          · simpa [Nat.ne_of_lt hj] using Nat.rfind_min hk hj
          · simpa using Nat.rfind_spec hk)
      refine ⟨b, fun g' hg' => ?_⟩
      change k + n.unpair.2 ∈ (Nat.rfind (p g')).map (· + n.unpair.2)
      refine (Part.mem_map_iff _).mpr ⟨k, Nat.mem_rfind.mpr ⟨?_, ?_⟩, rfl⟩
      · simpa using hb g' hg' k le_rfl
      · intro j hj
        simpa [Nat.ne_of_lt hj] using hb g' hg' j hj.le

theorem eval_zero (g : ℕ → ℕ) (n : ℕ) :
    OCode.zero.eval g n = Part.some 0 := rfl

theorem eval_left (g : ℕ → ℕ) (n : ℕ) :
    OCode.left.eval g n = Part.some n.unpair.1 := rfl

theorem eval_right (g : ℕ → ℕ) (n : ℕ) :
    OCode.right.eval g n = Part.some n.unpair.2 := rfl

theorem eval_oracle (g : ℕ → ℕ) (n : ℕ) :
    OCode.oracle.eval g n = Part.some (g n) := rfl

theorem eval_rfind_zero (g : ℕ → ℕ) (f : OCode) (n : ℕ) :
    (OCode.rfind' f).eval g (Nat.pair n 0) =
      Nat.rfind (fun m => (fun w : ℕ => decide (w = 0)) <$> f.eval g (Nat.pair n m)) := by
  simp only [OCode.eval, Nat.unpaired, Nat.unpair_pair, Nat.add_zero]
  exact Part.map_id' (fun _ => rfl) _

def identity : OCode := .pair .left .right

@[simp] theorem eval_identity (g : ℕ → ℕ) (n : ℕ) :
    identity.eval g n = Part.some n := by
  simp [identity, eval_pair, OCode.eval, Part.bind_some, Part.map_some, Nat.pair_unpair]

theorem prefixCode :
    ∃ c : OCode, ∀ g m, c.eval g m = Part.some (Encodable.encode (prefixOf g m)) := by
  let appendEntry (w : ℕ) :=
    Encodable.encode (Denumerable.ofNat (List ℕ) w.unpair.1 ++ [w.unpair.2])
  have first : _root_.Computable (fun w : ℕ => w.unpair.1) :=
    Computable.fst.comp Computable.unpair
  have second : _root_.Computable (fun w : ℕ => w.unpair.2) :=
    Computable.snd.comp Computable.unpair
  have happend : _root_.Computable appendEntry :=
    Computable.encode.comp
      (Computable.list_concat.comp ((Computable.ofNat (List ℕ)).comp first) second)
  obtain ⟨appendCode, happendCode⟩ := totalCode happend
  let step : OCode := .comp appendCode (.pair (.comp .right .right) (.comp .oracle (.comp .left .right)))
  let loop : OCode := .prec .zero step
  refine ⟨.comp loop (.pair .zero identity), fun g m => ?_⟩
  simp only [eval_comp, eval_pair, eval_identity, eval_zero, Part.bind_some, Part.map_some]
  induction m with
  | zero =>
      rw [eval_prec_zero]
      rfl
  | succ m ih =>
      rw [eval_prec_succ, ih, Part.bind_some]
      simp only [step, eval_comp, eval_pair, eval_right, eval_left, eval_oracle, Nat.unpair_pair,
        Part.bind_some, Part.map_some]
      rw [happendCode]
      simp [appendEntry, Denumerable.ofNat_encode, prefixOf, List.range_succ]

theorem prefixRealizer : PrefixRealizerStatement := by
  intro φ hφ
  obtain ⟨pre, hpre⟩ := prefixCode
  let encodeResult (w : ℕ) :=
    Encodable.encode (φ (Denumerable.ofNat (List ℕ) w.unpair.1) w.unpair.2)
  have hencodeResult : _root_.Computable encodeResult :=
    Computable.encode.comp
      (hφ.comp ((Computable.ofNat (List ℕ)).comp (Computable.fst.comp Computable.unpair))
        (Computable.snd.comp Computable.unpair))
  obtain ⟨φCode, hφCode⟩ := totalCode hencodeResult
  let readPrefix : OCode := .comp φCode (.pair (.comp pre .right) .left)
  have hread (g : ℕ → ℕ) (n m : ℕ) :
      readPrefix.eval g (Nat.pair n m) =
        Part.some (Encodable.encode (φ (prefixOf g m) n)) := by
    simp [readPrefix, eval_comp, eval_pair, eval_left, eval_right, hpre, hφCode, encodeResult,
      Part.bind_some, Part.map_some, Denumerable.ofNat_encode]
  let test (w : ℕ) : ℕ := if w = 0 then 1 else 0
  have htest : _root_.Computable test :=
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const 1) (Primrec.const 0)).to_comp
  obtain ⟨testCode, htestCode⟩ := totalCode htest
  obtain ⟨predCode, hpredCode⟩ := totalCode Computable.pred
  let search : OCode := .comp (.rfind' (.comp testCode readPrefix)) (.pair identity .zero)
  refine ⟨.comp (.comp predCode readPrefix) (.pair identity search), ?_⟩
  intro g n consistent v
  let p (m : ℕ) : Part Bool := Part.some (φ (prefixOf g m) n).isSome
  have hsearch : search.eval g n = Nat.rfind p := by
    simp only [search, eval_comp, eval_pair, eval_identity, eval_zero, Part.bind_some,
      Part.map_some, eval_rfind_zero]
    congr 1
    funext m
    cases h : φ (prefixOf g m) n <;> simp [hread, h, htestCode, test, p, Part.bind_some,
      Part.map_some]
  have hresult : ∀ m, true ∈ p m ↔ ∃ w, φ (prefixOf g m) n = some w := by
    intro m
    cases h : φ (prefixOf g m) n <;> simp [p, h, Part.mem_some_iff]
  simp only [eval_comp, eval_pair, eval_identity, Part.bind_some, hsearch,
    Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨input, ⟨m, hm, rfl⟩, hv⟩
    obtain ⟨w, hw⟩ := (hresult m).mp (Nat.rfind_spec hm)
    have hvw : v = w := by
      simpa [hread, hw, Part.bind_some, hpredCode, Part.mem_some_iff] using hv
    exact ⟨m, hvw.symm ▸ hw⟩
  · rintro ⟨m, hm⟩
    have hdom : (Nat.rfind p).Dom :=
      Nat.rfind_dom.mpr ⟨m, (hresult m).mpr ⟨v, hm⟩, fun {_} _ => trivial⟩
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨w, hw⟩ := (hresult k).mp (Nat.rfind_spec hk)
    have hwv : w = v := consistent k m w v hw hm
    refine ⟨Nat.pair n k, ⟨k, hk, rfl⟩, ?_⟩
    simp [hread, hw, hpredCode, Part.mem_some_iff, hwv]

end Proof

theorem main_result : OCodeStatement :=
  ⟨Proof.oracleCode, Proof.finiteUse, Proof.prefixRealizer⟩

end P4.OracleCodes
