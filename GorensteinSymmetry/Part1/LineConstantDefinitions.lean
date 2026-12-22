module

public import GorensteinSymmetry.Part1.LineStepEndpoints

/-! # Applying short constant definitions to commutator values -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- Unpadding preserves a definition by a finite sum when the displayed
words are distinct. -/
theorem wordLawUnpad_subSum_pad {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : List (Tag m₀)) (f : ι → List (Tag m₀)) (hw : w.length ≤ n) (hf : ∀ i, (f i).length ≤ n)
    (hinj : Function.Injective (fun i ↦ padRightWord m₀_pos n (f i)))
    (hne : ∀ i, padRightWord m₀_pos n (f i) ≠ padRightWord m₀_pos n w) :
    wordLawUnpad k (WordLaw.subSum (padRightWord m₀_pos n w) (fun i ↦ padRightWord m₀_pos n (f i))) =
      FreeWordAlg.word k w - ∑ i, FreeWordAlg.word k (f i) := by
  let L := WordLaw.subSum (padRightWord m₀_pos n w) (fun i ↦ padRightWord m₀_pos n (f i))
  let e (v : Fin n → Tag m₀) : FreeWordAlg k := Finsupp.single (unpadWord v) 1
  change (∑ v, (L v).toField k • e v) = _
  rw [← WordLaw.eval_eq_smul (k := k) L e]
  dsimp only [L]
  rw [WordLaw.eval_subSum _ _ hinj hne]
  have he (l : List (Tag m₀)) (hl : l.length ≤ n) : e (padRightWord m₀_pos n l) = FreeWordAlg.word k l := by
    dsimp only [e]
    rw [unpadWord_padRightWord _ _ hl]
    rfl
  rw [he w hw]
  simp_rw [fun i ↦ he (f i) (hf i)]

/-- A commutation of two tags with value zero in every fitting context. -/
@[expose] def CommutesWithZeroValue (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep) (t b : Tag m₀) : Prop :=
  ∀ l r : List (Tag m₀), l.length + 6 + r.length ≤ 12 →
    HasVal k Φ (FreeWordAlg.word k (l ++ [t, b] ++ r) - FreeWordAlg.word k (l ++ [b, t] ++ r)) 0

/-- Commuting a letter through a word of individually commuting letters
has value zero within the stated context bound. -/
theorem HasVal.commuteWordZero (t : Tag m₀) (w l r : List (Tag m₀))
    (h : ∀ b ∈ w, CommutesWithZeroValue k Φ t b)
    (hc : l.length + w.length + 5 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [t] ++ w ++ r) - FreeWordAlg.word k (l ++ w ++ [t] ++ r)) 0 := by
  induction w generalizing l with
  | nil =>
    simp only [List.append_assoc, List.nil_append, List.singleton_append, sub_self]
    exact HasVal.zero (k := k)
  | cons a w ih =>
    have h₁ := h a List.mem_cons_self l (w ++ r) (by
      simp only [List.length_append]
      simp only [List.length_cons] at hc
      omega)
    have h₂ := ih (l ++ [a]) (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)) (by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hc
      omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ ⊢
    simpa only [add_zero] using h₁.trans h₂

/-- A short definition of a named constant transfers the commutation of
its defining polynomial to the constant itself. -/
theorem HasVal.commuteShortDefinitionZero (t b : Tag m₀) (s : ShortLawSlot b₀ m₀) (D : FreeWordAlg k)
    (hD : wordLawUnpad k (shortLawWord s) = FreeWordAlg.word k [b] - D)
    (h : HasVal k Φ (FreeWordAlg.wrap k [t] D [] - FreeWordAlg.wrap k [] D [t]) 0) :
    HasVal k Φ (FreeWordAlg.word k [t, b] - FreeWordAlg.word k [b, t]) 0 := by
  have h₁ := HasVal.ofShort (k := k) (Φ := Φ) [t] [] s (by simp)
  have h₂ := HasVal.ofShort (k := k) (Φ := Φ) [] [t] s (by simp)
  simp only [hD, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, List.cons_append, List.nil_append, List.append_nil] at h₁ h₂
  have h₃ := h₂.neg
  simp only [neg_sub, neg_zero] at h₃
  simpa only [add_zero] using (h₁.trans h).trans h₃

/-- A finite linear combination of words commutes with zero value whenever
every constituent word does. -/
theorem HasVal.commuteSumZero {ι : Type*} (t : Tag m₀) (s : Finset ι) (D : ι → FreeWordAlg k)
    (h : ∀ i ∈ s, HasVal k Φ ((FreeWordAlg.wrap k [t] (D i) []) - (FreeWordAlg.wrap k [] (D i) [t])) 0) :
    HasVal k Φ (FreeWordAlg.wrap k [t] (∑ i ∈ s, D i) [] - FreeWordAlg.wrap k [] (∑ i ∈ s, D i) [t]) 0 := by
  rw [FreeWordAlg.wrap_sum, FreeWordAlg.wrap_sum, ← Finset.sum_sub_distrib]
  have h' := HasVal.sum s (fun i ↦ FreeWordAlg.wrap k [t] (D i) [] - FreeWordAlg.wrap k [] (D i) [t])
    (fun _ ↦ (0 : HomOp k X.X Y.X)) h
  simpa only [Finset.sum_const_zero] using h'

/-- If the displayed long commutator has a zero-value reduction, it can
be used with zero value in every fitting context. -/
theorem CommutesWithZeroValue.of_long (hΦ : IsPreLineClean k X Y Φ) (t b : Tag m₀)
    (s : LongLawSlot b₀ m₀)
    (hs : wordLawUnpad k (longLawWord s) = FreeWordAlg.word k [t, b] - FreeWordAlg.word k [b, t])
    (h : HasVal k Φ (FreeWordAlg.word k [t, b] - FreeWordAlg.word k [b, t]) 0) :
    longOp k Φ s = 0 ∧ CommutesWithZeroValue k Φ t b := by
  have hc := HasVal.ofLong (k := k) (Φ := Φ) [] [] s (by simp)
  simp only [hs, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, List.nil_append, List.append_nil,
    evalTagList_nil, HomOp.rmul_one, HomOp.one_lmul] at hc
  have hzero := hc.eq_of_same_poly hΦ h
  refine ⟨hzero, fun l r hl ↦ ?_⟩
  have h' := HasVal.ofLong_zero (k := k) (Φ := Φ) l r s hl hzero
  rw [hs, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h'
  exact h'

/-- A normalized named unit commutation can be used in any fitting context. -/
theorem CommutesWithZeroValue.positionUnit
    (hz : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0)
    (t : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (u : PosUnitKind m₀) (hp : positionCommActive t p) :
    CommutesWithZeroValue k Φ (positionCommTag t) (tagPosUnit p u) := by
  intro l r hc
  have h := HasVal.positionComm k Φ t p u hp l r hc
  rw [hz, HomOp.zero_rmul, HomOp.lmul_zero] at h
  exact h

/-- A shift of a zero long commutator uses the same relation with two outside words. -/
theorem CommutesWithZeroValue.of_value_zero (t b : Tag m₀) (s : LongLawSlot b₀ m₀)
    (hs : wordLawUnpad k (longLawWord s) = FreeWordAlg.word k [t, b] - FreeWordAlg.word k [b, t])
    (h : longOp k Φ s = 0) : CommutesWithZeroValue k Φ t b := by
  intro l r hl
  have h' := HasVal.ofLong_zero (k := k) (Φ := Φ) l r s hl h
  rw [hs, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h'
  exact h'

/-- Read a two-letter short definition as an equation in the unpadded word space. -/
theorem wordLawUnpad_binaryDefinition (s : ShortLawSlot b₀ m₀) (b a c : Tag m₀) (hc : c ≠ tagU)
    (hs : shortLawWord s = WordLaw.sub (word2_1 b) (word2 a c)) :
    wordLawUnpad k (shortLawWord s) = FreeWordAlg.word k [b] - FreeWordAlg.word k [a, c] := by
  have hne := word2_1_ne_word2_of_right (a := b) (c := a) hc.symm
  rw [word2_1_eq_pad, word2_eq_pad] at hne
  rw [hs, word2_1_eq_pad, word2_eq_pad]
  exact wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne

/-- A short word definition transfers known factor commutations to a new
long commutator relation without changing the bound of the new relation. -/
theorem CommutesWithZeroValue.of_shortWord (hΦ : IsPreLineClean k X Y Φ) (t b : Tag m₀)
    (s : LongLawSlot b₀ m₀) (d : ShortLawSlot b₀ m₀) (w : List (Tag m₀)) (hw : w.length ≤ 7)
    (hs : wordLawUnpad k (longLawWord s) = FreeWordAlg.word k [t, b] - FreeWordAlg.word k [b, t])
    (hd : wordLawUnpad k (shortLawWord d) = FreeWordAlg.word k [b] - FreeWordAlg.word k w)
    (hc : ∀ a ∈ w, CommutesWithZeroValue k Φ t a) :
    longOp k Φ s = 0 ∧ CommutesWithZeroValue k Φ t b := by
  apply CommutesWithZeroValue.of_long k hΦ t b s hs
  apply HasVal.commuteShortDefinitionZero k t b d (FreeWordAlg.word k w) hd
  rw [FreeWordAlg.wrap_word, FreeWordAlg.wrap_word]
  simpa only [List.nil_append, List.append_nil, List.append_assoc] using
    HasVal.commuteWordZero k t w [] [] hc (by simp; omega)

/-- The commutator relation in a bounded context, with its outside operators
acting on the common value. -/
theorem HasVal.longComm (t b : Tag m₀) (s : LongLawSlot b₀ m₀)
    (hs : wordLawUnpad k (longLawWord s) = FreeWordAlg.word k [t, b] - FreeWordAlg.word k [b, t])
    (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [t, b] ++ r) - FreeWordAlg.word k (l ++ [b, t] ++ r))
      (HomOp.lmul (evalTagList k Y.toCRep l) (HomOp.rmul (longOp k Φ s) (evalTagList k X.toCRep r))) := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) l r s hc
  rw [hs, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

/-- Commuting a letter through the idempotence of a constant gives the
Leibniz equation for the long commutator value. -/
theorem longCommValue_idem (hΦ : IsPreLineClean k X Y Φ) (t b : Tag m₀) (s : LongLawSlot b₀ m₀)
    (hs : wordLawUnpad k (longLawWord s) = FreeWordAlg.word k [t, b] - FreeWordAlg.word k [b, t])
    (hb : ∀ l r : List (Tag m₀), l.length + 6 + r.length ≤ 12 →
      HasVal k Φ (FreeWordAlg.word k (l ++ [b, b] ++ r) - FreeWordAlg.word k (l ++ [b] ++ r)) 0) :
    longOp k Φ s =
      HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k b)) (longOp k Φ s) +
      HomOp.rmul (longOp k Φ s) (X.toCRep.evalCommonOp (substTagOp k b)) := by
  let W := FreeWordAlg.word k
  let e := X.toCRep.evalCommonOp (substTagOp k b)
  let f := Y.toCRep.evalCommonOp (substTagOp k b)
  let d := longOp k Φ s
  have h₁ : HasVal k Φ (W [t, b, b] - W [b, t, b]) (HomOp.rmul d e) := by
    simpa only [List.nil_append, List.cons_append, evalTagList_nil, evalTagList_cons, mul_one, HomOp.one_lmul] using
      HasVal.longComm k (Φ := Φ) t b s hs [] [b] (by simp)
  have h₂ : HasVal k Φ (W [b, t, b] - W [b, b, t]) (HomOp.lmul f d) := by
    simpa only [List.append_nil, List.cons_append, List.nil_append, evalTagList_nil, evalTagList_cons, mul_one, HomOp.rmul_one] using
      HasVal.longComm k (Φ := Φ) t b s hs [b] [] (by simp)
  have h₃ : HasVal k Φ (W [t, b, b] - W [t, b]) 0 := by
    simpa only [List.cons_append, List.nil_append, List.append_nil] using hb [t] [] (by simp)
  have h₄ : HasVal k Φ (W [b, t] - W [b, b, t]) 0 := by
    simpa only [List.nil_append, List.cons_append, neg_sub, neg_zero] using (hb [] [t] (by simp)).neg
  have h₅ : HasVal k Φ (W [t, b] - W [b, t]) d := by
    simpa only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one] using
      HasVal.longComm k (Φ := Φ) t b s hs [] [] (by simp)
  have h := ((h₃.trans h₅).trans h₄).eq_of_same_poly hΦ (h₁.trans h₂)
  simpa only [zero_add, add_zero, add_comm] using h

/-- If the constant and variable both commute with a third letter with
zero value, the long commutator value intertwines that third letter. -/
theorem longCommValue_intertwines (hΦ : IsPreLineClean k X Y Φ) (t b c : Tag m₀) (s : LongLawSlot b₀ m₀)
    (hs : wordLawUnpad k (longLawWord s) = FreeWordAlg.word k [t, b] - FreeWordAlg.word k [b, t])
    (ht : CommutesWithZeroValue k Φ t c) (hb : CommutesWithZeroValue k Φ b c) :
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k c)) (longOp k Φ s) =
      HomOp.rmul (longOp k Φ s) (X.toCRep.evalCommonOp (substTagOp k c)) := by
  let W := FreeWordAlg.word k
  let e := X.toCRep.evalCommonOp (substTagOp k c)
  let f := Y.toCRep.evalCommonOp (substTagOp k c)
  let d := longOp k Φ s
  have h₁ : HasVal k Φ (W [t, b, c] - W [b, t, c]) (HomOp.rmul d e) := by
    simpa only [List.nil_append, List.cons_append, evalTagList_nil, evalTagList_cons, mul_one, HomOp.one_lmul] using
      HasVal.longComm k (Φ := Φ) t b s hs [] [c] (by simp)
  have h₂ : HasVal k Φ (W [c, t, b] - W [c, b, t]) (HomOp.lmul f d) := by
    simpa only [List.append_nil, List.cons_append, List.nil_append, evalTagList_nil, evalTagList_cons, mul_one, HomOp.rmul_one] using
      HasVal.longComm k (Φ := Φ) t b s hs [c] [] (by simp)
  have h₃ : HasVal k Φ (W [t, b, c] - W [t, c, b]) 0 := by
    simpa only [List.cons_append, List.nil_append, List.append_nil] using hb [t] [] (by simp)
  have h₄ : HasVal k Φ (W [t, c, b] - W [c, t, b]) 0 := by
    simpa only [List.cons_append, List.nil_append] using ht [] [b] (by simp)
  have h₅ : HasVal k Φ (W [b, t, c] - W [b, c, t]) 0 := by
    simpa only [List.cons_append, List.nil_append, List.append_nil] using ht [b] [] (by simp)
  have h₆ : HasVal k Φ (W [b, c, t] - W [c, b, t]) 0 := by
    simpa only [List.cons_append, List.nil_append] using hb [] [t] (by simp)
  have h₇ : HasVal k Φ (W [c, b, t] - W [b, t, c]) 0 := by
    simpa only [add_zero, neg_sub, neg_zero] using (h₅.trans h₆).neg
  have h := ((((h₃.trans h₄).trans h₂).trans h₇)).eq_of_same_poly hΦ h₁
  simpa only [add_zero, zero_add] using h

/-- Moving a variable through a two-letter product evaluates the two
commutator values by the product rule. -/
theorem HasVal.longCommProduct (t a b : Tag m₀) (sA sB : LongLawSlot b₀ m₀)
    (hA : wordLawUnpad k (longLawWord sA) = FreeWordAlg.word k [t, a] - FreeWordAlg.word k [a, t])
    (hB : wordLawUnpad k (longLawWord sB) = FreeWordAlg.word k [t, b] - FreeWordAlg.word k [b, t]) :
    HasVal k Φ (FreeWordAlg.word k [t, a, b] - FreeWordAlg.word k [a, b, t])
      (HomOp.rmul (longOp k Φ sA) (X.toCRep.evalCommonOp (substTagOp k b)) +
       HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k a)) (longOp k Φ sB)) := by
  let W := FreeWordAlg.word k
  have h₁ : HasVal k Φ (W [t, a, b] - W [a, t, b])
      (HomOp.rmul (longOp k Φ sA) (X.toCRep.evalCommonOp (substTagOp k b))) := by
    simpa only [List.nil_append, List.cons_append, evalTagList_nil, evalTagList_cons, mul_one, HomOp.one_lmul] using
      HasVal.longComm k (Φ := Φ) t a sA hA [] [b] (by simp)
  have h₂ : HasVal k Φ (W [a, t, b] - W [a, b, t])
      (HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k a)) (longOp k Φ sB)) := by
    simpa only [List.append_nil, List.cons_append, List.nil_append, evalTagList_nil, evalTagList_cons, mul_one, HomOp.rmul_one] using
      HasVal.longComm k (Φ := Φ) t b sB hB [a] [] (by simp)
  exact h₁.trans h₂

/-- The commutator value of a binary definition is the product rule on its
two factors, even when their commutator values are nonzero. -/
theorem longCommValue_of_binaryDefinition (hΦ : IsPreLineClean k X Y Φ) (t a b c : Tag m₀)
    (sA sB sC : LongLawSlot b₀ m₀) (d : ShortLawSlot b₀ m₀)
    (hA : wordLawUnpad k (longLawWord sA) = FreeWordAlg.word k [t, a] - FreeWordAlg.word k [a, t])
    (hB : wordLawUnpad k (longLawWord sB) = FreeWordAlg.word k [t, b] - FreeWordAlg.word k [b, t])
    (hC : wordLawUnpad k (longLawWord sC) = FreeWordAlg.word k [t, c] - FreeWordAlg.word k [c, t])
    (hd : wordLawUnpad k (shortLawWord d) = FreeWordAlg.word k [c] - FreeWordAlg.word k [a, b]) :
    longOp k Φ sC = HomOp.rmul (longOp k Φ sA) (X.toCRep.evalCommonOp (substTagOp k b)) +
        HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k a)) (longOp k Φ sB) := by
  have h₁ := HasVal.ofShort (k := k) (Φ := Φ) [t] [] d (by simp)
  have h₂ := HasVal.ofShort (k := k) (Φ := Φ) [] [t] d (by simp)
  simp only [hd, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, List.cons_append, List.nil_append, List.append_nil] at h₁ h₂
  have h₃ := h₂.neg
  simp only [neg_sub, neg_zero] at h₃
  have h₄ := HasVal.longCommProduct k (Φ := Φ) t a b sA sB hA hB
  have h₅ := HasVal.longComm k (Φ := Φ) t c sC hC [] [] (by simp)
  simp only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.one_lmul, HomOp.rmul_one] at h₅
  have h := h₅.eq_of_same_poly hΦ ((h₁.trans h₄).trans h₃)
  simpa only [add_zero, zero_add] using h

end GorensteinSymmetry.Part1
