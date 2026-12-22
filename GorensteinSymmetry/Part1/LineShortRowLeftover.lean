module

public import GorensteinSymmetry.Part1.LineShortRowInputs

/-! # The row times a specialized short constant law

After the two constant step tests, the short-row comparison leaves the row at
the last vertex times the short constant law with every label projection
specialized at the label of the column. This combination has value zero: the
laws with label projections specialize to zero, and every other law keeps its
letters. -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)

set_option maxRecDepth 12000

local notation "W" => FreeWordAlg.word k

/-- What a constant step test leaves of one tag, at a fixed label. -/
@[expose] def labelSpec (L : Vertex) (y : Tag m₀) : Option (List (Tag m₀)) :=
  match decodeTag y with
  | none => none
  | some (.inl (.labelProj v)) => if v = L then some [] else none
  | some _ => some [y]

/-- A short word after its two letters pass through constant step tests. -/
@[expose] def rowSpec (R : Tag m₀) (L : Vertex) (w : Fin 2 → Tag m₀) : FreeWordAlg k :=
  (labelSpec L (w 1)).elim 0 (fun s₁ ↦ (labelSpec L (w 0)).elim 0 (fun s₀ ↦ W (R :: s₁ ++ s₀)))

theorem labelSpec_tagU (L : Vertex) : labelSpec L (tagU : Tag m₀) = some [tagU] := by
  have h : decodeTag (tagU : Tag m₀) = some (Sum.inl .u) := by
    rw [tagU, ← namedTagEmb_u, decodeTag_namedTagEmb]
  unfold labelSpec
  rw [h]

theorem labelSpec_tagLabelProj (L v : Vertex) :
    labelSpec L (tagLabelProj v : Tag m₀) = if v = L then some [] else none := by
  unfold labelSpec
  rw [tagLabelProj, decodeTag_namedTagEmb]

theorem labelSpec_of_notLabel (L : Vertex) {y : Tag m₀} (hy : notLabel y) :
    labelSpec L y = if isUnusedTag y then none else some [y] := by
  unfold labelSpec isUnusedTag
  split
  · next h => simp [h]
  · next v h =>
    exact absurd ((decodeTag_eq_some_iff.mp h).symm) (hy v ∘ fun e ↦ e.trans (by rw [tagLabelProj]))
  · rename_i hd
    simp [hd]

theorem word_cons_tagU (l r : List (Tag m₀)) : W (l ++ tagU :: r) = W (l ++ r) := by
  unfold FreeWordAlg.word
  rw [stripU_append, stripU_append, stripU_cons, ite_eq_left rfl]

theorem rowSpec_word2 (R : Tag m₀) (L : Vertex) (a b : Tag m₀) :
    rowSpec k R L (word2 a b) = (labelSpec L a).elim 0 (fun s₁ ↦ (labelSpec L b).elim 0 (fun s₀ ↦ W (R :: s₁ ++ s₀))) :=
  rfl

theorem rowSpec_word2_1 (R : Tag m₀) (L : Vertex) (a : Tag m₀) :
    rowSpec k R L (word2_1 a) = (labelSpec L a).elim 0 (fun s₁ ↦ W (R :: s₁)) := by
  change (labelSpec L a).elim 0 (fun s₁ ↦ (labelSpec L tagU).elim 0 (fun s₀ ↦ W (R :: s₁ ++ s₀))) = _
  rw [labelSpec_tagU]
  cases labelSpec L a with
  | none => rfl
  | some s₁ =>
    simp only [Option.elim]
    have := word_cons_tagU k (R :: s₁) []
    simpa using this

theorem eval_eq_sum_smul {len : ℕ} (L : WordLaw len m₀) (f : (Fin len → Tag m₀) → FreeWordAlg k) :
    ∑ w, (L w).toField k • f w = L.eval f := (WordLaw.eval_eq_smul (k := k) L f).symm

/-- Specializing a label law at one label leaves zero. -/
theorem labelLaw_rowSpec (R : Tag m₀) (L : Vertex) {s : ShortLawSlot b₀ m₀} (hl : isLabelLaw s = true) :
    ∑ w, (shortLawWord s w).toField k • rowSpec k R L w = 0 := by
  rw [eval_eq_sum_smul]
  rcases s with sM2 | (sLin | sC)
  · cases sM2 with
    | slide y =>
      simp only [shortLawWord, shortLawM2Word]
      by_cases hy : y = tagU
      · simp [hy, zeroWordLaw, WordLaw.eval, SignedCoeff.act]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), WordLaw.eval_sub (word2_ne_of_left hy),
          rowSpec_word2, rowSpec_word2, labelSpec_tagU, sub_eq_zero]
        cases labelSpec L y with
        | none => rfl
        | some s =>
          simp only [Option.elim]
          have h1 := word_cons_tagU k (R :: s) []
          have h2 := word_cons_tagU k [R] s
          simp only [List.cons_append, List.nil_append, List.append_nil] at h1 h2 ⊢
          rw [h1, h2]
    | labelProjComm v y =>
      simp only [shortLawWord, shortLawM2Word]
      by_cases hy : isUniformConstTag y = true
      · simp only [hy, ↓reduceIte]
        have hne : tagLabelProj v ≠ y := by
          intro heq; subst heq
          unfold isUniformConstTag tagLabelProj at hy
          rw [decodeTag_namedTagEmb] at hy
          simp [NamedTag.isUniformConst, NamedTagConst0.isUniformConst] at hy
        rw [WordLaw.eval_sub (word2_ne_of_left hne), rowSpec_word2, rowSpec_word2, labelSpec_tagLabelProj,
          sub_eq_zero]
        by_cases hv : v = L
        · cases labelSpec L y with
          | none => simp [hv]
          | some s => simp [hv]
        · cases labelSpec L y with
          | none => simp [hv]
          | some s => simp [hv]
      · simp [hy, zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | _ => simp [isLabelLaw] at hl
  · simp [isLabelLaw] at hl
  · cases sC with
    | labelProjMul v w =>
      simp only [shortLawWord, shortLawConstWord]
      by_cases hvw : v = w
      · simp only [hvw, ↓reduceIte]
        have hne : word2 (tagLabelProj w) (tagLabelProj w) ≠ word2_1 (tagLabelProj w) := by
          apply Ne.symm; apply word2_1_ne_word2_of_right
          rw [tagU, ← namedTagEmb_u, tagLabelProj]; intro h; exact absurd (namedTagEmb.injective h) (by simp)
        rw [WordLaw.eval_sub hne, rowSpec_word2, rowSpec_word2_1, labelSpec_tagLabelProj, sub_eq_zero]
        by_cases hw : w = L <;> simp [hw]
      · simp only [hvw, ↓reduceIte, WordLaw.eval_singlePos, rowSpec_word2, labelSpec_tagLabelProj]
        by_cases hv : v = L
        · have hw : ¬ w = L := fun h ↦ hvw (hv.trans h.symm)
          simp [hv, hw]
        · simp [hv]
    | labelProjSum =>
      simp only [shortLawWord, shortLawConstWord]
      have hinj : Function.Injective (fun v : Vertex ↦ word2_1 (tagLabelProj v)) :=
        fun _ _ h ↦ by have := namedTagEmb.injective (word2_1_injective h); cases this; rfl
      have hne : ∀ v : Vertex, word2_1 (tagLabelProj v) ≠ word2_1 tagU := fun v h ↦ by
        have h1 := word2_1_injective h
        rw [tagU, ← namedTagEmb_u, tagLabelProj] at h1
        exact absurd (namedTagEmb.injective h1) (by simp)
      rw [WordLaw.eval_subSum _ _ hinj hne]
      simp_rw [rowSpec_word2_1, labelSpec_tagU, labelSpec_tagLabelProj]
      rw [Finset.sum_eq_single L]
      · simp only [Option.elim, ite_true, sub_eq_zero]
        have := word_cons_tagU k [R] []
        simpa using this
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    | _ => simp [isLabelLaw] at hl

/-- An unused letter kills a word. -/
theorem HasVal.unusedLetter {y : Tag m₀} (hy : isUnusedTag y = true) (l r : List (Tag m₀))
    (hc : l.length + 2 + r.length ≤ 12) : HasVal k Φ (W (l ++ [y] ++ r)) 0 := by
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r (.inl (.unusedZero y)) hc
  simp only [shortLawWord, shortLawM2Word, hy, ↓reduceIte, word2_1_eq_pad] at h
  rw [wordLawUnpad_singlePos_pad k _ (by simp), FreeWordAlg.wrap_word] at h
  exact h

theorem wordLawUnpad_wrap_two (R : Tag m₀) (L : WordLaw 2 m₀) :
    FreeWordAlg.wrap k [R] (wordLawUnpad k L) [] = ∑ w, (L w).toField k • W [R, w 1, w 0] := by
  unfold wordLawUnpad
  rw [FreeWordAlg.wrap_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [FreeWordAlg.wrap_smul]
  congr 1
  have : (Finsupp.single (unpadWord w) 1 : FreeWordAlg k) = W (toCompList w) := rfl
  rw [this, FreeWordAlg.wrap_word]
  congr 1

/-- The row times a short constant law, specialized at one label, has value zero. -/
theorem HasVal.rowSpecShort (R : Tag m₀) (L : Vertex) {s : ShortLawSlot b₀ m₀} (hs : isShortConstLaw s = true) :
    HasVal k Φ (∑ w, (shortLawWord s w).toField k • rowSpec k R L w) 0 := by
  cases hl : isLabelLaw s
  · have hz := HasVal.ofShort (k := k) (Φ := Φ) [R] [] s (by simp)
    rw [wordLawUnpad_wrap_two] at hz
    have he : ZEq k Φ (∑ w, (shortLawWord s w).toField k • rowSpec k R L w)
        (∑ w, (shortLawWord s w).toField k • W [R, w 1, w 0]) := by
      apply ZEq.sum
      intro w _
      by_cases hw : shortLawWord s w = .zero
      · apply ZEq.of_eq
        simp [hw, SignedCoeff.toField]
      apply ZEq.smul
      have h1 := labelSpec_of_notLabel L (shortLawWord_notLabel_tags hs hl hw 1)
      have h0 := labelSpec_of_notLabel L (shortLawWord_notLabel_tags hs hl hw 0)
      unfold rowSpec
      rw [h1, h0]
      by_cases u1 : isUnusedTag (w 1) = true
      · simp only [u1, ↓reduceIte, Option.elim]
        have := HasVal.unusedLetter k Φ u1 [R] [w 0] (by simp)
        refine ZEq.symm ?_
        rw [ZEq, sub_zero]
        simpa using this
      by_cases u0 : isUnusedTag (w 0) = true
      · simp only [u0, u1, Bool.false_eq_true, ↓reduceIte, Option.elim]
        have := HasVal.unusedLetter k Φ u0 [R, w 1] [] (by simp)
        refine ZEq.symm ?_
        rw [ZEq, sub_zero]
        simpa using this
      simp only [u0, u1, Bool.false_eq_true, ↓reduceIte, Option.elim]
      exact ZEq.refl _
    have hz' : ZEq k Φ (∑ w, (shortLawWord s w).toField k • W [R, w 1, w 0]) 0 := by
      rw [ZEq, sub_zero]; exact hz
    have := ZEq.trans he hz'
    rwa [ZEq, sub_zero] at this
  · rw [labelLaw_rowSpec k R L hl]
    exact HasVal.zero

end GorensteinSymmetry.Part1
