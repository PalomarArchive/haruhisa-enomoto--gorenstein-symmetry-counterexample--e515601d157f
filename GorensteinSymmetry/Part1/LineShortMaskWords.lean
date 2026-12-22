module

public import GorensteinSymmetry.Part1.LineDiagonalWords
public import GorensteinSymmetry.Part1.LineMaskCommutations

/-! # The diagonal sum in the short-mask equation -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

abbrev ShortMaskCoord := (Fin 4 → Fin m₀) × (Fin 2 → Fin m₀)

private def shortMaskPosition (I : ShortInterval) (i : Fin 4) : Fin 26 :=
  ⟨2 * I.1.start.val + i.val, by have := I.1.hbound; have := I.2; omega⟩

private theorem shortLaw4PosVec_active (I : ShortInterval) (x : ShortMaskCoord) (i : Fin 4) :
    shortLaw4PosVec I x (shortMaskPosition I i) = x.1 i := by
  have h : 2 * I.1.start.val ≤ (shortMaskPosition I i).val ∧
    (shortMaskPosition I i).val < 2 * I.1.start.val + 4 := by
    dsimp only [shortMaskPosition]
    omega
  rw [shortLaw4PosVec, dite_eq_left h]
  exact congrArg x.1 (Fin.ext (by dsimp only [shortMaskPosition]; omega))

private theorem shortLaw4PosVec_aux1 (I : ShortInterval) (x : ShortMaskCoord) :
    shortLaw4PosVec I x auxPos1 = x.2 ⟨0, by decide⟩ := by
  have h : ¬ (2 * I.1.start.val ≤ auxPos1.val ∧ auxPos1.val < 2 * I.1.start.val + 4) := by
    have := I.1.hbound
    have := I.2
    change ¬ (2 * I.1.start.val ≤ 24 ∧ 24 < 2 * I.1.start.val + 4)
    omega
  rw [shortLaw4PosVec, dite_eq_right h, ite_eq_left rfl]

private theorem shortLaw4PosVec_aux2 (I : ShortInterval) (x : ShortMaskCoord) :
    shortLaw4PosVec I x auxPos2 = x.2 ⟨1, by decide⟩ := by
  have h : ¬ (2 * I.1.start.val ≤ auxPos2.val ∧ auxPos2.val < 2 * I.1.start.val + 4) := by
    have := I.1.hbound
    have := I.2
    change ¬ (2 * I.1.start.val ≤ 25 ∧ 25 < 2 * I.1.start.val + 4)
    omega
  rw [shortLaw4PosVec, dite_eq_right h, ite_eq_right auxPos1_ne_auxPos2.symm, ite_eq_left rfl]

private def shortMaskPositions (I : ShortInterval) : List (Fin 26) :=
  [shortMaskPosition I 0, shortMaskPosition I 1, shortMaskPosition I 2, shortMaskPosition I 3, auxPos1, auxPos2]

/-- A summand in the short-mask definition, in composition order. -/
def shortMaskLetters (I : ShortInterval) (x : ShortMaskCoord) : List (Tag m₀) :=
  diagonalWord (shortMaskPositions I) (shortLaw4PosVec I x)

@[simp] theorem length_shortMaskLetters (I : ShortInterval) (x : ShortMaskCoord) :
    (shortMaskLetters I x).length = 6 := length_diagonalWord _ _

private theorem shortMaskLetters_eq (I : ShortInterval) (x : ShortMaskCoord) :
    shortMaskLetters I x =
    [tagD (shortMaskPosition I 0) (x.1 0), tagD (shortMaskPosition I 1) (x.1 1),
     tagD (shortMaskPosition I 2) (x.1 2), tagD (shortMaskPosition I 3) (x.1 3),
     tagD auxPos1 (x.2 ⟨0, by decide⟩), tagD auxPos2 (x.2 ⟨1, by decide⟩)] := by
  simp only [shortMaskLetters, diagonalWord, shortMaskPositions, List.map_cons, List.map_nil,
    shortLaw4PosVec_active, shortLaw4PosVec_aux1, shortLaw4PosVec_aux2]

theorem shortLaw4Word_eq_word6 (I : ShortInterval) (x : ShortMaskCoord) :
    shortLaw4Word I x = word6 (shortMaskLetters I x) := by
  rw [shortMaskLetters_eq]
  rfl

private theorem shortLaw4Word_injective (I : ShortInterval) : Function.Injective (shortLaw4Word I) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have he (j : Fin 6) := congrFun h j
  have hx : x₁ = x₂ := by
    funext j
    fin_cases j
    · exact tagD_injective _ (he 5)
    · exact tagD_injective _ (he 4)
    · exact tagD_injective _ (he 3)
    · exact tagD_injective _ (he 2)
  have hy : y₁ = y₂ := by
    funext j
    fin_cases j
    · exact tagD_injective _ (he 1)
    · exact tagD_injective _ (he 0)
  exact Prod.ext hx hy

private theorem shortLaw4Word_ne (I : ShortInterval) (r : Fin b₀) (s : Bool) (x : ShortMaskCoord) :
    shortLaw4Word I x ≠ word6 [tagMaskZ ⟨I.1, Or.inl I.2⟩ r s] := by
  intro h
  exact tagD_ne_tagU auxPos2 (x.2 1) (congrFun h 0)

/-- Indices whose diagonal summands occur in the short-mask definition. -/
@[expose] def shortMaskCoords (I : ShortInterval) (r : Fin b₀) (s : Bool) : Finset ShortMaskCoord :=
  Finset.univ.filter fun x ↦ shortMask I r s (shortLaw4PosVec I x) = true

/-- The common short-mask tag and its defining long law. -/
abbrev shortMaskTag (I : ShortInterval) (r : Fin b₀) (s : Bool) : Tag m₀ :=
  tagMaskZ ⟨I.1, Or.inl I.2⟩ r s

abbrev shortMaskLawSlot (I : ShortInterval) (r : Fin b₀) (s : Bool) : LongLawSlot b₀ m₀ :=
  .inl (.inr (.shortMaskLaw4 I r s))

/-- The unpadded short-mask equation is the mask tag minus its diagonal sum. -/
theorem shortMaskLawPoly (I : ShortInterval) (r : Fin b₀) (s : Bool) :
    wordLawUnpad k (longLawWord (shortMaskLawSlot I r s)) =
      FreeWordAlg.word k [shortMaskTag I r s] -
        ∑ x ∈ shortMaskCoords I r s, FreeWordAlg.word k (shortMaskLetters I x) := by
  let e (w : Fin 6 → Tag m₀) : FreeWordAlg k := Finsupp.single (unpadWord w) 1
  let p (x : ShortMaskCoord) := shortMask I r s (shortLaw4PosVec I x)
  let L := WordLaw.subPred (word6 [shortMaskTag I r s]) p (shortLaw4Word I)
  change (∑ w, (L w).toField k • e w) = _
  rw [← WordLaw.eval_eq_smul (k := k) L e]
  dsimp only [L]
  rw [WordLaw.eval_subPred _ _ _ (shortLaw4Word_injective I) (shortLaw4Word_ne I r s)]
  have he (w : List (Tag m₀)) (hw : w.length ≤ 6) :
      e (word6 w) = FreeWordAlg.word k w := by
    dsimp only [e, word6]
    rw [unpadWord_padRightWord _ _ hw]
    rfl
  rw [he _ (by simp)]
  simp_rw [shortLaw4Word_eq_word6 I, fun x ↦ he (shortMaskLetters I x) (by simp)]
  rw [shortMaskCoords, Finset.sum_filter]

/-- Evaluating the diagonal sum on a representation gives the named mask. -/
theorem shortMask_evalSum (Z : ARep k) (I : ShortInterval) (r : Fin b₀) (s : Bool) :
    ∑ x ∈ shortMaskCoords I r s, evalTagList k Z.toCRep (shortMaskLetters I x) =
      Z.toCRep.evalCommonOp (substTagOp k (shortMaskTag I r s)) := by
  have h := substTagOp_satisfies_longStructLaw k (.inr (.shortMaskLaw4 I r s))
  change (WordLaw.subPred (word6 [shortMaskTag I r s])
    (fun x ↦ shortMask I r s (shortLaw4PosVec I x)) (shortLaw4Word I)).eval
      (evalWordMonoid (substTagOp k)) = 0 at h
  rw [WordLaw.eval_subPred _ _ _ (shortLaw4Word_injective I) (shortLaw4Word_ne I r s)] at h
  have he (w : List (Tag m₀)) (hw : w.length ≤ 6) :
      Z.toCRep.evalCommonOp (evalWordMonoid (substTagOp k) (word6 w)) = evalTagList k Z.toCRep w := by
    rw [word6, evalWordMonoid_padRight m₀_pos _ (substTagOp_tagU k) 6 _ hw]
    induction w with
    | nil => simp [evalTagList_nil]
    | cons a w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, evalTagList_cons]
      rw [ih (by simp only [List.length_cons] at hw; omega)]
  have heq := congrArg Z.toCRep.evalCommonOp (sub_eq_zero.mp h).symm
  rw [map_sum] at heq
  simp_rw [shortLaw4Word_eq_word6 I] at heq
  have hsum : (∑ x : ShortMaskCoord,
    Z.toCRep.evalCommonOp (if shortMask I r s (shortLaw4PosVec I x)
      then evalWordMonoid (substTagOp k) (word6 (shortMaskLetters I x)) else 0)) =
      ∑ x ∈ shortMaskCoords I r s, evalTagList k Z.toCRep (shortMaskLetters I x) := by
    rw [shortMaskCoords, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs
    · exact he _ (by simp)
    · exact map_zero _
  rwa [hsum, he _ (by simp), evalTagList_cons, evalTagList_nil, mul_one] at heq

/-- Short-mask terms commute with every named diagonal. -/
theorem HasVal.shortMaskLettersComm (I : ShortInterval) (x : ShortMaskCoord) (p : Fin 26) (a : Fin m₀) :
    HasVal k Φ (FreeWordAlg.word k ([tagD p a] ++ shortMaskLetters I x) -
      FreeWordAlg.word k (shortMaskLetters I x ++ [tagD p a])) 0 := by
  have h := HasVal.diagonalWordComm k (Φ := Φ) (shortMaskPositions I) (shortLaw4PosVec I x) p a [] [] (by simp [shortMaskPositions])
  simpa only [List.nil_append, List.append_nil, shortMaskLetters] using h

/-- Distinct indices give orthogonal short-mask terms, with short reductions
within the twelve-letter bound. -/
theorem HasVal.shortMaskLettersProduct (I : ShortInterval) (x y : ShortMaskCoord) :
    HasVal k Φ (FreeWordAlg.word k (shortMaskLetters I x ++ shortMaskLetters I y) -
      (if x = y then FreeWordAlg.word k (shortMaskLetters I x) else 0)) 0 := by
  have hc : (∀ p ∈ shortMaskPositions I, shortLaw4PosVec I x p = shortLaw4PosVec I y p) ↔ x = y := by
    constructor
    · intro h
      apply Prod.ext
      · funext i
        have hi : shortMaskPosition I i ∈ shortMaskPositions I := by
          fin_cases i <;> simp [shortMaskPositions]
        simpa only [shortLaw4PosVec_active] using h _ hi
      · funext i
        fin_cases i
        · simpa only [shortLaw4PosVec_aux1] using h auxPos1 (by simp [shortMaskPositions])
        · simpa only [shortLaw4PosVec_aux2] using h auxPos2 (by simp [shortMaskPositions])
    · rintro rfl
      exact fun _ _ ↦ rfl
  have h := HasVal.diagonalWordProduct k (Φ := Φ) (shortMaskPositions I) (shortLaw4PosVec I x)
    (shortLaw4PosVec I y) [] [] (by simp [shortMaskPositions])
  rwa [if_congr hc rfl rfl, List.nil_append, List.append_nil, List.append_nil] at h

end GorensteinSymmetry.Part1
