module

public import GorensteinSymmetry.Part1.LineExtraStepTestWords

/-! # The polynomials of the constant step-action tests -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- A constant tag tested on a common incoming column at one step. -/
structure ConstantStepTest where
  step : Fin 12
  base : InFamBase
  tag : { t : Tag m₀ // isConstTag t = true }

abbrev ConstantStepTest.testSlot (t : ConstantStepTest) : LongTestSlot b₀ m₀ := .inl (t.step, t.base, t.tag.1)

abbrev ConstantStepTest.slot (t : ConstantStepTest) : LongLawSlot b₀ m₀ := .inr t.testSlot

@[expose] def ConstantStepTest.left (t : ConstantStepTest) : List (Tag m₀) :=
  [tagF (slotPos1 t.step) t.tag.1.1, tagF (slotPos2 t.step) t.tag.1.2,
    tagStep (.singleton t.step), tagRow ⟨t.base, t.step.castSucc⟩]

@[expose] def ConstantStepTest.right (t : ConstantStepTest) : Option (List (Tag m₀)) :=
  match decodeTag t.tag.1 with
  | none => none
  | some (.inl (.labelProj v)) =>
      if v = t.base.label then some [tagRow ⟨t.base, t.step.succ⟩] else none
  | some _ => some [tagRow ⟨t.base, t.step.succ⟩, t.tag.1]

theorem ConstantStepTest.right_shape (t : ConstantStepTest) (l : List (Tag m₀)) (h : t.right = some l) :
    l = [tagRow ⟨t.base, t.step.succ⟩] ∨ l = [tagRow ⟨t.base, t.step.succ⟩, t.tag.1] := by
  unfold ConstantStepTest.right at h
  split at h
  · cases h
  · split at h
    · exact Or.inl (Option.some.inj h).symm
    · cases h
  · exact Or.inr (Option.some.inj h).symm

private theorem constantStepWord_table (t : ConstantStepTest) :
    longLawWord t.slot =
      match t.right with
      | none => WordLaw.singlePos (word6 t.left)
      | some rhs => WordLaw.sub (word6 t.left) (word6 rhs) := by
  cases hd : decodeTag t.tag.1 with
  | none => simp only [longLawWord, longTestLawWord, ConstantStepTest.left, ConstantStepTest.right, ite_eq_left t.tag.2, hd]
  | some n =>
    rcases n with c | c
    · cases c <;> simp only [longLawWord, longTestLawWord, ConstantStepTest.left, ConstantStepTest.right,
        ite_eq_left t.tag.2, hd]
      case labelProj v => split_ifs <;> rfl
    · simp only [longLawWord, longTestLawWord, ConstantStepTest.left, ConstantStepTest.right, ite_eq_left t.tag.2, hd]

/-- The unpadded constant-action test is the extractor times step times row
minus its indicated specialization. -/
theorem constantStepWordPoly (t : ConstantStepTest) :
    wordLawUnpad k (longLawWord t.slot) =
      FreeWordAlg.word k t.left - t.right.elim 0 (FreeWordAlg.word k) := by
  rw [constantStepWord_table]
  cases h : t.right with
  | none =>
    simp only [Option.elim, sub_zero]
    exact wordLawUnpad_singlePos_pad k _ (by simp [ConstantStepTest.left])
  | some rhs =>
    have hh := t.right_shape rhs h
    simp only [Option.elim]
    have hright : rhs.length ≤ 6 := by
      rcases hh with rfl | rfl <;> simp
    apply wordLawUnpad_sub_pad k _ _ (by simp [ConstantStepTest.left]) hright
    intro he
    have he' := congrFun he (5 : Fin 6)
    rcases hh with rfl | rfl <;>
      change tagF (slotPos1 t.step) t.tag.1.1 = tagRow ⟨t.base, t.step.succ⟩ at he'
    all_goals
      have hc := isConstTag_tagF (slotPos1 t.step) t.tag.1.1
      rw [he', tagRow, isConstTag_namedTagEmb] at hc
      exact Bool.noConfusion hc

/-- The constant-action test transports its value through any fitting
outside words. -/
theorem HasVal.constantStepTest (t : ConstantStepTest) (l r : List (Tag m₀))
    (hc : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ t.left ++ r) -
      t.right.elim 0 (fun w ↦ FreeWordAlg.word k (l ++ w ++ r)))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (longOp k Φ t.slot) (evalTagList k X.toCRep r))) := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) l r t.slot hc
  rw [constantStepWordPoly, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word] at h
  cases hr : t.right <;>
    simpa only [hr, Option.elim, FreeWordAlg.wrap_zero, FreeWordAlg.wrap_word] using h

end GorensteinSymmetry.Part1
