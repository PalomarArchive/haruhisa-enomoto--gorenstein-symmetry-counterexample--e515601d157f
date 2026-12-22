module

public import GorensteinSymmetry.Part1.LineKScalarTests

/-! # Absorption by the supports of row and column letters -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

private theorem tagLabelProj_ne_proj (v : Vertex) (P : ProjTag) : tagLabelProj v ≠ tagProj P := by
  intro h
  cases namedTagEmb.injective h

/-- Multiplying the left support word by a selected factor absorbs that
factor on the supported letter as well. -/
theorem HasVal.supportAbsorbLeftFactor (t b : Tag m₀) (P Q : LineSupportProj)
    (h : ∀ l r : List (Tag m₀), l.length + 6 + r.length ≤ 12 →
      HasVal k Φ (FreeWordAlg.word k (l ++ [t] ++ r) -
        FreeWordAlg.word k (l ++ P.tags ++ [t] ++ Q.tags ++ r)) 0)
    (hP : ∀ l r : List (Tag m₀), l.length + P.tags.length + 1 + r.length ≤ 12 →
      HasVal k Φ (FreeWordAlg.word k (l ++ [b] ++ P.tags ++ r) - FreeWordAlg.word k (l ++ P.tags ++ r)) 0)
    (l r : List (Tag m₀)) (hc : l.length + 7 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [b, t] ++ r) - FreeWordAlg.word k (l ++ [t] ++ r)) 0 := by
  have hp : P.tags.length ≤ 2 := by
    cases P <;> simp [LineSupportProj.tags]
  have hq : Q.tags.length ≤ 2 := by
    cases Q <;> simp [LineSupportProj.tags]
  have h₁ := h (l ++ [b]) r (by
    simp only [List.length_append, List.length_singleton]
    omega)
  have h₂ := hP l ([t] ++ Q.tags ++ r) (by
    simp only [List.length_append, List.length_singleton]
    omega)
  have h₃ := (h l r (by omega)).neg
  simp only [List.append_assoc, List.cons_append, List.nil_append, neg_sub, neg_zero] at h₁ h₂ h₃ ⊢
  simpa only [add_zero] using (h₁.trans h₂).trans h₃

private theorem HasVal.labelMulProjLabel (v : Vertex) (P : ProjTag) (l r : List (Tag m₀))
    (hc : l.length + 3 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagLabelProj v, tagProj P, tagLabelProj v] ++ r) -
      FreeWordAlg.word k (l ++ [tagProj P, tagLabelProj v] ++ r)) 0 := by
  have h₁ := HasVal.labelCommUniformConst k Φ v (tagProj P) (isUniformConstTag_tagProj P) (tagLabelProj_ne_proj v P)
    l (tagLabelProj v :: r) (by simp; omega)
  have h₂ := HasVal.labelProjIdem k Φ v (l ++ [tagProj P]) r (by simp; omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ ⊢
  simpa only [add_zero] using h₁.trans h₂

private theorem HasVal.labelProjMulLabel (v : Vertex) (P : ProjTag) (l r : List (Tag m₀))
    (hc : l.length + 3 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagLabelProj v, tagProj P, tagLabelProj v] ++ r) -
      FreeWordAlg.word k (l ++ [tagLabelProj v, tagProj P] ++ r)) 0 := by
  have h₁ := (HasVal.labelCommUniformConst k Φ v (tagProj P) (isUniformConstTag_tagProj P)
    (tagLabelProj_ne_proj v P) (l ++ [tagLabelProj v]) r (by simp; omega)).neg
  have h₂ := HasVal.labelProjIdem k Φ v l (tagProj P :: r) (by simp; omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append, neg_sub, neg_zero] at h₁ h₂ ⊢
  simpa only [add_zero] using h₁.trans h₂

/-- A row letter is supported at its target label. -/
theorem HasVal.rowLabelLeft (hΦ : IsStructuralClean k X Y Φ) (f : InFamIdx) (l r : List (Tag m₀))
    (hc : l.length + 7 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagLabelProj (.line f.a), tagRow f] ++ r) -
      FreeWordAlg.word k (l ++ [tagRow f] ++ r)) 0 := by
  let S := LineSupportLaw.row f
  exact HasVal.supportAbsorbLeftFactor k S.tag (tagLabelProj (.line f.a)) S.left S.right
    (HasVal.lineSupportZero k S (hΦ.long_zero k _))
    (fun l r h ↦ by
      simp only [S, LineSupportLaw.left, LineSupportProj.tags, List.length_cons, List.length_nil] at h
      simpa only [S, LineSupportLaw.left, LineSupportProj.tags, List.append_assoc, List.cons_append,
        List.nil_append] using HasVal.labelMulProjLabel k (Φ := Φ) (.line f.a) .star l r (by omega)) l r hc

/-- The image of a row letter is supported at the first position vector. -/
theorem HasVal.rowProjLeft (hΦ : IsStructuralClean k X Y Φ) (f : InFamIdx) (l r : List (Tag m₀))
    (hc : l.length + 7 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagProj .star, tagRow f] ++ r) -
      FreeWordAlg.word k (l ++ [tagRow f] ++ r)) 0 := by
  let S := LineSupportLaw.row f
  apply HasVal.supportAbsorbLeftFactor k S.tag (tagProj .star) S.left S.right
    (HasVal.lineSupportZero k S (hΦ.long_zero k _)) _ l r hc
  intro l r h
  simp only [S, LineSupportLaw.left, LineSupportProj.tags, List.length_cons, List.length_nil] at h ⊢
  have h' := HasVal.projIdem k Φ (.inr .star) l (tagLabelProj (.line f.a) :: r) (by simp; omega)
  simpa only [tagAllProj, List.append_assoc, List.cons_append, List.nil_append] using h'

/-- A row letter is supported at its source label. -/
theorem HasVal.rowLabelRight (hΦ : IsStructuralClean k X Y Φ) (f : InFamIdx) (l r : List (Tag m₀))
    (hc : l.length + 8 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagRow f, tagLabelProj f.base.v.1] ++ r) -
      FreeWordAlg.word k (l ++ [tagRow f] ++ r)) 0 := by
  let S := LineSupportLaw.row f
  have h := HasVal.supportAbsorbRight k S.tag S.left S.right (HasVal.lineSupportZero k S (hΦ.long_zero k _)) l r hc
  simpa only [S, LineSupportLaw.tag, LineSupportLaw.right, LineSupportProj.tags, List.append_assoc,
    List.cons_append, List.nil_append, neg_sub, neg_zero] using h.neg

/-- A column letter is supported at its target label. -/
theorem HasVal.colLabelLeft (hΦ : IsStructuralClean k X Y Φ) (f : OutFamIdx) (l r : List (Tag m₀))
    (hc : l.length + 8 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagLabelProj f.base.w.1, tagCol f] ++ r) -
      FreeWordAlg.word k (l ++ [tagCol f] ++ r)) 0 := by
  let S := LineSupportLaw.col f
  have h := HasVal.supportAbsorbLeft k S.tag S.left S.right (HasVal.lineSupportZero k S (hΦ.long_zero k _)) l r hc
  simpa only [S, LineSupportLaw.tag, LineSupportLaw.left, LineSupportProj.tags, List.append_assoc,
    List.cons_append, List.nil_append, neg_sub, neg_zero] using h.neg

/-- A column letter is supported at its source label. -/
theorem HasVal.colLabelRight (hΦ : IsStructuralClean k X Y Φ) (f : OutFamIdx) (l r : List (Tag m₀))
    (hc : l.length + 9 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagCol f, tagLabelProj (.line f.a)] ++ r) -
      FreeWordAlg.word k (l ++ [tagCol f] ++ r)) 0 := by
  let S := LineSupportLaw.col f
  have h := HasVal.supportAbsorbRightFactor k S.tag (tagLabelProj (.line f.a)) S.left S.right
    (HasVal.lineSupportZero k S (hΦ.long_zero k _))
    (fun l r h ↦ by
      simp only [S, LineSupportLaw.right, LineSupportProj.tags, List.length_cons, List.length_nil] at h
      simpa only [S, LineSupportLaw.right, LineSupportProj.tags, List.append_assoc, List.cons_append,
        List.nil_append] using HasVal.labelProjMulLabel k (Φ := Φ) (.line f.a) .star l r (by omega)) l r hc
  simpa only [S, LineSupportLaw.tag, neg_sub, neg_zero] using h.neg

/-- The input of a column letter is supported at the first position vector. -/
theorem HasVal.colProjRight (hΦ : IsStructuralClean k X Y Φ) (f : OutFamIdx) (l r : List (Tag m₀))
    (hc : l.length + 9 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagCol f, tagProj .star] ++ r) -
      FreeWordAlg.word k (l ++ [tagCol f] ++ r)) 0 := by
  let S := LineSupportLaw.col f
  suffices hP : ∀ l r : List (Tag m₀), l.length + S.right.tags.length + 1 + r.length ≤ 12 →
      HasVal k Φ (FreeWordAlg.word k (l ++ S.right.tags ++ [tagProj .star] ++ r) -
        FreeWordAlg.word k (l ++ S.right.tags ++ r)) 0 by
    have h := HasVal.supportAbsorbRightFactor k S.tag (tagProj .star) S.left S.right
      (HasVal.lineSupportZero k S (hΦ.long_zero k _)) hP l r hc
    simpa only [S, LineSupportLaw.tag, neg_sub, neg_zero] using h.neg
  intro l r h
  simp only [S, LineSupportLaw.right, LineSupportProj.tags, List.length_cons, List.length_nil] at h ⊢
  have h' := HasVal.projIdem k Φ (.inr .star) (l ++ [tagLabelProj (.line f.a)]) r (by simp; omega)
  simpa only [tagAllProj, List.append_assoc, List.cons_append, List.nil_append] using h'

end GorensteinSymmetry.Part1
