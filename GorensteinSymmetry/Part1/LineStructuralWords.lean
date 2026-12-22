module

public import GorensteinSymmetry.Part1.UniformLineVariations

/-! # Unpadded word values for the structural position equations -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

theorem word2_eq_pad (a b : Tag m₀) : word2 a b = padRightWord m₀_pos 2 [a, b] := by
  funext i
  fin_cases i <;> rfl

theorem word2_1_eq_pad (a : Tag m₀) : word2_1 a = padRightWord m₀_pos 2 [a] := by
  funext i
  fin_cases i <;> rfl

theorem wordLawUnpad_zero (n : ℕ) : wordLawUnpad k (zeroWordLaw n m₀) = 0 := by
  simp [wordLawUnpad, zeroWordLaw, SignedCoeff.toField]

theorem wordLawUnpad_singlePos_pad {n : ℕ} (v : List (Tag m₀)) (hv : v.length ≤ n) :
    wordLawUnpad k (WordLaw.singlePos (padRightWord m₀_pos n v)) = FreeWordAlg.word k v := by
  rw [wordLawUnpad_singlePos, unpadWord_padRightWord _ _ hv]
  rfl

theorem wordLawUnpad_sub_pad {n : ℕ} (v w : List (Tag m₀)) (hv : v.length ≤ n) (hw : w.length ≤ n)
    (hne : padRightWord m₀_pos n v ≠ padRightWord m₀_pos n w) :
    wordLawUnpad k (WordLaw.sub (padRightWord m₀_pos n v) (padRightWord m₀_pos n w)) =
      FreeWordAlg.word k v - FreeWordAlg.word k w := by
  rw [wordLawUnpad_sub k hne, unpadWord_padRightWord _ _ hv, unpadWord_padRightWord _ _ hw]
  rfl

private theorem tagPosUnit_ne_u (p : Fin 26) (u : PosUnitKind m₀) : tagPosUnit p u ≠ tagU := by
  rw [tagU, ← namedTagEmb_u, tagPosUnit]
  intro h
  exact absurd (namedTagEmb.injective h) (by simp)

/-- The short product equations have cost two even when a named product is zero. -/
theorem HasVal.posUnitProduct {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (p : Fin 26) (u v : PosUnitKind m₀) (w : Option (PosUnitKind m₀))
    (hprod : posUnitProd? m₀_pos u v = some w) (l r : List (Tag m₀))
    (hcost : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagPosUnit p u, tagPosUnit p v] ++ r) -
      (w.elim 0 fun z ↦ FreeWordAlg.word k (l ++ [tagPosUnit p z] ++ r))) 0 := by
  let s : ShortLawSlot b₀ m₀ := Sum.inl (.samePosProd p u v)
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r s hcost
  change HasVal k Φ (FreeWordAlg.wrap k l (wordLawUnpad k (shortLawM2Word (.samePosProd p u v))) r) 0 at h
  rw [shortLawM2Word, hprod] at h
  cases w with
  | none =>
    rw [word2_eq_pad, wordLawUnpad_singlePos_pad k _ (by simp), FreeWordAlg.wrap_word] at h
    simpa only [Option.elim, sub_zero] using h
  | some z =>
    have hne : word2 (tagPosUnit p u) (tagPosUnit p v) ≠ word2_1 (tagPosUnit p z) :=
      (word2_1_ne_word2_of_right (tagPosUnit_ne_u p v).symm).symm
    simp only [word2_eq_pad, word2_1_eq_pad] at hne h
    rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne, FreeWordAlg.wrap_sub,
      FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
    exact h

/-- Interchanging named units from two different positions gives a short
relation of value zero. -/
theorem HasVal.posUnitComm {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (p q : Fin 26) (hneq : p ≠ q) (u v : PosUnitKind m₀) (l r : List (Tag m₀))
    (hcost : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagPosUnit p u, tagPosUnit q v] ++ r) -
      FreeWordAlg.word k (l ++ [tagPosUnit q v, tagPosUnit p u] ++ r)) 0 := by
  suffices ordered : ∀ (p q : Fin 26) (u v : PosUnitKind m₀), p < q →
      HasVal k Φ (FreeWordAlg.word k (l ++ [tagPosUnit p u, tagPosUnit q v] ++ r) -
        FreeWordAlg.word k (l ++ [tagPosUnit q v, tagPosUnit p u] ++ r)) 0 by
    rcases lt_or_gt_of_ne hneq with hpq | hqp
    · exact ordered p q u v hpq
    · simpa only [neg_sub, neg_zero] using (ordered q p v u hqp).neg
  intro p q u v hpq
  let s : ShortLawSlot b₀ m₀ := Sum.inl (.diffPosComm ⟨(p, q), hpq⟩ u v)
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r s hcost
  have htags : tagPosUnit p u ≠ tagPosUnit q v := by
    intro h
    have he := namedTagEmb.injective h
    exact hpq.ne (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))).1
  have hwords := word2_ne_of_left (b := tagPosUnit q v) (d := tagPosUnit p u) htags
  change HasVal k Φ (FreeWordAlg.wrap k l (wordLawUnpad k
    (WordLaw.sub (word2 (tagPosUnit p u) (tagPosUnit q v)) (word2 (tagPosUnit q v) (tagPosUnit p u)))) r) 0 at h
  rw [word2_eq_pad, word2_eq_pad] at hwords h
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hwords, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

/-- The long structural slot for commuting a scalar or step letter with a
position unit. -/
abbrev positionCommSlot (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (u : PosUnitKind m₀) :
    LongLawSlot b₀ m₀ := Sum.inl (Sum.inl (y, p, u))

/-- The letter occurring in the position commutation equations. -/
@[expose] def positionCommTag : ScalarArrowIdx ⊕ StepInterval → Tag m₀
  | Sum.inl y => tagScalar y
  | Sum.inr J => tagStep J

theorem positionCommTag_injective : Function.Injective positionCommTag := by
  rintro (s | J) (t | K) h
  · have h' := namedTagEmb.injective (show tagScalar s = tagScalar t from h)
    cases h'
    rfl
  · have h' := namedTagEmb.injective (show tagScalar s = tagStep K from h)
    cases h'
  · have h' := namedTagEmb.injective (show tagStep J = tagScalar t from h)
    cases h'
  · have h' := namedTagEmb.injective (show tagStep J = tagStep K from h)
    cases h'
    rfl

theorem isConstTag_positionCommTag (y : ScalarArrowIdx ⊕ StepInterval) :
    isConstTag (positionCommTag y) = false := by
  cases y <;> simp only [positionCommTag, tagScalar, tagStep, isConstTag_namedTagEmb] <;> rfl

/-- Scalar letters commute at all positions. A step letter commutes at the
positions outside its interval. -/
@[expose] def positionCommActive (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) : Prop :=
  match y with
  | Sum.inl _ => True
  | Sum.inr J => p ∉ J.activePos

theorem positionCommTag_ne_posUnit (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (u : PosUnitKind m₀) :
    positionCommTag y ≠ tagPosUnit p u := by
  cases y with
  | inl y =>
    intro h
    have he := namedTagEmb.injective (show tagScalar y = tagPosUnit p u from h)
    cases he
  | inr J =>
    intro h
    have he := namedTagEmb.injective (show tagStep J = tagPosUnit p u from h)
    cases he

/-- The polynomial of an active position commutation in composition order. -/
theorem positionCommWord (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (u : PosUnitKind m₀)
    (hy : positionCommActive y p) :
    wordLawUnpad k (longLawWord (positionCommSlot y p u)) =
      FreeWordAlg.word k [positionCommTag y, tagPosUnit p u] -
        FreeWordAlg.word k [tagPosUnit p u, positionCommTag y] := by
  let a := positionCommTag y
  let b := tagPosUnit p u
  have hne : word6 [a, b] ≠ word6 [b, a] := by
    intro h
    have h' := congrFun h ⟨5, by decide⟩
    change a = b at h'
    exact positionCommTag_ne_posUnit y p u h'
  have hword : longLawWord (positionCommSlot y p u) = WordLaw.sub (word6 [a, b]) (word6 [b, a]) := by
    cases y with
    | inl _ => rfl
    | inr J =>
      have hJ : p ∉ J.activePos := hy
      simp only [longLawWord, longStructLawWord, ite_eq_left hJ]
      rfl
  rw [hword]
  exact wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne

/-- The value of a position commutation in any fitting pair of contexts. -/
theorem HasVal.positionComm {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (y : ScalarArrowIdx ⊕ StepInterval) (p : Fin 26) (u : PosUnitKind m₀) (hy : positionCommActive y p)
    (l r : List (Tag m₀)) (hcost : l.length + 6 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [positionCommTag y, tagPosUnit p u] ++ r) -
      FreeWordAlg.word k (l ++ [tagPosUnit p u, positionCommTag y] ++ r))
      (HomOp.lmul (evalTagList k Y.toCRep l)
        (HomOp.rmul (longOp k Φ (positionCommSlot y p u)) (evalTagList k X.toCRep r))) := by
  have h := HasVal.ofLong (k := k) (Φ := Φ) l r (positionCommSlot y p u) hcost
  rw [positionCommWord k y p u hy, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

/-- An idempotence of a named projection, with fitting outside words. -/
theorem HasVal.projIdem {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (P : AllProjTag) (l r : List (Tag m₀)) (hcost : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagAllProj P, tagAllProj P] ++ r) -
      FreeWordAlg.word k (l ++ [tagAllProj P] ++ r)) 0 := by
  have ht : tagU ≠ tagAllProj P := by
    cases P with
    | inl p => exact (tagD_ne_tagU p _).symm
    | inr P =>
      change tagU ≠ tagProj P
      rw [tagU, ← namedTagEmb_u, tagProj]
      intro h
      cases namedTagEmb.injective h
  have hne := (word2_1_ne_word2_of_right (a := tagAllProj P) (c := tagAllProj P) ht).symm
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r (Sum.inr (Sum.inr (.projIdem P))) hcost
  change HasVal k Φ (FreeWordAlg.wrap k l (wordLawUnpad k
    (WordLaw.sub (word2 (tagAllProj P) (tagAllProj P)) (word2_1 (tagAllProj P)))) r) 0 at h
  simp only [word2_eq_pad, word2_1_eq_pad] at hne h
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

/-- A label projection is idempotent in any fitting word context. -/
theorem HasVal.labelProjIdem {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (v : Vertex) (l r : List (Tag m₀)) (hcost : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagLabelProj v, tagLabelProj v] ++ r) -
      FreeWordAlg.word k (l ++ [tagLabelProj v] ++ r)) 0 := by
  have ht : tagU ≠ tagLabelProj v := by
    rw [tagU, ← namedTagEmb_u, tagLabelProj]
    intro h
    cases namedTagEmb.injective h
  have hne := (word2_1_ne_word2_of_right (a := tagLabelProj v) (c := tagLabelProj v) ht).symm
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r (Sum.inr (Sum.inr (.labelProjMul v v))) hcost
  simp only [shortLawWord, shortLawConstWord, ite_true, word2_eq_pad, word2_1_eq_pad] at h
  simp only [word2_eq_pad, word2_1_eq_pad] at hne
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

/-- The short label equation moves a uniform constant past a label projection. -/
theorem HasVal.labelCommUniformConst {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (v : Vertex) (t : Tag m₀) (ht : isUniformConstTag t = true) (hne : tagLabelProj v ≠ t)
    (l r : List (Tag m₀)) (hcost : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagLabelProj v, t] ++ r) -
      FreeWordAlg.word k (l ++ [t, tagLabelProj v] ++ r)) 0 := by
  have hw := word2_ne_of_left (b := t) (d := tagLabelProj v) hne
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r (Sum.inl (.labelProjComm v t)) hcost
  simp only [shortLawWord, shortLawM2Word, ite_eq_left ht, word2_eq_pad] at h
  simp only [word2_eq_pad] at hw
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hw, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

/-- A projection commutes with the named unit at a position outside its support. -/
theorem HasVal.proj_positionComm {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (P : ProjTag) (p : Fin 26) (u : PosUnitKind m₀) (hp : p ∉ P.support)
    (l r : List (Tag m₀)) (hcost : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [tagProj P, tagPosUnit p u] ++ r) -
      FreeWordAlg.word k (l ++ [tagPosUnit p u, tagProj P] ++ r)) 0 := by
  have hne : tagProj P ≠ tagPosUnit p u := by
    intro h
    cases namedTagEmb.injective h
  have hw := word2_ne_of_left (b := tagPosUnit p u) (d := tagProj P) hne
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r (Sum.inr (Sum.inl (.projCommUnit P p u))) hcost
  simp only [shortLawWord, shortLawLinMWord, ite_eq_left hp, word2_eq_pad] at h
  simp only [word2_eq_pad] at hw
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hw, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

end GorensteinSymmetry.Part1
