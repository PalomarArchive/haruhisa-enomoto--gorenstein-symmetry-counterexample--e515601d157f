module

public import GorensteinSymmetry.Part1.LineScalarCommutations

/-! # Diagonal masks for the minor inverse -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The column mask of a stack, or one component of its row mask. -/
inductive MinorMaskTag where
  | column (J : MultiInterval)
  | row (J : MultiInterval) (I : StackSub J) (r : Fin b₀)

@[expose] def MinorMaskTag.tag : MinorMaskTag → Tag m₀
  | .column J => tagMinorR0 J
  | .row J I r => tagMinor J I r .P

abbrev scalarMinorCommSlot (s : ScalarArrowIdx) (J : MultiInterval) (I : StackSub J) (r : Fin b₀) (b : MinorKind) :
    LongLawSlot b₀ m₀ := Sum.inl (Sum.inr (.scalarCommBlock s (r, Sum.inr ⟨J, I, b⟩)))

abbrev MinorMaskTag.slot (s : ScalarArrowIdx) (M : MinorMaskTag) : LongLawSlot b₀ m₀ :=
  match M with
  | .column J => scalarConstCommSlot s (.minorR0 J)
  | .row J I r => scalarMinorCommSlot s J I r .P

private abbrev MinorMaskTag.idem (M : MinorMaskTag) : ShortLawSlot b₀ m₀ :=
  Sum.inr (Sum.inr (match M with
    | .column J => .minorR0Idem J
    | .row J I r => .minorPIdem J I r))

private abbrev MinorMaskTag.diag (M : MinorMaskTag) (p : Fin 26) (a : Fin m₀) : ShortLawSlot b₀ m₀ :=
  Sum.inr (Sum.inl (match M with
    | .column J => .minorR0CommD J p a
    | .row J I r => .minorPCommD J I r p a))

/-- The coordinate predicate of the selected minor mask. -/
def MinorMaskTag.mask (M : MinorMaskTag) : PosVec m₀ → Bool :=
  match M with
  | .column J => (minorData k J).maskR0
  | .row J I r => (minorData k J).maskP (I, r)

theorem tagMinor_ne_padding (J : MultiInterval) (I : StackSub J) (r : Fin b₀) (b : MinorKind) :
    tagMinor J I r b ≠ tagU := by
  rw [tagMinor, tagU, ← namedTagEmb_u]
  intro h
  cases namedTagEmb.injective h

theorem scalarMinorCommPoly (s : ScalarArrowIdx) (J : MultiInterval) (I : StackSub J) (r : Fin b₀) (b : MinorKind) :
    wordLawUnpad k (longLawWord (scalarMinorCommSlot s J I r b)) =
      FreeWordAlg.word k [tagScalar s, tagMinor J I r b] - FreeWordAlg.word k [tagMinor J I r b, tagScalar s] := by
  have hne : positionCommTag (.inl s) ≠ tagMinor J I r b := by
    intro h
    cases namedTagEmb.injective (show tagScalar s = tagMinor J I r b from h)
  exact constantCommPoly k (.inl s) _ _ hne rfl

private theorem minorMaskCommPoly (s : ScalarArrowIdx) (M : MinorMaskTag) :
    wordLawUnpad k (longLawWord (M.slot s)) =
      FreeWordAlg.word k [tagScalar s, M.tag] - FreeWordAlg.word k [M.tag, tagScalar s] := by
  cases M with
  | column J => exact scalarConstCommPoly k s (.minorR0 J) rfl
  | row J I r => exact scalarMinorCommPoly k s J I r .P

private theorem minorMask_ne_padding (M : MinorMaskTag) : M.tag ≠ tagU := by
  cases M with
  | column J =>
    change tagMinorR0 J ≠ tagU
    rw [tagMinorR0, tagU, ← namedTagEmb_u]
    intro h
    cases namedTagEmb.injective h
  | row J I r => exact tagMinor_ne_padding J I r .P

private theorem HasVal.minorMask_idem (M : MinorMaskTag) (l r : List (Tag m₀)) (hc : l.length + 2 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ [M.tag, M.tag] ++ r) - FreeWordAlg.word k (l ++ [M.tag] ++ r)) 0 := by
  have hpoly : shortLawWord M.idem = WordLaw.sub (word2 M.tag M.tag) (word2_1 M.tag) := by cases M <;> rfl
  have hne := (word2_1_ne_word2_of_right (a := M.tag) (c := M.tag) (minorMask_ne_padding M).symm).symm
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r M.idem hc
  rw [hpoly, word2_eq_pad, word2_1_eq_pad] at h
  rw [word2_eq_pad, word2_1_eq_pad] at hne
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hne, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

private theorem CommutesWithZeroValue.minorMask_diag (M : MinorMaskTag) (p : Fin 26) (a : Fin m₀) :
    CommutesWithZeroValue k Φ M.tag (tagD p a) := by
  intro l r hc
  have hpoly : shortLawWord (M.diag p a) = WordLaw.sub (word2 M.tag (tagD p a)) (word2 (tagD p a) M.tag) := by
    cases M <;> rfl
  have hne : M.tag ≠ tagD p a := by
    cases M with
    | column J => intro h; cases namedTagEmb.injective (show tagMinorR0 J = tagD p a from h)
    | row J I r => intro h; cases namedTagEmb.injective (show tagMinor J I r .P = tagD p a from h)
  have hn := word2_ne_of_left (b := tagD p a) (d := M.tag) hne
  have h := HasVal.ofShort (k := k) (Φ := Φ) l r (M.diag p a) (by omega)
  simp only [hpoly, word2_eq_pad] at h hn
  rw [wordLawUnpad_sub_pad k _ _ (by simp) (by simp) hn, FreeWordAlg.wrap_sub,
    FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  exact h

theorem minorMask_eval (Z : ARep k) (M : MinorMaskTag) :
    Z.toCRep.evalCommonOp (substTagOp k M.tag) = EndOp.ofUniformPosMat (diagMask (M.mask k)) := by
  cases M with
  | column J =>
    change Z.toCRep.evalCommonOp (substTagOp k (tagMinorR0 J)) = _
    rw [substTagOp_of_isConst k (isConstTag_tagMinorR0 J)]
    simp only [constPosMat_tagMinorR0, MinorMaskTag.mask]
    exact evalCommonOp_ofUniformPosMat Z.toCRep _
  | row J I r =>
    change Z.toCRep.evalCommonOp (substTagOp k (tagMinor J I r .P)) = _
    rw [substTagOp_of_isConst k (isConstTag_tagMinor J I r .P)]
    simp only [constPosMat_tagMinor, minorKindMat, MinorMaskTag.mask]
    exact evalCommonOp_ofUniformPosMat Z.toCRep _

/-- The row and column masks of a minor inverse have zero scalar
commutator values. They commute with every position diagonal. -/
theorem minorMaskCommValue_zero (hΦ : IsPreLineClean k X Y Φ)
    (hpos : ∀ t p u, longOp k Φ (positionCommSlot t p u) = 0) (s : ScalarArrowIdx) (M : MinorMaskTag) :
    longOp k Φ (M.slot s) = 0 := by
  let V := longOp k Φ (M.slot s)
  have hD (p : Fin 26) (_ : p ∈ (Finset.univ : Finset (Fin 26))) (a : Fin m₀) :
      HomOp.lmul (EndOp.ofUniformPosMat (posD p a)) V = HomOp.rmul V (EndOp.ofUniformPosMat (posD p a)) := by
    have h₁ := CommutesWithZeroValue.positionUnit k hpos (.inl s) p (.d a) trivial
    have h₂ := CommutesWithZeroValue.minorMask_diag k (Φ := Φ) M p a
    have h₃ := longCommValue_intertwines k hΦ (tagScalar s) M.tag (tagD p a) (M.slot s)
      (minorMaskCommPoly k s M) h₁ h₂
    have hEval (Z : ARep k) : Z.toCRep.evalCommonOp (substTagOp k (tagD p a)) = EndOp.ofUniformPosMat (posD p a) := by
      change Z.toCRep.evalCommonOp (substTagOp k (tagPosUnit p (.d a))) = _
      rw [substTagOp_tagPosUnit]
      exact evalCommonOp_ofUniformPosMat Z.toCRep _
    rw [hEval X, hEval Y] at h₃
    exact h₃
  have hZ := longCommValue_idem k hΦ (tagScalar s) M.tag (M.slot s) (minorMaskCommPoly k s M)
    (fun l r h ↦ HasVal.minorMask_idem k (Φ := Φ) M l r (by omega))
  rw [minorMask_eval k X M, minorMask_eval k Y M] at hZ
  exact HomOp.eq_zero_of_diagMask V (M.mask k) Finset.univ
    (fun x y h ↦ congrArg (M.mask k) (funext fun p ↦ h p (Finset.mem_univ p))) hD hZ

end GorensteinSymmetry.Part1
