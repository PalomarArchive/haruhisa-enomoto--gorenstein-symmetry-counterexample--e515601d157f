module

public import GorensteinSymmetry.Part1.LineStackEntries

/-! # Descent of the internal line dependencies

An internal dependency between line vertices `a` and `b` is a formal
combination of line relations with surrounding paths whose polynomial is
zero. Each of its terms is a row of the block stack of the interval from `a`
to `b`, with the two surrounding step words as its frame. The row of a term
is the coefficient vector of its polynomial in ambient word coordinates, so
the dependency is a row dependency of the stack. It therefore annihilates the
stacked values, whose framed entries are the recovered ordinary values
between the two surrounding paths.
-/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The coefficients of a word law between two fixed paths. -/
theorem PathPoly.comp_evalWordLawPoly_apply (K : StepInterval) (L : WordLaw K.len m₀) {u v : Vertex}
    (pL : CPath m₀ K.tgt v) (pR : CPath m₀ u K.src) (q : CPath m₀ u v) :
    (PathPoly.comp (PathPoly.ofPath pL) (PathPoly.comp (evalWordLawPoly k K L) (PathPoly.ofPath pR))) q =
      ∑ w : Fin K.len → Tag m₀,
        (L w).toField k * if pL.comp ((K.wordPath w).comp pR) = q then 1 else 0 := by
  rw [evalWordLawPoly, WordLaw.eval_eq_smul (k := k), PathPoly.sum_comp, PathPoly.comp_sum,
    Finset.sum_apply']
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [PathPoly.smul_comp, PathPoly.comp_smul, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  simp only [PathPoly.ofPath, PathPoly.comp_single, mul_one, Finsupp.single_apply]

/-- The line vertex at the start of an interval. -/
@[expose] def MultiInterval.srcIdx (J : MultiInterval) : Fin 13 :=
  ⟨J.1.start.val, by have := J.1.start.isLt; omega⟩

/-- The line vertex at the end of an interval. -/
@[expose] def MultiInterval.tgtIdx (J : MultiInterval) : Fin 13 :=
  ⟨J.1.start.val + J.1.len, by have := J.1.hbound; omega⟩

namespace LineRelIdx

variable {J : MultiInterval} (r : LineRelIdx)

theorem stepTags_length_right (pR : CPath m₀ J.1.src r.interval.src) :
    pR.stepTags.length = r.interval.start.val - J.1.start.val :=
  CPath.line_stepTags_length (a := J.srcIdx)
    (b := ⟨r.interval.start.val, by have := r.interval.start.isLt; omega⟩) pR

theorem stepTags_length_left (pL : CPath m₀ r.interval.tgt J.1.tgt) :
    pL.stepTags.length = J.1.start.val + J.1.len - (r.interval.start.val + r.interval.len) :=
  CPath.line_stepTags_length
    (a := ⟨r.interval.start.val + r.interval.len, by have := r.interval.hbound; omega⟩)
    (b := J.tgtIdx) pL

/-- A line relation between paths from the ends of `J` lies inside `J`. -/
theorem isSubinterval_of_paths (pL : CPath m₀ r.interval.tgt J.1.tgt)
    (pR : CPath m₀ J.1.src r.interval.src) : r.block.1.isSubinterval J.1 = true := by
  have h₁ := CPath.line_start_le pR
  have h₂ := CPath.line_start_le pL
  apply decide_eq_true
  change J.1.start.val ≤ r.interval.start.val ∧
    r.interval.start.val + r.interval.len ≤ J.1.start.val + J.1.len
  exact ⟨h₁, h₂⟩

/-- The frame given by the step words of two surrounding paths. -/
@[expose] def pathFrame (pL : CPath m₀ r.interval.tgt J.1.tgt) (pR : CPath m₀ J.1.src r.interval.src) :
    StackWordFrame (⟨r.block, r.isSubinterval_of_paths pL pR⟩ : StackSub J) where
  before i := pR.stepTags[i.val]'(by
    rw [r.stepTags_length_right]
    exact i.isLt)
  after i := pL.stepTags[i.val]'(by
    rw [r.stepTags_length_left]
    exact i.isLt)

theorem pathFrame_before (pL : CPath m₀ r.interval.tgt J.1.tgt) (pR : CPath m₀ J.1.src r.interval.src) :
    List.ofFn (r.pathFrame pL pR).before = pR.stepTags := by
  apply List.ext_getElem
  · rw [List.length_ofFn, r.stepTags_length_right]
    rfl
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    rfl

theorem pathFrame_after (pL : CPath m₀ r.interval.tgt J.1.tgt) (pR : CPath m₀ J.1.src r.interval.src) :
    List.ofFn (r.pathFrame pL pR).after = pL.stepTags := by
  apply List.ext_getElem
  · rw [List.length_ofFn, r.stepTags_length_left]
    rfl
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    rfl

/-- The block row and stack position attached to a relation between two
surrounding paths. -/
@[expose] def pathRow (pL : CPath m₀ r.interval.tgt J.1.tgt) (pR : CPath m₀ J.1.src r.interval.src) :
    (StackSub J × Fin b₀) × PosVec m₀ :=
  ((⟨r.block, r.isSubinterval_of_paths pL pR⟩, r.blockCoord.1),
    (r.pathFrame pL pR).rowPos r.blockCoord.2)

/-- The ambient word of a framed central word identifies the composite path. -/
theorem pathFrame_pos_eq_iff (pL : CPath m₀ r.interval.tgt J.1.tgt)
    (pR : CPath m₀ J.1.src r.interval.src) (w : Fin r.interval.len → Tag m₀) (y : PosVec m₀)
    (hy : ∀ p ∉ J.1.activePos, y p = posZero m₀_pos p) :
    (r.pathFrame pL pR).pos w = y ↔
      pL.comp ((r.interval.wordPath w).comp pR) = J.1.wordPath (posToWord J.1 y) := by
  let f := r.pathFrame pL pR
  have hpos : f.pos w = y ↔ f.word w = posToWord J.1 y := by
    constructor
    · intro h
      rw [← h]
      exact (posToWord_wordToPos J.1 _ _).symm
    · intro h
      change wordToPos J.1 (posZero m₀_pos) (f.word w) = y
      rw [h]
      exact wordToPos_posToWord J.1 hy
  rw [hpos]
  have hw : f.word w = posToWord J.1 y ↔ List.ofFn (f.word w) = List.ofFn (posToWord J.1 y) :=
    ⟨fun h ↦ by rw [h], fun h ↦ List.ofFn_injective h⟩
  rw [hw, f.word_list, r.pathFrame_before, r.pathFrame_after]
  constructor
  · intro h
    have hh : (pL.comp ((r.interval.wordPath w).comp pR)).stepTags =
        (J.1.wordPath (posToWord J.1 y)).stepTags := by
      rw [CPath.stepTags_comp, CPath.stepTags_comp, StepInterval.wordPath_stepTags,
        StepInterval.wordPath_stepTags, ← h]
    exact CPath.line_stepTags_injective (a := J.srcIdx) (b := J.tgtIdx) hh
  · intro h
    have h' := congrArg CPath.stepTags h
    rw [CPath.stepTags_comp, CPath.stepTags_comp, StepInterval.wordPath_stepTags,
      StepInterval.wordPath_stepTags] at h'
    exact h'

/-- The block row of a relation between two paths is the coefficient vector
of its contextual polynomial in ambient word coordinates. -/
theorem blockQMat_pathRow (pL : CPath m₀ r.interval.tgt J.1.tgt)
    (pR : CPath m₀ J.1.src r.interval.src) (y : PosVec m₀) :
    blockQMat k (r.pathRow pL pR).1.1.1 (r.pathRow pL pR).1.2 (r.pathRow pL pR).2 y =
      if ∀ p ∉ J.1.activePos, y p = posZero m₀_pos p then
        (PathPoly.comp (PathPoly.ofPath pL)
          (PathPoly.comp (evalWordLawPoly k r.interval r.wordLaw) (PathPoly.ofPath pR)))
            (J.1.wordPath (posToWord J.1 y))
      else 0 := by
  change blockQMat k r.block r.blockCoord.1 ((r.pathFrame pL pR).rowPos r.blockCoord.2) y = _
  rw [StackWordFrame.blockQMat_row k r (r.isSubinterval_of_paths pL pR)]
  split
  · rename_i hy
    rw [PathPoly.comp_evalWordLawPoly_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    exact if_congr (r.pathFrame_pos_eq_iff pL pR w y hy) rfl rfl
  · rename_i hy
    apply Finset.sum_eq_zero
    intro w _
    have hn : (r.pathFrame pL pR).pos w ≠ y := by
      intro he
      apply hy
      intro p hp
      rw [← he]
      exact (r.pathFrame pL pR).pos_off w p hp
    simp only [hn, ite_false, mul_zero]

/-- The stacked value at the row of a relation between two paths. -/
theorem stackTestValue_pathRow (hΦ : IsStructuralClean k X Y Φ) (pL : CPath m₀ r.interval.tgt J.1.tgt)
    (pR : CPath m₀ J.1.src r.interval.src) :
    stackTestValue k (Φ := Φ) (r.pathRow pL pR).1.1 (r.pathRow pL pR).1.2 J.1.src J.1.tgt
        (posZero m₀_pos) (r.pathRow pL pR).2 =
      (Y.toCRep.evalPath pL).comp ((readLineRelation k (Φ := Φ) r).comp (X.toCRep.evalPath pR)) :=
  stackTestValue_frameEntry k hΦ r _ (r.pathFrame pL pR) pL pR (r.pathFrame_after pL pR).symm
    (r.pathFrame_before pL pR).symm

end LineRelIdx

section Generic

variable (J : MultiInterval)

/-- The stack row of a line-internal term, if it is a line relation. -/
@[expose] def lineTermRow : RelTerm (.line J.srcIdx) (.line J.tgtIdx) →
    Option ((StackSub J × Fin b₀) × PosVec m₀)
  | ⟨.inl (.shortLine I s), pL, pR⟩ => some ((LineRelIdx.short I s).pathRow pL pR)
  | ⟨.inl (.longLineStruct I s), pL, pR⟩ => some ((LineRelIdx.longStruct I s).pathRow pL pR)
  | ⟨.inr (.longLineTest I s), pL, pR⟩ => some ((LineRelIdx.longTest I s).pathRow pL pR)
  | _ => none

theorem lineTermRow_blockQMat : ∀ (t : LineRelTerm J.srcIdx J.tgtIdx) (y : PosVec m₀),
    (lineTermRow J t.1).elim 0 (fun p ↦ blockQMat k p.1.1.1 p.1.2 p.2 y) =
      if ∀ p ∉ J.1.activePos, y p = posZero m₀_pos p then
        (RelExpr.evalPoly k (RelExpr.single k t.1.1 t.1.2.1 t.1.2.2)) (J.1.wordPath (posToWord J.1 y))
      else 0
  | ⟨⟨.inl (.shortLine I s), pL, pR⟩, _⟩, y => by
    rw [RelExpr.evalPoly_single]
    exact (LineRelIdx.short I s).blockQMat_pathRow k pL pR y
  | ⟨⟨.inl (.longLineStruct I s), pL, pR⟩, _⟩, y => by
    rw [RelExpr.evalPoly_single]
    exact (LineRelIdx.longStruct I s).blockQMat_pathRow k pL pR y
  | ⟨⟨.inr (.longLineTest I s), pL, pR⟩, _⟩, y => by
    rw [RelExpr.evalPoly_single]
    exact (LineRelIdx.longTest I s).blockQMat_pathRow k pL pR y
  | ⟨⟨.inl (.kComp ..), _, _⟩, h⟩, _ => by simp [isLineRel] at h
  | ⟨⟨.inl (.stepExtraIn ..), _, _⟩, h⟩, _ => by simp [isLineRel] at h
  | ⟨⟨.inl (.stepExtraOut ..), _, _⟩, h⟩, _ => by simp [isLineRel] at h
  | ⟨⟨.inl (.constActionEq ..), _, _⟩, h⟩, _ => by simp [isLineRel] at h

theorem lineTermRow_stack (hΦ : IsStructuralClean k X Y Φ) : ∀ (t : LineRelTerm J.srcIdx J.tgtIdx),
    (lineTermRow J t.1).elim 0
        (fun p ↦ stackTestValue k (Φ := Φ) p.1.1 p.1.2 J.1.src J.1.tgt (posZero m₀_pos) p.2) =
      RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (RelExpr.single k t.1.1 t.1.2.1 t.1.2.2)
  | ⟨⟨.inl (.shortLine I s), pL, pR⟩, _⟩ => by
    rw [RelExpr.evalAssign_single]
    exact (LineRelIdx.short I s).stackTestValue_pathRow k hΦ pL pR
  | ⟨⟨.inl (.longLineStruct I s), pL, pR⟩, _⟩ => by
    rw [RelExpr.evalAssign_single]
    exact (LineRelIdx.longStruct I s).stackTestValue_pathRow k hΦ pL pR
  | ⟨⟨.inr (.longLineTest I s), pL, pR⟩, _⟩ => by
    rw [RelExpr.evalAssign_single]
    exact (LineRelIdx.longTest I s).stackTestValue_pathRow k hΦ pL pR
  | ⟨⟨.inl (.kComp ..), _, _⟩, h⟩ => by simp [isLineRel] at h
  | ⟨⟨.inl (.stepExtraIn ..), _, _⟩, h⟩ => by simp [isLineRel] at h
  | ⟨⟨.inl (.stepExtraOut ..), _, _⟩, h⟩ => by simp [isLineRel] at h
  | ⟨⟨.inl (.constActionEq ..), _, _⟩, h⟩ => by simp [isLineRel] at h

theorem lineRelExprIncl_eq_sum {a b : Fin 13} (E : LineRelExpr k a b) :
    lineRelExprIncl k a b E = ∑ t : LineRelTerm a b, E t • RelExpr.single k t.1.1 t.1.2.1 t.1.2.2 := by
  rw [lineRelExprIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ Finsupp.single_zero _)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [RelExpr.single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Internal line dependencies on an interval of length at least two descend. -/
theorem readOrdinaryAssignment_lineInternal_of_multi (hΦ : IsStructuralClean k X Y Φ)
    (E : LineRelExpr k J.srcIdx J.tgtIdx) (hE : lineEvalPoly k J.srcIdx J.tgtIdx E = 0) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (lineRelExprIncl k J.srcIdx J.tgtIdx E) = 0 := by
  classical
  let c : (StackSub J × Fin b₀) × PosVec m₀ → k :=
    fun p ↦ ∑ t : LineRelTerm J.srcIdx J.tgtIdx, E t * if lineTermRow J t.1 = some p then 1 else 0
  have hsum {M : Type u} [AddCommGroup M] [Module k M] (g : (StackSub J × Fin b₀) × PosVec m₀ → M) :
      ∑ p, c p • g p = ∑ t : LineRelTerm J.srcIdx J.tgtIdx, E t • (lineTermRow J t.1).elim 0 g := by
    simp only [c, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    cases h : lineTermRow J t.1 with
    | none => simp
    | some q =>
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hp
        rw [ite_eq_right_iff.mpr (fun he ↦ absurd (Option.some.inj he).symm hp), mul_zero, zero_smul]
      · simp
  have hc : ∀ y : PosVec m₀, ∑ p : (StackSub J × Fin b₀) × PosVec m₀,
      c p * blockQMat k p.1.1.1 p.1.2 p.2 y = 0 := by
    intro y
    have h := hsum (fun p ↦ blockQMat k p.1.1.1 p.1.2 p.2 y)
    simp only [smul_eq_mul] at h
    rw [h]
    simp_rw [lineTermRow_blockQMat k J]
    split
    · have hp := congrArg (Finsupp.lapply (R := k) (M := k)
        (α := CPath m₀ (.line J.srcIdx) (.line J.tgtIdx)) (J.1.wordPath (posToWord J.1 y))) hE
      simp only [lineEvalPoly, LinearMap.comp_apply, lineRelExprIncl_eq_sum, map_sum, map_smul,
        Finsupp.lapply_apply, smul_eq_mul, map_zero] at hp
      exact hp
    · simp
  have h := stackTestValue_rowRelation k hΦ J c hc J.1.src J.1.tgt (posZero m₀_pos)
  rw [hsum (fun p ↦ stackTestValue k (Φ := Φ) p.1.1 p.1.2 J.1.src J.1.tgt (posZero m₀_pos) p.2)] at h
  simp_rw [lineTermRow_stack k J hΦ] at h
  rw [lineRelExprIncl_eq_sum, map_sum]
  simp only [map_smul]
  exact h

end Generic

/-- A line-internal term needs at least two steps. -/
theorem LineRelTerm.two_le {a b : Fin 13} : ∀ (t : LineRelTerm a b), a.val + 2 ≤ b.val := by
  have key : ∀ (I : StepInterval) (hI : 2 ≤ I.len) (pL : CPath m₀ I.tgt (.line b))
      (pR : CPath m₀ (.line a) I.src), a.val + 2 ≤ b.val := by
    intro I hI pL pR
    have h₁ := CPath.line_start_le (a := a) (b := ⟨I.start.val, by have := I.start.isLt; omega⟩) pR
    have h₂ := CPath.line_start_le (a := ⟨I.start.val + I.len, by have := I.hbound; omega⟩) (b := b) pL
    change a.val ≤ I.start.val at h₁
    change I.start.val + I.len ≤ b.val at h₂
    omega
  intro t
  match t with
  | ⟨⟨.inl (.shortLine I s), pL, pR⟩, _⟩ => exact key I.1 (by rw [I.2]) pL pR
  | ⟨⟨.inl (.longLineStruct I s), pL, pR⟩, _⟩ => exact key I.1 (by rw [I.2]; omega) pL pR
  | ⟨⟨.inr (.longLineTest I s), pL, pR⟩, _⟩ => exact key I.1 (by rw [I.2]; omega) pL pR
  | ⟨⟨.inl (.kComp ..), _, _⟩, h⟩ => simp [isLineRel] at h
  | ⟨⟨.inl (.stepExtraIn ..), _, _⟩, h⟩ => simp [isLineRel] at h
  | ⟨⟨.inl (.stepExtraOut ..), _, _⟩, h⟩ => simp [isLineRel] at h
  | ⟨⟨.inl (.constActionEq ..), _, _⟩, h⟩ => simp [isLineRel] at h

/-- Every internal line dependency descends to the recovered assignment. -/
theorem readOrdinaryAssignment_lineInternal (hΦ : IsStructuralClean k X Y Φ) (a b : Fin 13)
    (E : LineRelExpr k a b) (hE : lineEvalPoly k a b E = 0) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ)) (lineRelExprIncl k a b E) = 0 := by
  by_cases h : a.val + 2 ≤ b.val
  · have ha12 : a.val < 12 := by omega
    obtain ⟨n, hn2, hbd, rfl⟩ : ∃ n, ∃ (_ : 2 ≤ n) (hbd : a.val + n ≤ 12),
        b = ⟨a.val + n, Nat.lt_of_le_of_lt hbd (Nat.lt_succ_self 12)⟩ := ⟨b.val - a.val, by omega, by omega, Fin.ext (by simp; omega)⟩
    exact readOrdinaryAssignment_lineInternal_of_multi k ⟨⟨⟨a.val, ha12⟩, n, by omega, hbd⟩, hn2⟩ hΦ E hE
  · have hE0 : E = 0 := by
      ext t
      exact absurd t.two_le h
    rw [hE0, map_zero, map_zero]

end GorensteinSymmetry.Part1
