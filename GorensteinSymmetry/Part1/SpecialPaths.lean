module

public import GorensteinSymmetry.Part1.Representations

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! # Prescribed paths for Part 3 -/

section Part3Paths

variable (k : Type u) [Field k]

/-! ### 5.1 Vertex `c`, individual scalar units, index set `PathIdx`, and coordinate exchange -/

/-- The designated line vertex `c = 1` on the line (`p < c < t`, `z_c = m₀^26 ≥ 24`). -/
@[reducible] def cVertex : Vertex := .line ⟨1, by decide⟩

lemma cVertex_ne_p : cVertex ≠ .p := by decide

lemma level_p_lt_cVertex : level Vertex.p < level cVertex := by decide

lemma level_cVertex_lt_t : level cVertex < level Vertex.t := by decide

/-- Individual scalar-unit path `p → w` (`w ≠ p`) at label `label` and output coordinate `β`. -/
noncomputable def fromPUnit (w : Vertex) (hw : w ≠ .p) (label : Vertex) (β : CoordIdx m₀ w label) :
    PathPoly k m₀ .p w :=
  PathPoly.ofArrow (CArrow.kUnit (Vertex.level_p_lt_iff.mpr hw) ⟨label, .common (), β⟩)

lemma substPoly_fromPUnit (w : Vertex) (hw : w ≠ .p) (label : Vertex) (β : CoordIdx m₀ w label) :
    substPoly k (fromPUnit k w hw label β) =
      kUnitPathMat k (⟨label, .common (), β⟩ : KUnit m₀ .p w) := by
  simp [fromPUnit, substArrow]

/-- Individual scalar-unit path `u → t` (`u ≠ t`) at label `label` and input coordinate `α`. -/
noncomputable def toTUnit (u : Vertex) (hu : u ≠ .t) (label : Vertex) (α : CoordIdx m₀ u label) :
    PathPoly k m₀ u .t :=
  PathPoly.ofArrow (CArrow.kUnit (Vertex.level_lt_t_iff.mpr hu) ⟨label, α, .common ()⟩)

lemma substPoly_toTUnit (u : Vertex) (hu : u ≠ .t) (label : Vertex) (α : CoordIdx m₀ u label) :
    substPoly k (toTUnit k u hu label α) =
      kUnitPathMat k (⟨label, α, .common ()⟩ : KUnit m₀ u .t) := by
  simp [toTUnit, substArrow]

/-- The common-coordinate index set `I` over all physical vertices other than `p`. -/
abbrev PathIdx : Type := Σ v : { v : Vertex // v ≠ .p }, CommonIdx m₀ v.1

/-- The `22` special common basis indices in `HIdx m₀ = CommonIdx m₀ cVertex`. -/
noncomputable def specialH (idx : Fin 22) : HIdx m₀ :=
  (hIdxEquivPos m₀).symm (specialPosVec two_le_m₀ idx)

lemma specialH_injective : Function.Injective specialH :=
  (hIdxEquivPos m₀).symm.injective.comp (specialPosVec_injective two_le_m₀)

/-- Embed a special index `idx : Fin 22` at `cVertex` into `PathIdx`. -/
noncomputable def idxAtC (idx : Fin 22) : PathIdx :=
  ⟨⟨cVertex, cVertex_ne_p⟩, specialH idx⟩

lemma idxAtC_injective : Function.Injective idxAtC := by
  intro a b hab
  exact specialH_injective (eq_of_heq (Sigma.mk.inj_iff.mp hab).2)

noncomputable def idxExch : PathIdx := idxAtC spExch
noncomputable def idxX : PathIdx := idxAtC spX
/-- Exchanged physical `(vertex, coordinate)` pair for index `y : PathIdx` on old label `a`:
when `a ≠ p` and `y = idxExch`, uses the original extra coordinate at `a`; otherwise uses the
original common coordinate `y.2` at `y.1`. -/
noncomputable def physPair (y : PathIdx) (a : Vertex) :
    Σ v : { v : Vertex // v ≠ .p }, CoordIdx m₀ v.1 a :=
  if h : a ≠ .p ∧ y = idxExch then ⟨⟨a, h.1⟩, .extra rfl h.1⟩
  else ⟨y.1, .common y.2⟩

/-- Physical vertex of index `y : PathIdx` on old label `a`. -/
noncomputable def physVertex (y : PathIdx) (a : Vertex) : Vertex := (physPair y a).1.1

lemma physVertex_ne_p (y : PathIdx) (a : Vertex) : physVertex y a ≠ .p := (physPair y a).1.2

/-- Physical coordinate of index `y : PathIdx` on old label `a`. -/
noncomputable def physCoord (y : PathIdx) (a : Vertex) : CoordIdx m₀ (physVertex y a) a :=
  (physPair y a).2

lemma physPair_of_exch {y : PathIdx} {a : Vertex} (h : a ≠ .p ∧ y = idxExch) :
    physPair y a = ⟨⟨a, h.1⟩, .extra rfl h.1⟩ := by
  unfold physPair; split_ifs; rfl

lemma physPair_of_not_exch {y : PathIdx} {a : Vertex} (h : ¬ (a ≠ .p ∧ y = idxExch)) :
    physPair y a = ⟨y.1, .common y.2⟩ := by
  unfold physPair; split_ifs; rfl

/-! ### 5.2 Paths `g_{y, a}`, `E`, and `extraPath` -/

/-- Path `g_{y, a} : p → physVertex y a` giving the scalar unit from `p` at `physCoord y a`
on old label `a`. -/
noncomputable def gPath (y : PathIdx) (a : Vertex) : PathPoly k m₀ .p (physVertex y a) :=
  fromPUnit k (physVertex y a) (physVertex_ne_p y a) a (physCoord y a)

/-- Path `E : p → cVertex` giving the scalar units on all new extra coordinates (zero on label `p`). -/
noncomputable def ePath : PathPoly k m₀ .p cVertex :=
  ∑ a : { a : Vertex // a ≠ .p }, fromPUnit k cVertex cVertex_ne_p a.1 (.common (specialH spExch))

/-- Extra-definition path `Y_1 A_{0, h} : p → cVertex` for `e : ExtraDefIdx`, label `label`, `h : HIdx m₀`. -/
noncomputable def extraPath (e : ExtraDefIdx) (label : Vertex) (h : HIdx m₀) :
    PathPoly k m₀ .p cVertex :=
  PathPoly.comp
    (PathPoly.ofArrow (CArrow.step ⟨0, by decide⟩ (tagExtra e) rfl rfl))
    (PathPoly.ofArrow (CArrow.kUnit (Vertex.level_p_lt_iff.mpr (by decide))
      ((inFamFromP label ⟨0, by decide⟩).toKUnit m₀ h)))

lemma substPoly_extraPath (e : ExtraDefIdx) (label : Vertex) (h : HIdx m₀)
    (i j : Vertex) (γ : CoordIdx m₀ .p i) (β : CoordIdx m₀ cVertex j) :
    substPoly k (extraPath k e label h) i j γ β =
      if hi : i = label then
        match β with
        | .common h₂ => hi.symm ▸ opExtra k e label j (hIdxEquivPos m₀ h) (hIdxEquivPos m₀ h₂)
        | .extra _ _ => 0
      else 0 := by
  unfold extraPath
  rw [substPoly_comp, substPoly_ofArrow, substPoly_ofArrow]
  dsimp only [substArrow, PathMat.mul]
  rw [substTagOp_tagExtra]
  rw [Finset.sum_eq_single label]
  · refine (Finset.sum_eq_single (CoordIdx.common h : CoordIdx m₀ (.line ⟨0, by decide⟩) label) ?_ ?_).trans ?_
    · intro δ _ hδ
      have hK : kUnitPathMat k ((inFamFromP label ⟨0, by decide⟩).toKUnit m₀ h) i label γ δ = 0 := by
        unfold kUnitPathMat InFamIdx.toKUnit inFamFromP
        split_ifs with h1 h2 h3
        · exact absurd h3.2 hδ
        · rfl
        · rfl
        · rfl
      rw [hK, PathPoly.comp_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · by_cases hi : i = label
      · subst hi; simp only [↓reduceDIte]
        have hK : kUnitPathMat k ((inFamFromP i ⟨0, by decide⟩).toKUnit m₀ h) i i γ (.common h) =
            PathPoly.one i := by
          unfold kUnitPathMat InFamIdx.toKUnit inFamFromP
          simp only [↓reduceDIte]
          have hp_c : outsideCoordEquiv m₀ rfl i (CoordIdx.common () : CoordIdx 1 .p i) =
              (CoordIdx.common () : CoordIdx m₀ .p i) := rfl
          cases γ with
          | common u => cases u; rw [hp_c]; simp
          | extra _ hne => exact absurd rfl hne
        rw [hK, PathPoly.comp_one]
        cases β with
        | common h₂ => rfl
        | extra _ _ => rfl
      · simp only [hi, ↓reduceDIte]
        have hK : kUnitPathMat k ((inFamFromP label ⟨0, by decide⟩).toKUnit m₀ h) i label γ (.common h) = 0 := by
          simp [kUnitPathMat, InFamIdx.toKUnit, inFamFromP, hi]
        rw [hK, PathPoly.comp_zero]
  · intro r _ hr
    apply Finset.sum_eq_zero; intro δ _
    have hK : kUnitPathMat k ((inFamFromP label ⟨0, by decide⟩).toKUnit m₀ h) i r γ δ = 0 := by
      simp [kUnitPathMat, InFamIdx.toKUnit, inFamFromP, hr]
    rw [hK, PathPoly.comp_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-! ### 5.3 Placement helpers `placeArrow`, `TuplePath`, `placeTuple`, `placePoly` -/

/-- Place a single arrow `α : CArrow m₀ u w` at coordinate `specialH idx` at `cVertex`
from input label `u` to output label `w`. -/
noncomputable def placeArrow {u w : Vertex} (α : CArrow m₀ u w) (idx : Fin 22) :
    PathMat k m₀ .p cVertex :=
  fun i j _ β ↦
    if hi : i = u then
      if hj : j = w then
        if β = .common (specialH idx) then hi.symm ▸ hj.symm ▸ PathPoly.ofArrow α else 0
      else 0
    else 0

/-- A tuple of paths from `p` to every vertex `w : Vertex` (for `f_y` with mixed targets). -/
abbrev TuplePath : Type u := ∀ w : Vertex, PathPoly k m₀ .p w

/-- Embed a single path `P : PathPoly k m₀ .p w` into `TuplePath k`. -/
noncomputable def TuplePath.single (w : Vertex) (P : PathPoly k m₀ .p w) : TuplePath k :=
  fun j ↦ if hj : j = w then hj ▸ P else 0

/-- Place a tuple `f : TuplePath k` at coordinate `specialH idx` at `cVertex` with input label `p`
(`f[y]` notation from Part 3). -/
noncomputable def placeTuple (f : TuplePath k) (idx : Fin 22) : PathMat k m₀ .p cVertex :=
  fun i j _ β ↦
    if hi : i = .p then
      if β = .common (specialH idx) then hi.symm ▸ f j else 0
    else 0

/-- Place a single path `P : PathPoly k m₀ .p w` at coordinate `specialH idx` at `cVertex`. -/
noncomputable def placePoly {w : Vertex} (P : PathPoly k m₀ .p w) (idx : Fin 22) :
    PathMat k m₀ .p cVertex :=
  placeTuple k (TuplePath.single k w P) idx

lemma placeTuple_zero (idx : Fin 22) : placeTuple k 0 idx = 0 := by
  funext i j γ β; by_cases hi : i = .p
  · subst hi; simp [placeTuple]
  · simp [placeTuple, hi]

lemma placeTuple_add (f g : TuplePath k) (idx : Fin 22) :
    placeTuple k (f + g) idx = placeTuple k f idx + placeTuple k g idx := by
  funext i j γ β; by_cases hi : i = .p
  · subst hi; by_cases hβ : β = .common (specialH idx) <;> simp [placeTuple, hβ]
  · simp [placeTuple, hi]

lemma placeTuple_smul (c : k) (f : TuplePath k) (idx : Fin 22) :
    placeTuple k (c • f) idx = c • placeTuple k f idx := by
  funext i j γ β; by_cases hi : i = .p
  · subst hi; by_cases hβ : β = .common (specialH idx) <;> simp [placeTuple, hβ]
  · simp [placeTuple, hi]

/-! ### 5.4 Operator evaluation lemmas (`moveOpMat`, `projStar`, `opPathRow`, `opERow`) -/

lemma ofUniformPosMat_moveOpMat_mul_of_posZero (idx : Fin 22) (T : CommonOp k)
    (i j : Vertex) (x z : PosVec m₀) (hT : ∀ y, y ≠ posZero m₀_pos → T i j x y = 0) :
    ((CommonOp.ofUniformPosMat (k := k) (moveOpMat two_le_m₀ idx) * T : CommonOp k) i j x z) =
      if z = specialPosVec two_le_m₀ idx then T i j x (posZero m₀_pos) else 0 := by
  rw [CommonOp.ofUniformPosMat_mul_left, Finset.sum_eq_single (posZero m₀_pos)]
  · rw [moveOpMat_apply_posZero]
    split_ifs <;> simp
  · intro y _ hy; rw [hT y hy, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_ofUniformPosMat_projStar (T : CommonOp k) (i j : Vertex) (x z : PosVec m₀) :
    ((T * CommonOp.ofUniformPosMat (k := k) (projStar m₀_pos) : CommonOp k) i j x z) =
      if x = posZero m₀_pos then T i j (posZero m₀_pos) z else 0 := by
  rw [CommonOp.mul_ofUniformPosMat_right, Finset.sum_eq_single (posZero m₀_pos)]
  · by_cases hx : x = posZero m₀_pos
    · subst hx; simp [projStar, projZeroSet, posZero]
    · have h0 : projStar (k := k) m₀_pos (posZero m₀_pos) x = 0 := by
        simp [projStar, projZeroSet, Ne.symm hx]
      simp [hx, h0]
  · intro y _ hy
    have h0 : projStar (k := k) m₀_pos y x = 0 := by
      unfold projStar projZeroSet
      rw [Matrix.diagonal_apply]
      split_ifs with hxy hall
      · exact absurd (funext fun p ↦ hall p (Finset.mem_univ p)) hy
      · rfl
      · rfl
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma opPathRow_apply (idx : Fin 22) (e : ExtraDefIdx) (label : Vertex)
    (i j : Vertex) (x z : PosVec m₀) :
    opPathRow k idx (tagExtra e) label i j x z =
      if hi : i = .p then
        if hj : j = cVertex then
          if z = specialPosVec two_le_m₀ idx then
            hi.symm ▸ hj.symm ▸ extraPath k e label ((hIdxEquivPos m₀).symm x)
          else 0
        else 0
      else 0 := by
  unfold opPathRow
  let s0 : Fin 12 := ⟨0, by decide⟩
  set yTag := tagExtra e
  have hF2 : ∀ u : PosVec m₀,
      ((CommonOp.ofUniformPosMat (k := k) (posF m₀_pos (slotPos1 s0) yTag.1) *
        CommonOp.ofUniformPosMat (k := k) (posF m₀_pos (slotPos2 s0) yTag.2) *
        opStep k (.singleton s0) * opRow k (inFamFromP label ⟨0, by decide⟩) : CommonOp k) i j x u) =
        if hi : i = .p then
          if hj : j = cVertex then
            if u = posZero m₀_pos then
              hi.symm ▸ hj.symm ▸ extraPath k e label ((hIdxEquivPos m₀).symm x)
            else 0
          else 0
        else 0 := fun u ↦ by
    exact step_row_entry k s0 (inFamFromP label ⟨0, by decide⟩).base yTag i j x u
  have hassoc :
      CommonOp.ofUniformPosMat (k := k) (moveOpMat two_le_m₀ idx) *
        CommonOp.ofUniformPosMat (posF m₀_pos (slotPos1 s0) yTag.1) *
        CommonOp.ofUniformPosMat (posF m₀_pos (slotPos2 s0) yTag.2) *
        opStep k (.singleton s0) * opRow k (inFamFromP label ⟨0, by decide⟩) =
      CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ idx) *
        (CommonOp.ofUniformPosMat (posF m₀_pos (slotPos1 s0) yTag.1) *
          CommonOp.ofUniformPosMat (posF m₀_pos (slotPos2 s0) yTag.2) *
          opStep k (.singleton s0) * opRow k (inFamFromP label ⟨0, by decide⟩)) := by
    simp only [_root_.mul_assoc]
  rw [hassoc, ofUniformPosMat_moveOpMat_mul_of_posZero k idx _ i j x z]
  · rw [hF2 (posZero m₀_pos)]
    by_cases hi : i = .p
    · subst hi; by_cases hj : j = cVertex
      · subst hj; by_cases hz : z = specialPosVec two_le_m₀ idx <;> simp [hz]
      · simp [hj]
    · simp [hi]
  · intro u hu; rw [hF2 u]; simp [hu]

lemma opERow_apply (i j : Vertex) (x z : PosVec m₀) :
    opERow k i j x z =
      if hi : i = .p then
        if hj : j = cVertex then
          if x = posZero m₀_pos ∧ z = posZero m₀_pos then hi.symm ▸ hj.symm ▸ ePath k else 0
        else 0
      else 0 := by
  unfold opERow
  simp only [Finset.sum_apply]
  have hterm : ∀ a : { a : Vertex // a ≠ .p },
      ((opRow k (inFamFromP a.1 ⟨1, by decide⟩) *
        CommonOp.ofUniformPosMat (k := k) (moveOpMat two_le_m₀ spExch) *
        CommonOp.ofUniformPosMat (k := k) (projStar m₀_pos) : CommonOp k) i j x z) =
        if hi : i = .p then
          if hj : j = cVertex then
            if x = posZero m₀_pos ∧ z = posZero m₀_pos then
              hi.symm ▸ hj.symm ▸ fromPUnit k cVertex cVertex_ne_p a.1 (.common (specialH spExch))
            else 0
          else 0
        else 0 := fun a ↦ by
    rw [mul_ofUniformPosMat_projStar]
    by_cases hx : x = posZero m₀_pos
    · subst hx; simp only [↓reduceIte, true_and]
      rw [CommonOp.mul_ofUniformPosMat_right, Finset.sum_eq_single (specialPosVec two_le_m₀ spExch)]
      · rw [moveOpMat_apply_posZero]; simp only [↓reduceIte, one_smul]
        unfold opRow inFamFromP fromPUnit InFamIdx.toKUnit specialH
        by_cases hi : i = .p
        · subst hi; by_cases hj : j = cVertex
          · subst hj; by_cases hz : z = posZero m₀_pos
            · subst hz; simp only [cVertex, ↓reduceDIte, ↓reduceIte]; rfl
            · simp [cVertex, hz]
          · simp [cVertex] at hj ⊢; simp [hj]
        · simp [hi]
      · intro y _ hy; rw [moveOpMat_apply_posZero]; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hx]
  simp_rw [hterm]
  by_cases hi : i = .p
  · subst hi; by_cases hj : j = cVertex
    · subst hj; by_cases hxz : x = posZero m₀_pos ∧ z = posZero m₀_pos
      · simp [hxz, ePath]
      · simp [hxz]
    · simp [hj]
  · simp [hi]

/-! ### 5.5 Paths `q_α` for every arrow `α` of `CQuiver m₀` -/

/-- Classify every arrow `α : CArrow m₀ u w` into its family `fam : QFamIdx` and index `h : HIdx m₀`. -/
noncomputable def qFamOfArrow {u w : Vertex} : CArrow m₀ u w → QFamIdx × HIdx m₀
  | .kUnit hlt e =>
      match KUnitClass.ofKUnit hlt e with
      | .scalar s => (Sum.inl (Sum.inl s), hZero m₀_pos)
      | .inFam f h => (Sum.inl (Sum.inr f), h)
      | .outFam f h => (Sum.inr (Sum.inl f), h)
  | .step a y _ _ => (Sum.inr (Sum.inr a), (hIdxEquivPos m₀).symm (slotOnlyPosVec a y))

lemma qFamOfArrow_srcLabel {u w : Vertex} (α : CArrow m₀ u w) :
    (qFamOfArrow α).1.srcLabel = u := by
  cases α with
  | kUnit hlt e =>
    have hsrc := KUnitClass.ofKUnit_src hlt e
    dsimp only [qFamOfArrow]
    cases hc : KUnitClass.ofKUnit hlt e with
    | scalar s => rw [hc] at hsrc; exact hsrc
    | inFam f h => rw [hc] at hsrc; exact hsrc
    | outFam f h => rw [hc] at hsrc; exact hsrc
  | step a y hv _ =>
    dsimp only [qFamOfArrow, QFamIdx.srcLabel]; exact hv.symm

/-- Prescribed path `q_α : p → cVertex` for every arrow `α : CArrow m₀ u w`. -/
noncomputable def qPath {u w : Vertex} (α : CArrow m₀ u w) : PathPoly k m₀ .p cVertex :=
  extraPath k (.qOp (qFamOfArrow α).1) u (qFamOfArrow α).2

/-- **Requirement 1 of Part 3:** `F(q_α)` has entry `α` at coordinate `x` (`spX`) on its own
input and output labels `(u, w)`, and `0` everywhere else! -/
theorem substPoly_qPath {u w : Vertex} (α : CArrow m₀ u w) :
    substPoly k (qPath k α) = placeArrow k α spX := by
  have hz : hIdxEquivPos m₀ (hZero m₀_pos) = posZero m₀_pos := by
    funext p; simp [hIdxEquivPos, hZero, posZero]; split_ifs <;> rfl
  rcases α with ⟨hlt, e⟩ | ⟨a, y, rfl, rfl⟩
  · funext i j γ β
    unfold qPath placeArrow
    rw [substPoly_extraPath]
    by_cases hi : i = u
    · subst hi; simp only [↓reduceDIte]
      cases β with
      | extra _ _ => simp
      | common h₂ =>
        have hspec_iff : (CoordIdx.common h₂ : CoordIdx m₀ cVertex j) = .common (specialH spX) ↔
            hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ spX := by
          constructor
          · intro h; cases h; simp [specialH]
          · intro h; exact congrArg CoordIdx.common ((hIdxEquivPos m₀).injective (by simpa [specialH] using h))
        have h1eq := KUnitClass.ofKUnit_toKUnit hlt e
        have hsrc := KUnitClass.ofKUnit_src hlt e
        have htgt := KUnitClass.ofKUnit_tgt hlt e
        dsimp only [qFamOfArrow]
        generalize hc : KUnitClass.ofKUnit hlt e = c
        rw [hc] at h1eq hsrc htgt
        cases c with
        | scalar s =>
          dsimp only [KUnitClass.src, KUnitClass.tgt, KUnitClass.toKUnit] at h1eq hsrc htgt
          subst hsrc; subst htgt
          have he : s.toKUnit m₀ = e := eq_of_heq h1eq
          subst he
          dsimp only [opExtra]
          rw [_root_.mul_assoc, ofUniformPosMat_moveOpMat_mul_of_posZero]
          · rw [mul_ofUniformPosMat_projStar, hz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            by_cases hj : j = s.tgt
            · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ spX
              · simp [opScalar, hsp, hspec_iff.mpr hsp]
              · simp [hsp, (mt hspec_iff.mp) hsp]
            · simp [opScalar, hj]
          · intro y hy; rw [mul_ofUniformPosMat_projStar, hz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            simp [opScalar, Ne.symm hy]
        | inFam f h =>
          dsimp only [KUnitClass.src, KUnitClass.tgt, KUnitClass.toKUnit] at h1eq hsrc htgt
          subst hsrc; subst htgt
          have he : f.toKUnit m₀ h = e := eq_of_heq h1eq
          subst he
          dsimp only [opExtra]
          rw [ofUniformPosMat_moveOpMat_mul_of_posZero]
          · by_cases hj : j = .line f.a
            · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ spX
              · simp [opRow, hsp, hspec_iff.mpr hsp]
              · simp [hsp, (mt hspec_iff.mp) hsp]
            · simp [opRow, hj]
          · intro y hy; simp [opRow, hy]
        | outFam f h =>
          dsimp only [KUnitClass.src, KUnitClass.tgt, KUnitClass.toKUnit] at h1eq hsrc htgt
          subst hsrc; subst htgt
          have he : f.toKUnit m₀ h = e := eq_of_heq h1eq
          subst he
          dsimp only [opExtra]
          rw [ofUniformPosMat_moveOpMat_mul_of_posZero]
          · rw [CommonOp.transposeUpTo_26]
            by_cases hj : j = f.base.w.1
            · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ spX
              · simp [opCol, hsp, hspec_iff.mpr hsp]
              · simp [hsp, (mt hspec_iff.mp) hsp]
            · simp [opCol, hj]
          · intro y hy; rw [CommonOp.transposeUpTo_26]; simp [opCol, hy]
    · simp [hi]
  · funext i j γ β
    unfold qPath placeArrow
    rw [substPoly_extraPath]
    by_cases hi : i = .line a.castSucc
    · subst hi; simp only [↓reduceDIte]
      cases β with
      | extra _ _ => simp
      | common h₂ =>
        have hspec_iff : (CoordIdx.common h₂ : CoordIdx m₀ cVertex j) = .common (specialH spX) ↔
            hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ spX := by
          constructor
          · intro h; cases h; simp [specialH]
          · intro h; exact congrArg CoordIdx.common ((hIdxEquivPos m₀).injective (by simpa [specialH] using h))
        dsimp only [qFamOfArrow, opExtra]
        rw [ofUniformPosMat_moveOpMat_mul_of_posZero]
        · rw [CommonOp.transposeUpTo_26, mul_ofUniformPosMat_projStar,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Equiv.apply_symm_apply]
          by_cases hj : j = .line a.succ
          · subst hj
            have hact : opStep k (.singleton a) (.line a.castSucc) (.line a.succ)
                (posZero m₀_pos) (slotOnlyPosVec a y) =
                PathPoly.ofArrow (CArrow.step a y rfl rfl) := by
              rw [opStep_singleton_apply k a (posZero m₀_pos) (slotOnlyPosVec a y)
                (fun _ _ ↦ rfl) (fun p hp ↦ slotOnlyPosVec_apply_off a y hp)]
              have htag : (slotOnlyPosVec a y (slotPos1 a), slotOnlyPosVec a y (slotPos2 a)) = y := by
                apply Prod.ext <;> simp [slotOnlyPosVec, slotPos1_ne_slotPos2]
              rw [htag]
            by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ spX
            · simp [hact, hsp, hspec_iff.mpr hsp]
            · simp [hsp, (mt hspec_iff.mp) hsp]
          · have hne : j ≠ (StepInterval.singleton a).tgt := by
              intro h; apply hj; rw [h]; simp [StepInterval.singleton, StepInterval.tgt]
              exact Fin.ext (by simp)
            have hop0 : opStep k (.singleton a) (.line a.castSucc) j (posZero m₀_pos)
                (slotOnlyPosVec a y) = 0 := by unfold opStep; simp [hne]
            simp [hop0, hj]
        · intro v hv; rw [CommonOp.transposeUpTo_26, mul_ofUniformPosMat_projStar]; simp [hv]
    · simp [hi]

/-! ### 5.6 Side generators `lrScalarPath`, `lrEPath`, `lrQPath`, `lrGPath` and `exists_side_path` -/

/-- Basis path for `(a = 1, f = 0)` on `side : Side`. -/
noncomputable def lrScalarPath (side : Side) : PathPoly k m₀ .p cVertex :=
  extraPath k (.lrScalar side) .p (hZero m₀_pos)

lemma substPoly_lrScalarPath (side : Side) :
    substPoly k (lrScalarPath k side) =
      placePoly k (lrScalarPath k side) (spBSelf side) +
        (placePoly k (PathPoly.one .p) (spSSelf side) - placePoly k (ePath k) (spBOther side)) := by
  have hz : hIdxEquivPos m₀ (hZero m₀_pos) = posZero m₀_pos := by
    funext p; simp [hIdxEquivPos, hZero, posZero]; split_ifs <;> rfl
  funext i j γ β
  unfold lrScalarPath
  rw [substPoly_extraPath]
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hi : i = .p
  · subst hi; simp only [↓reduceDIte]
    cases β with
    | extra _ _ => simp [placePoly, placeTuple]
    | common h₂ =>
      have hsp_iff : ∀ idx : Fin 22,
          (CoordIdx.common h₂ : CoordIdx m₀ cVertex j) = .common (specialH idx) ↔
            hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ idx := fun idx ↦ by
        constructor
        · intro h; cases h; simp [specialH]
        · intro h; exact congrArg CoordIdx.common ((hIdxEquivPos m₀).injective (by simpa [specialH] using h))
      dsimp only [opExtra]
      simp only [Pi.add_apply, Pi.sub_apply]
      have h1 : opPathRow k (spBSelf side) (tagExtra (.lrScalar side)) .p .p j
            (hIdxEquivPos m₀ (hZero m₀_pos)) (hIdxEquivPos m₀ h₂) =
          placePoly k (extraPath k (.lrScalar side) .p (hZero m₀_pos)) (spBSelf side) .p j γ (.common h₂) := by
        rw [opPathRow_apply]
        by_cases hj : j = cVertex
        · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spBSelf side)
          · simp [placePoly, placeTuple, TuplePath.single, hsp, (hsp_iff _).mpr hsp]
          · simp [placePoly, placeTuple, hsp, (mt (hsp_iff _).mp) hsp]
        · simp [placePoly, placeTuple, TuplePath.single, hj]
      have h2 : ((CommonOp.ofUniformPosMat (k := k) (moveOpMat two_le_m₀ (spSSelf side)) *
            CommonOp.ofUniformPosMat (k := k) (projStar m₀_pos) *
            CommonOp.ofPosMat (k := k) (fun v ↦ if Vertex.p = v then 1 else 0) : CommonOp k) .p j
            (hIdxEquivPos m₀ (hZero m₀_pos)) (hIdxEquivPos m₀ h₂)) =
          placePoly k (PathPoly.one .p) (spSSelf side) .p j γ (.common h₂) := by
        rw [_root_.mul_assoc, ofUniformPosMat_moveOpMat_mul_of_posZero]
        · rw [CommonOp.mul_ofPosMat_right, Finset.sum_eq_single (posZero m₀_pos)]
          · rw [hz]; simp only [↓reduceIte, Matrix.one_apply_eq, one_smul]
            by_cases hj : j = .p
            · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spSSelf side)
              · simp [CommonOp.ofUniformPosMat, CommonOp.ofPosMat, projStar, projZeroSet, posZero,
                  placePoly, placeTuple, TuplePath.single, hsp, (hsp_iff _).mpr hsp]
              · simp [placePoly, placeTuple, hsp, (mt (hsp_iff _).mp) hsp]
            · simp [CommonOp.ofUniformPosMat, CommonOp.ofPosMat, placePoly, placeTuple, TuplePath.single,
                Ne.symm hj, hj]
          · intro u _ hu; rw [hz]; simp [Matrix.one_apply_ne hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u hu
          rw [CommonOp.mul_ofPosMat_right]
          apply Finset.sum_eq_zero; intro v _
          by_cases hj : j = .p
          · subst hj
            have h0 : projStar (k := k) m₀_pos u v = 0 := by
              unfold projStar projZeroSet
              rw [Matrix.diagonal_apply]
              split_ifs with huv hall
              · exact absurd (funext fun p ↦ hall p (Finset.mem_univ p)) hu
              · rfl
              · rfl
            simp [CommonOp.ofUniformPosMat, CommonOp.ofPosMat, h0]
          · simp [CommonOp.ofUniformPosMat, CommonOp.ofPosMat, Ne.symm hj]
      have h3 : ((CommonOp.ofUniformPosMat (k := k) (moveOpMat two_le_m₀ (spBOther side)) * opERow k :
            CommonOp k) .p j (hIdxEquivPos m₀ (hZero m₀_pos)) (hIdxEquivPos m₀ h₂)) =
          placePoly k (ePath k) (spBOther side) .p j γ (.common h₂) := by
        rw [ofUniformPosMat_moveOpMat_mul_of_posZero]
        · rw [opERow_apply, hz]
          by_cases hj : j = cVertex
          · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spBOther side)
            · simp [placePoly, placeTuple, TuplePath.single, hsp, (hsp_iff _).mpr hsp]
            · simp [placePoly, placeTuple, hsp, (mt (hsp_iff _).mp) hsp]
          · simp [placePoly, placeTuple, TuplePath.single, hj]
        · intro u hu; rw [opERow_apply]; simp [hu]
      rw [h1, h2, h3, add_sub_assoc]
  · simp [placePoly, placeTuple, hi]

/-- Basis path for `(a = 0, f_y = E)` on `side : Side` and `y : Fin 16`. -/
noncomputable def lrEPath (side : Side) (y : Fin 16) : PathPoly k m₀ .p cVertex :=
  extraPath k (.lrE side y) .p (hZero m₀_pos)

lemma substPoly_lrEPath (side : Side) (y : Fin 16) :
    substPoly k (lrEPath k side y) =
      placePoly k (lrEPath k side y) (spBSelf side) + placePoly k (ePath k) (spD y) := by
  have hz : hIdxEquivPos m₀ (hZero m₀_pos) = posZero m₀_pos := by
    funext p; simp [hIdxEquivPos, hZero, posZero]; split_ifs <;> rfl
  funext i j γ β
  unfold lrEPath
  rw [substPoly_extraPath]
  simp only [Pi.add_apply]
  by_cases hi : i = .p
  · subst hi; simp only [↓reduceDIte]
    cases β with
    | extra _ _ => simp [placePoly, placeTuple]
    | common h₂ =>
      have hsp_iff : ∀ idx : Fin 22,
          (CoordIdx.common h₂ : CoordIdx m₀ cVertex j) = .common (specialH idx) ↔
            hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ idx := fun idx ↦ by
        constructor
        · intro h; cases h; simp [specialH]
        · intro h; exact congrArg CoordIdx.common ((hIdxEquivPos m₀).injective (by simpa [specialH] using h))
      dsimp only [opExtra]
      simp only [Pi.add_apply]
      congr 1
      · rw [opPathRow_apply]
        by_cases hj : j = cVertex
        · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spBSelf side)
          · simp [placePoly, placeTuple, TuplePath.single, hsp, (hsp_iff _).mpr hsp]
          · simp [placePoly, placeTuple, hsp, (mt (hsp_iff _).mp) hsp]
        · simp [placePoly, placeTuple, TuplePath.single, hj]
      · rw [ofUniformPosMat_moveOpMat_mul_of_posZero]
        · rw [opERow_apply, hz]
          by_cases hj : j = cVertex
          · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spD y)
            · simp [placePoly, placeTuple, TuplePath.single, hsp, (hsp_iff _).mpr hsp]
            · simp [placePoly, placeTuple, hsp, (mt (hsp_iff _).mp) hsp]
          · simp [placePoly, placeTuple, TuplePath.single, hj]
        · intro u hu; rw [opERow_apply]; simp [hu]
  · simp [placePoly, placeTuple, hi]

/-- Basis path for `(a = 0, f_y = q_α)` on `side : Side`, `y : Fin 16`, and arrow `α`. -/
noncomputable def lrQPath (side : Side) (y : Fin 16) {u w : Vertex} (α : CArrow m₀ u w) :
    PathPoly k m₀ .p cVertex :=
  extraPath k (.lrQ side y (qFamOfArrow α).1) .p (qFamOfArrow α).2

lemma substPoly_lrQPath (side : Side) (y : Fin 16) {u w : Vertex} (α : CArrow m₀ u w) :
    substPoly k (lrQPath k side y α) =
      placePoly k (lrQPath k side y α) (spBSelf side) + placePoly k (qPath k α) (spD y) := by
  funext i j γ β
  unfold lrQPath
  rw [substPoly_extraPath]
  simp only [Pi.add_apply]
  by_cases hi : i = .p
  · subst hi; simp only [↓reduceDIte]
    cases β with
    | extra _ _ => simp [placePoly, placeTuple]
    | common h₂ =>
      have hsp_iff : ∀ idx : Fin 22,
          (CoordIdx.common h₂ : CoordIdx m₀ cVertex j) = .common (specialH idx) ↔
            hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ idx := fun idx ↦ by
        constructor
        · intro h; cases h; simp [specialH]
        · intro h; exact congrArg CoordIdx.common ((hIdxEquivPos m₀).injective (by simpa [specialH] using h))
      dsimp only [opExtra]
      simp only [Pi.add_apply]
      congr 1
      · rw [opPathRow_apply]
        by_cases hj : j = cVertex
        · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spBSelf side)
          · simp [placePoly, placeTuple, TuplePath.single, hsp, (hsp_iff _).mpr hsp]
          · simp [placePoly, placeTuple, hsp, (mt (hsp_iff _).mp) hsp]
        · simp [placePoly, placeTuple, TuplePath.single, hj]
      · rw [opPathRow_apply, qFamOfArrow_srcLabel α]
        by_cases hj : j = cVertex
        · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spD y)
          · simp [qPath, placePoly, placeTuple, TuplePath.single, hsp, (hsp_iff _).mpr hsp]
          · simp [placePoly, placeTuple, hsp, (mt (hsp_iff _).mp) hsp]
        · simp [placePoly, placeTuple, TuplePath.single, hj]
  · simp [placePoly, placeTuple, hi]

/-- Classify any non-`p` coordinate `(w, a, β)` into its `GFamIdx` and `HIdx m₀` for `g_{z, a}`. -/
noncomputable def gFamOfCoord :
    (w : Vertex) → w ≠ .p → (a : Vertex) → CoordIdx m₀ w a → GFamIdx × HIdx m₀
  | .p, hw, _, _ => absurd rfl hw
  | .o, _, a, β => (.pOutside ⟨.o, Or.inl rfl⟩ a ((outsideCoordEquiv m₀ rfl a).symm β), hZero m₀_pos)
  | .q, _, a, β => (.pOutside ⟨.q, Or.inr (Or.inl rfl)⟩ a ((outsideCoordEquiv m₀ rfl a).symm β), hZero m₀_pos)
  | .t, _, a, β => (.pOutside ⟨.t, Or.inr (Or.inr rfl)⟩ a ((outsideCoordEquiv m₀ rfl a).symm β), hZero m₀_pos)
  | .line b, _, a, .common h => (.pInH a b, h)
  | .line b, _, _, .extra _ _ => (.pExtra b, hZero m₀_pos)

/-- Basis path for `(a = 0, f_y = g_{z, a})` on `side : Side`, `y : Fin 16`, `z : PathIdx`, `a : Vertex`. -/
noncomputable def lrGPath (side : Side) (y : Fin 16) (z : PathIdx) (a : Vertex) :
    PathPoly k m₀ .p cVertex :=
  let p := gFamOfCoord (physVertex z a) (physVertex_ne_p z a) a (physCoord z a)
  extraPath k (.lrG side y p.1) .p p.2

lemma substPoly_lrGPath (side : Side) (y : Fin 16) (z : PathIdx) (a : Vertex) :
    substPoly k (lrGPath k side y z a) =
      placePoly k (lrGPath k side y z a) (spBSelf side) + placePoly k (gPath k z a) (spD y) := by
  have hz : hIdxEquivPos m₀ (hZero m₀_pos) = posZero m₀_pos := by
    funext p; simp [hIdxEquivPos, hZero, posZero]; split_ifs <;> rfl
  have hp_common : ∀ (v : Vertex),
      outsideCoordEquiv m₀ rfl v (CoordIdx.common () : CoordIdx 1 .p v) =
        (CoordIdx.common () : CoordIdx m₀ .p v) := fun _ ↦ rfl
  suffices hgen : ∀ (a w : Vertex) (hw : w ≠ .p) (β : CoordIdx m₀ w a),
      let p := gFamOfCoord w hw a β
      substPoly k (extraPath k (.lrG side y p.1) .p p.2) =
        placePoly k (extraPath k (.lrG side y p.1) .p p.2) (spBSelf side) +
          placePoly k (fromPUnit k w hw a β) (spD y) from
    hgen a (physVertex z a) (physVertex_ne_p z a) (physCoord z a)
  intro a w hw β
  have hmain : ∀ (a w : Vertex) (hw : w ≠ .p) (β : CoordIdx m₀ w a) (fam : GFamIdx) (h : HIdx m₀)
      (hW : ∀ (j : Vertex) (h₂ : HIdx m₀),
        ((match fam with
          | .pOutside w' i' β' =>
              have hwOut : w'.1.isOutside = true := by
                rcases w'.2 with h1 | h1 | h1 <;> simp [h1, Vertex.isOutside, Vertex.isLine]
              have hlt : level Vertex.p < level w'.1 := by
                rcases w'.2 with h1 | h1 | h1 <;> simp [h1, Vertex.level]
              let s : ScalarArrowIdx := .outside ⟨.p, rfl⟩ ⟨w'.1, hwOut⟩ hlt i' (.common ()) β'
              CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ (spD y)) *
                opScalar k s * CommonOp.ofUniformPosMat (projStar m₀_pos)
          | .pExtra a' =>
              let s : ScalarArrowIdx := .extraIn ⟨.p, Or.inl rfl⟩ a'
              CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ (spD y)) *
                opScalar k s * CommonOp.ofUniformPosMat (projStar m₀_pos)
          | .pInH i' a' =>
              CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ (spD y)) * opRow k (inFamFromP i' a')) :
          CommonOp k) .p j (hIdxEquivPos m₀ h) (hIdxEquivPos m₀ h₂) =
        if hj : j = w then
          if hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spD y) then
            hj ▸ fromPUnit k w hw a β
          else 0
        else 0),
      substPoly k (extraPath k (.lrG side y fam) .p h) =
        placePoly k (extraPath k (.lrG side y fam) .p h) (spBSelf side) +
          placePoly k (fromPUnit k w hw a β) (spD y) := by
    intro a w hw β fam h hW
    funext i j γ δ
    rw [substPoly_extraPath]
    simp only [Pi.add_apply]
    by_cases hi : i = .p
    · subst hi; simp only [↓reduceDIte]
      cases δ with
      | extra _ _ => simp [placePoly, placeTuple]
      | common h₂ =>
        have hsp_iff : ∀ idx : Fin 22,
            (CoordIdx.common h₂ : CoordIdx m₀ cVertex j) = .common (specialH idx) ↔
              hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ idx := fun idx ↦ by
          constructor
          · intro h'; cases h'; simp [specialH]
          · intro h'; exact congrArg CoordIdx.common ((hIdxEquivPos m₀).injective (by simpa [specialH] using h'))
        dsimp only [opExtra]
        simp only [Pi.add_apply]
        congr 1
        · rw [opPathRow_apply]
          by_cases hj : j = cVertex
          · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spBSelf side)
            · simp [placePoly, placeTuple, TuplePath.single, hsp, (hsp_iff _).mpr hsp]
            · simp [placePoly, placeTuple, hsp, (mt (hsp_iff _).mp) hsp]
          · simp [placePoly, placeTuple, TuplePath.single, hj]
        · trans (if hj : j = w then
              if hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spD y) then
                hj ▸ fromPUnit k w hw a β else 0
              else 0)
          · cases fam <;> exact hW j h₂
          by_cases hj : j = w
          · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spD y)
            · simp [placePoly, placeTuple, TuplePath.single, hsp, (hsp_iff _).mpr hsp]
            · simp [placePoly, placeTuple, hsp, (mt (hsp_iff _).mp) hsp]
          · simp [placePoly, placeTuple, TuplePath.single, hj]
    · simp [placePoly, placeTuple, hi]
  cases w with
  | p => exact absurd rfl hw
  | o =>
    refine hmain a .o hw β _ _ fun j h₂ ↦ ?_
    dsimp only [gFamOfCoord]
    rw [_root_.mul_assoc, ofUniformPosMat_moveOpMat_mul_of_posZero]
    · rw [mul_ofUniformPosMat_projStar, hz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      by_cases hj : j = .o
      · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spD y)
        · simp only [opScalar, ScalarArrowIdx.toKUnit, fromPUnit, ↓reduceDIte, ↓reduceIte, hsp,
            hp_common, Equiv.apply_symm_apply]
        · simp [hsp]
      · simp [opScalar, hj]
    · intro u hu; rw [mul_ofUniformPosMat_projStar, hz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp [opScalar, Ne.symm hu]
  | q =>
    refine hmain a .q hw β _ _ fun j h₂ ↦ ?_
    dsimp only [gFamOfCoord]
    rw [_root_.mul_assoc, ofUniformPosMat_moveOpMat_mul_of_posZero]
    · rw [mul_ofUniformPosMat_projStar, hz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      by_cases hj : j = .q
      · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spD y)
        · simp only [opScalar, ScalarArrowIdx.toKUnit, fromPUnit, ↓reduceDIte, ↓reduceIte, hsp,
            hp_common, Equiv.apply_symm_apply]
        · simp [hsp]
      · simp [opScalar, hj]
    · intro u hu; rw [mul_ofUniformPosMat_projStar, hz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp [opScalar, Ne.symm hu]
  | t =>
    refine hmain a .t hw β _ _ fun j h₂ ↦ ?_
    dsimp only [gFamOfCoord]
    rw [_root_.mul_assoc, ofUniformPosMat_moveOpMat_mul_of_posZero]
    · rw [mul_ofUniformPosMat_projStar, hz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      by_cases hj : j = .t
      · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spD y)
        · simp only [opScalar, ScalarArrowIdx.toKUnit, fromPUnit, ↓reduceDIte, ↓reduceIte, hsp,
            hp_common, Equiv.apply_symm_apply]
        · simp [hsp]
      · simp [opScalar, hj]
    · intro u hu; rw [mul_ofUniformPosMat_projStar, hz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp [opScalar, Ne.symm hu]
  | line b =>
    rcases β with h | ⟨rfl, hbp⟩
    · refine hmain a (.line b) hw (.common h) _ _ fun j h₂ ↦ ?_
      dsimp only [gFamOfCoord]
      rw [ofUniformPosMat_moveOpMat_mul_of_posZero]
      · by_cases hj : j = .line b
        · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spD y)
          · simp only [opRow, inFamFromP, InFamIdx.toKUnit, fromPUnit, ↓reduceDIte, ↓reduceIte, hsp,
              hp_common]
            exact congrArg (fun h' : HIdx m₀ ↦
              PathPoly.ofArrow (CArrow.kUnit (Vertex.level_p_lt_iff.mpr hw)
                (⟨a, .common (), .common h'⟩ : KUnit m₀ .p (.line b))))
              ((hIdxEquivPos m₀).symm_apply_apply h)
          · simp [hsp]
        · simp [opRow, hj]
      · intro u hu; simp [opRow, hu]
    · refine hmain (.line b) (.line b) hw (.extra rfl hbp) _ _ fun j h₂ ↦ ?_
      dsimp only [gFamOfCoord]
      rw [_root_.mul_assoc, ofUniformPosMat_moveOpMat_mul_of_posZero]
      · rw [mul_ofUniformPosMat_projStar, hz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        by_cases hj : j = .line b
        · subst hj; by_cases hsp : hIdxEquivPos m₀ h₂ = specialPosVec two_le_m₀ (spD y)
          · simp only [opScalar, ScalarArrowIdx.toKUnit, fromPUnit, ↓reduceDIte, ↓reduceIte, hsp]
            rfl
          · simp [hsp]
        · simp [opScalar, hj]
      · intro u hu; rw [mul_ofUniformPosMat_projStar, hz, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        simp [opScalar, Ne.symm hu]

/-- Generating set of allowed target tuples for Part 3's `l, r` paths:
all `g_{z, i}`, all `q_α`, and `E`. -/
def AllowedTargetGen : Set (TuplePath k) :=
  { t | (∃ (z : PathIdx) (a : Vertex), t = TuplePath.single k (physVertex z a) (gPath k z a)) ∨
        (∃ (u w : Vertex) (α : CArrow m₀ u w), t = TuplePath.single k cVertex (qPath k α)) ∨
        t = TuplePath.single k cVertex (ePath k) }

/-- Submodule of `TuplePath k` spanned by the `g_{z, i}`, `q_α`, and `E`. -/
noncomputable def AllowedTarget : Submodule k (TuplePath k) :=
  Submodule.span k (AllowedTargetGen k)

/-- Single-slot realization: for any `t ∈ AllowedTarget k` and `y : Fin 16`, there is a path
`P : PathPoly k m₀ .p cVertex` with `F(P) = P[b_self] + t[D_y]`. -/
lemma exists_side_path_single (side : Side) (y : Fin 16) {t : TuplePath k} (ht : t ∈ AllowedTarget k) :
    ∃ P : PathPoly k m₀ .p cVertex,
      substPoly k P = placePoly k P (spBSelf side) + placeTuple k t (spD y) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
  · rintro t (⟨z, a, rfl⟩ | ⟨u, w, α, rfl⟩ | rfl)
    · exact ⟨lrGPath k side y z a, substPoly_lrGPath k side y z a⟩
    · exact ⟨lrQPath k side y α, substPoly_lrQPath k side y α⟩
    · exact ⟨lrEPath k side y, substPoly_lrEPath k side y⟩
  · refine ⟨0, ?_⟩
    rw [substPoly_zero, placeTuple_zero, add_zero]
    funext i j γ β
    by_cases hi : i = .p
    · subst hi; by_cases hj : j = cVertex
      · subst hj; simp [placePoly, placeTuple, TuplePath.single]
      · simp [placePoly, placeTuple, TuplePath.single, hj]
    · simp [placePoly, placeTuple, hi]
  · rintro t₁ t₂ _ _ ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
    refine ⟨P₁ + P₂, ?_⟩
    rw [substPoly_add, hP₁, hP₂, placeTuple_add]
    have hself : placePoly k (P₁ + P₂) (spBSelf side) =
        placePoly k P₁ (spBSelf side) + placePoly k P₂ (spBSelf side) := by
      rw [placePoly, placePoly, placePoly, ← placeTuple_add]
      congr 1; funext w; by_cases hw : w = cVertex
      · subst hw; simp [TuplePath.single]
      · simp [TuplePath.single, hw]
    rw [hself]; abel
  · rintro c t _ ⟨P, hP⟩
    refine ⟨c • P, ?_⟩
    rw [substPoly_smul, hP, smul_add, placeTuple_smul]
    have hself : placePoly k (c • P) (spBSelf side) = c • placePoly k P (spBSelf side) := by
      rw [placePoly, placePoly, ← placeTuple_smul]
      congr 1; funext w; by_cases hw : w = cVertex
      · subst hw; simp [TuplePath.single]
      · simp [TuplePath.single, hw]
    rw [hself]

/-- **Requirement 2 of Part 3 (general side):** given `side : Side`, scalar `a : k`, and
`f : Fin 16 → AllowedTarget k`, there exists `P : PathPoly k m₀ .p cVertex` such that
`F(P) = P[b_self] + a (1_p[s_self] - E[b_other]) + ∑_{y ∈ D} f_y[y]`. -/
theorem exists_side_path (side : Side) (a : k) (f : Fin 16 → AllowedTarget k) :
    ∃ P : PathPoly k m₀ .p cVertex,
      substPoly k P =
        placePoly k P (spBSelf side) +
          a • (placePoly k (PathPoly.one .p) (spSSelf side) - placePoly k (ePath k) (spBOther side)) +
          ∑ y : Fin 16, placeTuple k (f y).1 (spD y) := by
  have hsingle : ∀ y : Fin 16, ∃ P : PathPoly k m₀ .p cVertex,
      substPoly k P = placePoly k P (spBSelf side) + placeTuple k (f y).1 (spD y) :=
    fun y ↦ exists_side_path_single k side y (f y).2
  choose Ps hPs using hsingle
  refine ⟨a • lrScalarPath k side + ∑ y : Fin 16, Ps y, ?_⟩
  rw [substPoly_add, substPoly_smul, substPoly_sum, substPoly_lrScalarPath]
  simp_rw [hPs, Finset.sum_add_distrib, smul_add]
  have hself : placePoly k (a • lrScalarPath k side + ∑ y : Fin 16, Ps y) (spBSelf side) =
      a • placePoly k (lrScalarPath k side) (spBSelf side) +
        ∑ y : Fin 16, placePoly k (Ps y) (spBSelf side) := by
    funext i j γ β
    by_cases hi : i = .p
    · subst hi; by_cases hj : j = cVertex
      · subst hj; by_cases hβ : β = .common (specialH (spBSelf side))
        · simp [placePoly, placeTuple, TuplePath.single, hβ]
        · simp [placePoly, placeTuple, hβ]
      · simp [placePoly, placeTuple, TuplePath.single, hj]
    · simp [placePoly, placeTuple, hi]
  rw [hself]; abel

/-- **Requirement 2 of Part 3 (`l` and `r` explicit form):** for any independent scalars `aL, aR : k`
and path tuples `fL, fR : Fin 16 → AllowedTarget k`, there exist `l, r : PathPoly k m₀ .p cVertex`
with:
- `F(l) = l[b_L] + aL (1_p[s_L] - E[b_R]) + ∑_{y ∈ D} fL_y[y]`,
- `F(r) = r[b_R] + aR (1_p[s_R] - E[b_L]) + ∑_{y ∈ D} fR_y[y]`. -/
theorem exists_left_right_paths (aL aR : k) (fL fR : Fin 16 → AllowedTarget k) :
    (∃ l : PathPoly k m₀ .p cVertex,
      substPoly k l =
        placePoly k l spBL +
          aL • (placePoly k (PathPoly.one .p) spSL - placePoly k (ePath k) spBR) +
          ∑ y : Fin 16, placeTuple k (fL y).1 (spD y)) ∧
    (∃ r : PathPoly k m₀ .p cVertex,
      substPoly k r =
        placePoly k r spBR +
          aR • (placePoly k (PathPoly.one .p) spSR - placePoly k (ePath k) spBL) +
          ∑ y : Fin 16, placeTuple k (fR y).1 (spD y)) :=
  ⟨exists_side_path k .L aL fL, exists_side_path k .R aR fR⟩

end Part3Paths

end GorensteinSymmetry.Part1
