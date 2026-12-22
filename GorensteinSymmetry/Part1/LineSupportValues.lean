module

public import GorensteinSymmetry.Part1.FullPositionUnits

/-! # The word reductions for the support of variable line letters -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

set_option maxRecDepth 12000

/-- A projection word used as a left or right factor in a support law. -/
inductive LineSupportProj where
  | label (v : Vertex)
  | labelProj (v : Vertex) (P : ProjTag)
  | projLabel (P : ProjTag) (v : Vertex)

/-- The support factors have one or two constant letters. -/
@[expose] def LineSupportProj.tags : LineSupportProj → List (Tag m₀)
  | .label v => [tagLabelProj v]
  | .labelProj v P => [tagLabelProj v, tagProj P]
  | .projLabel P v => [tagProj P, tagLabelProj v]

private theorem lineSupportProj_tags_length (A : LineSupportProj) : A.tags.length ≤ 2 := by
  cases A <;> simp [LineSupportProj.tags]

private theorem tagLabelProj_ne_tagProj (v : Vertex) (P : ProjTag) : tagLabelProj v ≠ tagProj P := by
  rw [tagLabelProj, tagProj]
  intro h
  cases namedTagEmb.injective h

/-- The two-letter support projections are idempotent by a label
commutation and the two elementary idempotence laws. -/
theorem HasVal.supportProj_idem {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep) (A : LineSupportProj)
    (l r : List (Tag m₀)) (hc : l.length + 2 * A.tags.length + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ A.tags ++ A.tags ++ r) - FreeWordAlg.word k (l ++ A.tags ++ r)) 0 := by
  let W := FreeWordAlg.word k
  cases A with
  | label v =>
    change l.length + 2 + r.length ≤ 12 at hc
    simpa only [LineSupportProj.tags, List.append_assoc, List.cons_append, List.nil_append] using
      HasVal.labelProjIdem k Φ v l r hc
  | labelProj v P =>
    change l.length + 4 + r.length ≤ 12 at hc
    let a := tagLabelProj v
    let b := tagProj P
    have hs : HasVal k Φ (W (l ++ [a, a, b, b] ++ r) - W (l ++ [a, b, a, b] ++ r)) 0 := by
      have h := HasVal.labelCommUniformConst k Φ v b (isUniformConstTag_tagProj P) (tagLabelProj_ne_tagProj v P)
        (l ++ [a]) (b :: r) (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    have h₁ : HasVal k Φ (W (l ++ [a, a, b, b] ++ r) - W (l ++ [a, b, b] ++ r)) 0 := by
      have h := HasVal.labelProjIdem k Φ v l (b :: b :: r) (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    have h₂ : HasVal k Φ (W (l ++ [a, b, b] ++ r) - W (l ++ [a, b] ++ r)) 0 := by
      have h := HasVal.projIdem k Φ (Sum.inr P) (l ++ [a]) r (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append, tagAllProj] using h
    have h₀ : HasVal k Φ (W (l ++ [a, b, a, b] ++ r) - W (l ++ [a, a, b, b] ++ r)) 0 := by
      simpa only [neg_sub, neg_zero] using hs.neg
    simpa only [W, a, b, LineSupportProj.tags, List.append_assoc, List.cons_append, List.nil_append, add_zero] using
      (h₀.trans h₁).trans h₂
  | projLabel P v =>
    change l.length + 4 + r.length ≤ 12 at hc
    let a := tagLabelProj v
    let b := tagProj P
    have h₀ : HasVal k Φ (W (l ++ [b, a, b, a] ++ r) - W (l ++ [b, b, a, a] ++ r)) 0 := by
      have h := HasVal.labelCommUniformConst k Φ v b (isUniformConstTag_tagProj P) (tagLabelProj_ne_tagProj v P)
        (l ++ [b]) (a :: r) (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    have h₁ : HasVal k Φ (W (l ++ [b, b, a, a] ++ r) - W (l ++ [b, a, a] ++ r)) 0 := by
      have h := HasVal.projIdem k Φ (Sum.inr P) l (a :: a :: r) (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append, tagAllProj] using h
    have h₂ : HasVal k Φ (W (l ++ [b, a, a] ++ r) - W (l ++ [b, a] ++ r)) 0 := by
      have h := HasVal.labelProjIdem k Φ v (l ++ [b]) r (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    simpa only [W, a, b, LineSupportProj.tags, List.append_assoc, List.cons_append, List.nil_append, add_zero] using
      (h₀.trans h₁).trans h₂

/-- A label projector imposes no restriction on the position at which a
unit acts. A coordinate projector restricts that position to its complement. -/
def LineSupportProj.positionActive (A : LineSupportProj) (p : Fin 26) : Prop :=
  match A with
  | .label _ => True
  | .labelProj _ P | .projLabel P _ => p ∉ P.support

/-- The named position unit moves past a support projection using only the
short constant commutations. -/
theorem HasVal.supportProj_positionComm {X Y : ARep k}
    (Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep)
    (A : LineSupportProj) (p : Fin 26) (u : PosUnitKind m₀) (hp : A.positionActive p)
    (l r : List (Tag m₀)) (hc : l.length + A.tags.length + 1 + r.length ≤ 12) :
    HasVal k Φ (FreeWordAlg.word k (l ++ A.tags ++ [tagPosUnit p u] ++ r) -
      FreeWordAlg.word k (l ++ [tagPosUnit p u] ++ A.tags ++ r)) 0 := by
  let t := tagPosUnit p u
  let W := FreeWordAlg.word k
  have labelComm (v : Vertex) (l' r' : List (Tag m₀)) (hc' : l'.length + 2 + r'.length ≤ 12) :
      HasVal k Φ (W (l' ++ [tagLabelProj v, t] ++ r') - W (l' ++ [t, tagLabelProj v] ++ r')) 0 := by
    apply HasVal.labelCommUniformConst k Φ v t (isUniformConstTag_tagPosUnit p u) _ l' r' hc'
    intro h
    cases namedTagEmb.injective (show tagLabelProj v = tagPosUnit p u from h)
  cases A with
  | label v =>
    change l.length + 2 + r.length ≤ 12 at hc
    simpa only [W, t, LineSupportProj.tags, List.append_assoc, List.cons_append, List.nil_append] using labelComm v l r hc
  | labelProj v P =>
    let a := tagLabelProj v
    let b := tagProj P
    change l.length + 3 + r.length ≤ 12 at hc
    have h₁ : HasVal k Φ (W (l ++ [a, b, t] ++ r) - W (l ++ [a, t, b] ++ r)) 0 := by
      have h := HasVal.proj_positionComm k Φ P p u hp (l ++ [a]) r (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    have h₂ : HasVal k Φ (W (l ++ [a, t, b] ++ r) - W (l ++ [t, a, b] ++ r)) 0 := by
      have h := labelComm v l (b :: r) (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    simpa only [W, a, b, t, LineSupportProj.tags, List.append_assoc, List.cons_append, List.nil_append, add_zero] using h₁.trans h₂
  | projLabel P v =>
    let a := tagLabelProj v
    let b := tagProj P
    change l.length + 3 + r.length ≤ 12 at hc
    have h₁ : HasVal k Φ (W (l ++ [b, a, t] ++ r) - W (l ++ [b, t, a] ++ r)) 0 := by
      have h := labelComm v (l ++ [b]) r (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    have h₂ : HasVal k Φ (W (l ++ [b, t, a] ++ r) - W (l ++ [t, b, a] ++ r)) 0 := by
      have h := HasVal.proj_positionComm k Φ P p u hp l (a :: r) (by simp; omega)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    simpa only [W, a, b, t, LineSupportProj.tags, List.append_assoc, List.cons_append, List.nil_append, add_zero] using h₁.trans h₂

/-- The support law of a variable letter is a comparison with left and
right projection words. -/
inductive LineSupportLaw where
  | scalar (s : ScalarArrowIdx)
  | row (s : InFamIdx)
  | col (s : OutFamIdx)
  | step (a : Fin 12)

@[expose] def LineSupportLaw.left : LineSupportLaw → LineSupportProj
  | .scalar s => .label s.tgt
  | .row s => .projLabel .star (.line s.a)
  | .col s => .label s.base.w.1
  | .step a => .label (.line a.succ)

@[expose] def LineSupportLaw.right : LineSupportLaw → LineSupportProj
  | .scalar s => .label s.src
  | .row s => .label s.base.v.1
  | .col s => .labelProj (.line s.a) .star
  | .step a => .labelProj (.line a.castSucc) (.slot a)

@[expose] def LineSupportLaw.tag : LineSupportLaw → Tag m₀
  | .scalar s => tagScalar s
  | .row s => tagRow s
  | .col s => tagCol s
  | .step a => tagStep (.singleton a)

theorem LineSupportLaw.tag_injective : Function.Injective LineSupportLaw.tag := by
  intro s t h
  cases s <;> cases t <;> simp only [LineSupportLaw.tag, tagScalar, tagRow, tagCol, tagStep] at h
  all_goals
    have h' := Sum.inl.inj (namedTagEmb.injective h)
    cases h'
  all_goals rfl

abbrev LineSupportLaw.slot (s : LineSupportLaw) : LongLawSlot b₀ m₀ :=
  Sum.inl (Sum.inr (match s with
    | .scalar v => .scalarSupport v
    | .row v => .rowSupport v
    | .col v => .colSupport v
    | .step a => .stepSingSupport a))

private theorem tag_ne_leftHead (s : LineSupportLaw) :
    ∃ t ts, s.left.tags = t :: ts ∧ s.tag ≠ t := by
  cases s with
  | scalar s =>
    refine ⟨tagLabelProj s.tgt, [], rfl, ?_⟩
    intro h
    cases namedTagEmb.injective (show tagScalar s = tagLabelProj s.tgt from h)
  | row s =>
    refine ⟨tagProj .star, [tagLabelProj (.line s.a)], rfl, ?_⟩
    intro h
    cases namedTagEmb.injective (show tagRow s = tagProj .star from h)
  | col s =>
    refine ⟨tagLabelProj s.base.w.1, [], rfl, ?_⟩
    intro h
    cases namedTagEmb.injective (show tagCol s = tagLabelProj s.base.w.1 from h)
  | step a =>
    refine ⟨tagLabelProj (.line a.succ), [], rfl, ?_⟩
    intro h
    cases namedTagEmb.injective (show tagStep (.singleton a) = tagLabelProj (.line a.succ) from h)

theorem lineSupportWord (s : LineSupportLaw) :
    wordLawUnpad k (longLawWord s.slot) = FreeWordAlg.word k [s.tag] -
      FreeWordAlg.word k (s.left.tags ++ [s.tag] ++ s.right.tags) := by
  have h : longLawWord s.slot = WordLaw.sub (word6 [s.tag]) (word6 (s.left.tags ++ [s.tag] ++ s.right.tags)) := by
    cases s <;> rfl
  rw [h]
  apply wordLawUnpad_sub_pad k _ _ (by simp)
  · simp only [List.length_append, List.length_singleton]
    have h₁ := lineSupportProj_tags_length s.left
    have h₂ := lineSupportProj_tags_length s.right
    omega
  · obtain ⟨a, as, hhead, hne⟩ := tag_ne_leftHead s
    rw [hhead]
    intro h
    have he := congrFun h ⟨5, by decide⟩
    exact hne he

section Values

variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

/-- Applying both projections to the support value gives zero. This uses
the two short projection idempotences inside the padded long relation. -/
theorem lineSupportValue_off_corner (hΦ : IsPreLineClean k X Y Φ) (s : LineSupportLaw) :
    HomOp.lmul (evalTagList k Y.toCRep s.left.tags)
      (HomOp.rmul (longOp k Φ s.slot) (evalTagList k X.toCRep s.right.tags)) = 0 := by
  let L := s.left.tags
  let R := s.right.tags
  let t := s.tag
  let W := FreeWordAlg.word k
  have hl : L.length ≤ 2 := lineSupportProj_tags_length s.left
  have hr : R.length ≤ 2 := lineSupportProj_tags_length s.right
  have h := HasVal.ofLong (k := k) (Φ := Φ) L R s.slot (by omega)
  rw [lineSupportWord, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, FreeWordAlg.wrap_word] at h
  apply h.eq_of_same_poly hΦ
  have h₁ := HasVal.supportProj_idem k Φ s.left [] ([t] ++ R ++ R) (by
    change 0 + 2 * L.length + ([t] ++ R ++ R).length ≤ 12
    simp only [List.length_append, List.length_singleton]
    omega)
  have h₂ := HasVal.supportProj_idem k Φ s.right (L ++ [t]) [] (by
    change (L ++ [t]).length + 2 * R.length + 0 ≤ 12
    simp only [List.length_append, List.length_singleton]
    omega)
  have hp : HasVal k Φ (W (L ++ L ++ [t] ++ R ++ R) - W (L ++ [t] ++ R)) 0 := by
    simp only [L, R, t, W, List.append_assoc, List.nil_append, List.append_nil] at h₁ h₂ ⊢
    simpa only [add_zero] using h₁.trans h₂
  simpa only [L, R, t, W, List.append_assoc, neg_sub, neg_zero] using hp.neg

private theorem lineSupportProj_const (A : LineSupportProj) : ∀ t ∈ A.tags, isConstTag t = true := by
  intro t ht
  cases A <;> simp only [LineSupportProj.tags, List.mem_cons, List.not_mem_nil, or_false] at ht
  · subst t
    exact isConstTag_tagLabelProj _
  · rcases ht with rfl | rfl
    · exact isConstTag_tagLabelProj _
    · exact isConstTag_tagProj _
  · rcases ht with rfl | rfl
    · exact isConstTag_tagProj _
    · exact isConstTag_tagLabelProj _

private theorem lineSupportLaw_tag_variable (s : LineSupportLaw) : isConstTag s.tag = false := by
  cases s <;> simp only [LineSupportLaw.tag, tagScalar, tagRow, tagCol, tagStep, isConstTag_namedTagEmb] <;> rfl

/-- The derivative of a support law is the variation of its variable letter
minus its projection to the prescribed support. -/
theorem lineSupportWord_variation (Δ : Tag m₀ → HomOp k X.X Y.X) (s : LineSupportLaw) :
    evalFreeWordVariation k Δ (wordLawUnpad k (longLawWord s.slot)) =
      Δ s.tag - HomOp.lmul (evalTagList k Y.toCRep s.left.tags)
        (HomOp.rmul (Δ s.tag) (evalTagList k X.toCRep s.right.tags)) := by
  rw [lineSupportWord, map_sub, evalFreeWordVariation_word, evalFreeWordVariation_word]
  have hL := evalTagListVariation_const k Δ s.left.tags (lineSupportProj_const s.left)
  have hR := evalTagListVariation_const k Δ s.right.tags (lineSupportProj_const s.right)
  simp only [evalTagListVariation_append, evalTagListVariation, evalTagList_nil, lineSupportLaw_tag_variable,
    Bool.false_eq_true, ite_false, HomOp.lmul_zero, HomOp.rmul_one, zero_add, add_zero, hL, hR, HomOp.zero_rmul]
  rw [HomOp.lmul_rmul_assoc]

/-- A uniform variation can remove every scalar, column, row, and
singleton-step support value at once. -/
theorem exists_uniformLineVariation_zero_support (hΦ : IsPreLineClean k X Y Φ) :
    ∃ Δ : Tag m₀ → HomOp k X.X Y.X,
      (∀ s : LineSupportLaw, Δ s.tag = longOp k Φ s.slot) ∧
      (∀ t, (¬∃ s : LineSupportLaw, s.tag = t) → Δ t = 0) ∧
      let Ψ := Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))
      IsPreLineClean k X Y Ψ ∧ ∀ s : LineSupportLaw, longOp k Ψ s.slot = 0 := by
  classical
  let Δ (t : Tag m₀) := if h : ∃ s : LineSupportLaw, s.tag = t then longOp k Φ (Classical.choose h).slot else 0
  have hΔ (s : LineSupportLaw) : Δ s.tag = longOp k Φ s.slot := by
    let h : ∃ v : LineSupportLaw, v.tag = s.tag := ⟨s, rfl⟩
    dsimp only [Δ]
    rw [dite_eq_left h]
    exact congrArg (fun v : LineSupportLaw ↦ longOp k Φ v.slot)
      (LineSupportLaw.tag_injective (Classical.choose_spec h))
  refine ⟨Δ, hΔ, (fun t ht ↦ dite_eq_right ht), hΦ.sub_uniformLine k Δ, fun s ↦ ?_⟩
  rw [longOp_sub_uniformLine k hΦ Δ, lineSupportWord_variation k Δ, hΔ,
    lineSupportValue_off_corner k hΦ s, sub_zero, sub_self]

/-- If the variable letter and its two support projections commute with a
position unit, then its support value intertwines that unit. -/
theorem lineSupportValue_comm_position (hΦ : IsPreLineClean k X Y Φ)
    (s : LineSupportLaw) (y : ScalarArrowIdx ⊕ StepInterval) (ht : s.tag = positionCommTag y)
    (p : Fin 26) (u : PosUnitKind m₀) (hy : positionCommActive y p)
    (hL : s.left.positionActive p) (hR : s.right.positionActive p)
    (hz : longOp k Φ (positionCommSlot y p u) = 0) :
    HomOp.unitCommutator (positionUnitEval k X p u) (positionUnitEval k Y p u) (longOp k Φ s.slot) = 0 := by
  let L := s.left.tags
  let R := s.right.tags
  let t := s.tag
  let b := tagPosUnit p u
  let W := FreeWordAlg.word k
  have hl : L.length ≤ 2 := lineSupportProj_tags_length s.left
  have hr : R.length ≤ 2 := lineSupportProj_tags_length s.right
  have h₁ := HasVal.ofLong (k := k) (Φ := Φ) [] [b] s.slot (by simp)
  have h₂ := HasVal.ofLong (k := k) (Φ := Φ) [b] [] s.slot (by simp)
  simp only [lineSupportWord, FreeWordAlg.wrap_sub, FreeWordAlg.wrap_word, evalTagList_cons, evalTagList_nil,
    mul_one, HomOp.one_lmul, HomOp.rmul_one, List.nil_append, List.append_nil, List.append_assoc,
    List.singleton_append] at h₁ h₂
  have moveVar (l r : List (Tag m₀)) (hc : l.length + 6 + r.length ≤ 12) :
      HasVal k Φ (W (l ++ [t, b] ++ r) - W (l ++ [b, t] ++ r)) 0 := by
    have h := HasVal.positionComm k Φ y p u hy l r hc
    rw [hz, HomOp.zero_rmul, HomOp.lmul_zero, ← ht] at h
    exact h
  have h₃ := HasVal.supportProj_positionComm k Φ s.right p u hR (L ++ [t]) [] (by
    change (L ++ [t]).length + R.length + 1 + 0 ≤ 12
    simp only [List.length_append, List.length_singleton]
    omega)
  have h₄ := moveVar L R (by omega)
  have h₅ := HasVal.supportProj_positionComm k Φ s.left p u hL [] ([t] ++ R) (by
    change 0 + L.length + 1 + ([t] ++ R).length ≤ 12
    simp only [List.length_append, List.length_singleton]
    omega)
  have h₆ : HasVal k Φ (W (L ++ [t] ++ R ++ [b]) - W ([b] ++ L ++ [t] ++ R)) 0 := by
    simp only [W, L, R, t, b, List.nil_append, List.append_nil, List.append_assoc, List.cons_append] at h₃ h₄ h₅ ⊢
    simpa only [add_zero] using (h₃.trans h₄).trans h₅
  have h₇ := moveVar [] [] (by simp)
  have h₈ := h₆.neg
  simp only [W, L, R, t, b, List.nil_append, List.append_nil, List.append_assoc, List.cons_append,
    neg_sub, neg_zero] at h₇ h₈
  have h := h₁.eq_of_same_poly hΦ ((h₇.trans h₂).trans h₈)
  simp only [zero_add, add_zero] at h
  exact sub_eq_zero.mpr h.symm

private theorem lineSupport_positionActive_of_tag (s : LineSupportLaw) (y : ScalarArrowIdx ⊕ StepInterval)
    (p : Fin 26) (hy : positionCommActive y p) (ht : s.tag = positionCommTag y) :
    s.left.positionActive p ∧ s.right.positionActive p := by
  cases s <;> cases y <;>
    simp only [LineSupportLaw.tag, positionCommTag, tagScalar, tagRow, tagCol, tagStep] at ht
  case scalar.inl => exact ⟨trivial, trivial⟩
  case step.inr a J =>
    have hJ := NamedTagConst0.stepVar.inj (Sum.inl.inj (namedTagEmb.injective ht))
    subst J
    refine ⟨trivial, ?_⟩
    change p ∉ (ProjTag.slot a).support
    intro hp
    apply hy
    simp only [ProjTag.support, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [StepInterval.activePos, Finset.mem_filter]
    refine ⟨Finset.mem_univ p, ?_⟩
    rcases hp with heq | heq
    · rw [heq]
      change 2 * a.val ≤ 2 * a.val ∧ 2 * a.val < 2 * (a.val + 1)
      omega
    · rw [heq]
      change 2 * a.val ≤ 2 * a.val + 1 ∧ 2 * a.val + 1 < 2 * (a.val + 1)
      omega
  all_goals
    have he := Sum.inl.inj (namedTagEmb.injective ht)
    cases he

/-- The support normalization can be performed after position commutator
normalization without changing the already zero commutator values. -/
theorem exists_uniformLineVariation_zero_support_and_position (hΦ : IsPreLineClean k X Y Φ)
    (hcomm : ∀ y p u, longOp k Φ (positionCommSlot y p u) = 0) :
    ∃ Δ : Tag m₀ → HomOp k X.X Y.X,
      let Ψ := Φ - varToRelAssign k (mkVarLineStep k (fun _ ↦ Δ))
      IsPreLineClean k X Y Ψ ∧ (∀ s : LineSupportLaw, longOp k Ψ s.slot = 0) ∧
        ∀ y p u, longOp k Ψ (positionCommSlot y p u) = 0 := by
  obtain ⟨Δ, hΔ, hzero, hΨ, hsupp⟩ := exists_uniformLineVariation_zero_support k hΦ
  refine ⟨Δ, hΨ, hsupp, fun y p u ↦ ?_⟩
  rw [longOp_sub_uniformLine k hΦ Δ, hcomm, zero_sub, neg_eq_zero]
  by_cases hp : positionCommActive y p
  · rw [positionCommWord_variation k Δ y p u hp, neg_eq_zero]
    by_cases h : ∃ s : LineSupportLaw, s.tag = positionCommTag y
    · obtain ⟨s, hs⟩ := h
      obtain ⟨hL, hR⟩ := lineSupport_positionActive_of_tag s y p hp hs
      rw [← hs, hΔ]
      exact lineSupportValue_comm_position k hΦ s y hs p u hp hL hR (hcomm y p u)
    · rw [hzero _ h]
      simp [HomOp.unitCommutator]
  · have hw : longLawWord (positionCommSlot y p u) = zeroWordLaw 6 m₀ := by
      cases y with
      | inl _ => exact (hp trivial).elim
      | inr J =>
        have hj : ¬p ∉ J.activePos := hp
        simp only [longLawWord, longStructLawWord, ite_eq_right hj]
    rw [hw, wordLawUnpad_zero, map_zero]

end Values

end GorensteinSymmetry.Part1
