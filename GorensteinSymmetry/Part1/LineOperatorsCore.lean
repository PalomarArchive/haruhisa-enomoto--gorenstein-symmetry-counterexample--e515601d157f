module

public import GorensteinSymmetry.Part1.CommonOperators
public import GorensteinSymmetry.Part1.ShortLawSupport

/-! # Matrix substitution satisfies the structural relations -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

section CommonOpAlg

variable (k : Type u) [Field k]

/-- Every short law holds in `CommonOp k` under `substTagOp k`. -/
theorem substTagOp_satisfies_shortLaw (slot : ShortLawSlot b₀ m₀) :
    (shortLawWord slot).eval (evalWordMonoid (substTagOp k)) = 0 := by
  have hconst_eval : ∀ (L : WordLaw 2 m₀),
      (∀ w : Fin 2 → Tag m₀, L w ≠ .zero → isConstTag (w 0) = true ∧ isConstTag (w 1) = true) →
      (∀ i : Vertex, L.eval (evalWordMonoid (constPosMat k i)) = 0) →
      L.eval (evalWordMonoid (substTagOp k)) = 0 := by
    intro L hL hmat
    have hEq : L.eval (evalWordMonoid (substTagOp k)) =
        CommonOp.ofPosMat (fun i ↦ L.eval (evalWordMonoid (constPosMat k i))) := by
      unfold WordLaw.eval
      rw [CommonOp.ofPosMat_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h0 : L w = .zero
      · simp [h0, SignedCoeff.act]
      · have ⟨hc0, hc1⟩ := hL w h0
        have hw : evalWordMonoid (substTagOp k) w =
            CommonOp.ofPosMat (fun i ↦ evalWordMonoid (constPosMat k i) w) := by
          have h1 : substTagOp k (w ⟨1, by decide⟩) = CommonOp.ofPosMat (fun i ↦ constPosMat k i (w ⟨1, by decide⟩)) :=
            substTagOp_of_isConst k hc1
          have h0' : substTagOp k (w ⟨0, by decide⟩) = CommonOp.ofPosMat (fun i ↦ constPosMat k i (w ⟨0, by decide⟩)) :=
            substTagOp_of_isConst k hc0
          have hL' : evalWordMonoid (substTagOp k) w = substTagOp k (w ⟨1, by decide⟩) * substTagOp k (w ⟨0, by decide⟩) := by
            simp [evalWordMonoid]
          have hR' : ∀ i : Vertex, evalWordMonoid (constPosMat k i) w =
              constPosMat k i (w ⟨1, by decide⟩) * constPosMat k i (w ⟨0, by decide⟩) := fun i ↦ by
            simp [evalWordMonoid]
          rw [hL']
          simp_rw [hR']
          rw [h1, h0', CommonOp.ofPosMat_mul]
        cases hLw : L w with
        | zero => exact absurd hLw h0
        | pos => simp [SignedCoeff.act, hw]
        | neg => simp [SignedCoeff.act, hw, CommonOp.ofPosMat_neg]
    rw [hEq]
    simp_rw [hmat]
    exact CommonOp.ofPosMat_zero
  by_cases hc : isShortConstLaw slot = true
  · exact hconst_eval _ (fun _ hw ↦ ⟨shortLawWord_const_tags hc hw 0, shortLawWord_const_tags hc hw 1⟩)
      (fun i ↦ constPosMat_satisfies_shortLaw k i slot)
  -- Only a slide can contain a variable. It commutes with the identity.
  rcases slot with s | s
  · cases s <;> simp only [isShortConstLaw, not_true_eq_false] at hc
    rename_i y
    simp only [shortLawWord, shortLawM2Word]
    by_cases hy : y = tagU
    · simp [hy, zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), WordLaw.eval_sub (word2_ne_of_left hy),
        evalWordMonoid_substTagOp_word2, evalWordMonoid_substTagOp_word2, substTagOp_tagU,
        mul_one, one_mul, sub_self]
  · exact absurd rfl hc

/-- Every extra-definition law `extraDefWord e` holds in `CommonOp k` under `substTagOp k`. -/
theorem substTagOp_satisfies_extraDef (e : ExtraDefIdx) :
    (extraDefWord e).eval (evalWordMonoid (substTagOp k)) = 0 := by
  have h1 : ∀ (a : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a]) = substTagOp k a := fun a ↦ by
    rw [evalWordMonoid_substTagOp_word6 k _ (by simp)]; simp
  have h2 : ∀ (a b : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a, b]) =
      substTagOp k a * substTagOp k b := fun a b ↦ by
    rw [evalWordMonoid_substTagOp_word6 k _ (by simp)]; simp
  have h3 : ∀ (a b c : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a, b, c]) =
      substTagOp k a * substTagOp k b * substTagOp k c := fun a b c ↦ by
    rw [evalWordMonoid_substTagOp_word6 k _ (by simp)]; simp [mul_assoc]
  have h5 : ∀ (a b c d e' : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a, b, c, d, e']) =
      substTagOp k a * substTagOp k b * substTagOp k c * substTagOp k d * substTagOp k e' := fun a b c d e' ↦ by
    rw [evalWordMonoid_substTagOp_word6 k _ (by simp)]; simp [mul_assoc]
  have hne_head : ∀ {a b : Tag m₀} {l₁ l₂ : List (Tag m₀)}, a ≠ b → word6 (a :: l₁) ≠ word6 (b :: l₂) := by
    intro a b l₁ l₂ hab heq
    have h := congrFun heq ⟨5, by decide⟩
    simp only [word6, padRightWord, List.getD] at h
    exact hab h
  have hne_second : ∀ {a₁ a₂ b₁ b₂ : Tag m₀} {l₁ l₂ : List (Tag m₀)},
      b₁ ≠ b₂ → word6 (a₁ :: b₁ :: l₁) ≠ word6 (a₂ :: b₂ :: l₂) := by
    intro a₁ a₂ b₁ b₂ l₁ l₂ hne heq
    have h := congrFun heq ⟨4, by decide⟩
    simp only [word6, padRightWord, List.getD] at h
    exact hne h
  have hne_1_vs_2 : ∀ {a b c : Tag m₀} {l : List (Tag m₀)},
      c ≠ tagU → word6 [a] ≠ word6 (b :: c :: l) := by
    intro a b c l hc heq
    have h := congrFun heq ⟨4, by decide⟩
    simp only [word6, padRightWord, List.getD] at h
    exact hc h.symm
  cases e with
  | gaPStar a =>
    simp only [extraDefWord]
    have hne : word6 [tagExtra (.gaPStar a)] ≠ word6 [tagStep (.singleton a), tagProj .star] :=
      hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
    rw [WordLaw.eval_sub hne, h1, h2, substTagOp_tagExtra, substTagOp_tagStep, substTagOp_tagProj,
      opExtra, ProjTag.support, ← projStar, sub_self]
  | transC f step =>
    rcases step with ⟨n, hn⟩
    simp only [extraDefWord]
    set prev : Tag m₀ := if h : n = 0 then tagCol f else tagExtra (.transC f ⟨n - 1, by omega⟩)
    have hinj : Function.Injective (fun ij : Fin m₀ × Fin m₀ ↦
        word6 [tagX ⟨n, hn⟩ ij.1, tagF ⟨n, hn⟩ ij.2, prev, tagX ⟨n, hn⟩ ij.1, tagF ⟨n, hn⟩ ij.2]) := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      have h0 := congrFun heq ⟨5, by decide⟩
      have h1' := congrFun heq ⟨4, by decide⟩
      simp only [word6, padRightWord, List.getD] at h0 h1'
      exact Prod.ext (tagX_injective _ h0) (tagF_injective _ h1')
    have hne : ∀ ij : Fin m₀ × Fin m₀,
        word6 [tagX ⟨n, hn⟩ ij.1, tagF ⟨n, hn⟩ ij.2, prev, tagX ⟨n, hn⟩ ij.1, tagF ⟨n, hn⟩ ij.2] ≠
        word6 [tagExtra (.transC f ⟨n, hn⟩)] := fun ij h ↦
      (hne_1_vs_2 (tagF_ne_tagU ⟨n, hn⟩ ij.2)) h.symm
    rw [WordLaw.eval_subSum _ _ hinj hne, h1, substTagOp_tagExtra, opExtra]
    simp_rw [h5, substTagOp_tagX, substTagOp_tagF]
    have hprev : substTagOp k prev = CommonOp.transposeUpTo (opCol k f) n (by omega) := by
      cases n with
      | zero => simp [prev, substTagOp_tagCol, CommonOp.transposeUpTo]
      | succ n' => simp [prev, substTagOp_tagExtra, opExtra]
    rw [hprev, Fintype.sum_prod_type]
    change CommonOp.posTranspose ⟨n, hn⟩ (CommonOp.transposeUpTo (opCol k f) n (by omega)) -
      CommonOp.posTranspose ⟨n, hn⟩ (CommonOp.transposeUpTo (opCol k f) n (by omega)) = 0
    exact sub_self _
  | transG a step =>
    rcases step with ⟨n, hn⟩
    simp only [extraDefWord]
    set prev : Tag m₀ := if h : n = 0 then tagExtra (.gaPStar a) else tagExtra (.transG a ⟨n - 1, by omega⟩)
    have hinj : Function.Injective (fun ij : Fin m₀ × Fin m₀ ↦
        word6 [tagX ⟨n, hn⟩ ij.1, tagF ⟨n, hn⟩ ij.2, prev, tagX ⟨n, hn⟩ ij.1, tagF ⟨n, hn⟩ ij.2]) := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      have h0 := congrFun heq ⟨5, by decide⟩
      have h1' := congrFun heq ⟨4, by decide⟩
      simp only [word6, padRightWord, List.getD] at h0 h1'
      exact Prod.ext (tagX_injective _ h0) (tagF_injective _ h1')
    have hne : ∀ ij : Fin m₀ × Fin m₀,
        word6 [tagX ⟨n, hn⟩ ij.1, tagF ⟨n, hn⟩ ij.2, prev, tagX ⟨n, hn⟩ ij.1, tagF ⟨n, hn⟩ ij.2] ≠
        word6 [tagExtra (.transG a ⟨n, hn⟩)] := fun ij h ↦
      (hne_1_vs_2 (tagF_ne_tagU ⟨n, hn⟩ ij.2)) h.symm
    rw [WordLaw.eval_subSum _ _ hinj hne, h1, substTagOp_tagExtra, opExtra]
    simp_rw [h5, substTagOp_tagX, substTagOp_tagF]
    have hprev : substTagOp k prev =
        CommonOp.transposeUpTo (opStep k (.singleton a) * CommonOp.ofUniformPosMat (projStar m₀_pos)) n (by omega) := by
      cases n with
      | zero => simp [prev, substTagOp_tagExtra, opExtra, CommonOp.transposeUpTo]
      | succ n' => simp [prev, substTagOp_tagExtra, opExtra]
    rw [hprev, Fintype.sum_prod_type]
    change CommonOp.posTranspose ⟨n, hn⟩ _ - CommonOp.posTranspose ⟨n, hn⟩ _ = 0
    exact sub_self _
  | eTerm a =>
    simp only [extraDefWord]
    have hne : word6 [tagExtra (.eTerm a)] ≠
        word6 [tagRow (inFamFromP a.1 ⟨1, by decide⟩), tagMoveOp spExch, tagProj .star] :=
      hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
    rw [WordLaw.eval_sub hne, h1, h3, substTagOp_tagExtra, substTagOp_tagRow, substTagOp_tagMoveOp,
      substTagOp_tagProj, opExtra, ProjTag.support, ← projStar, sub_self]
  | eRow =>
    simp only [extraDefWord]
    have hinj : Function.Injective (fun a : { a : Vertex // a ≠ .p } ↦ word6 [tagExtra (.eTerm a)]) := by
      intro a₁ a₂ heq
      have h := congrFun heq ⟨5, by decide⟩
      simp only [word6, padRightWord, List.getD] at h
      have := namedTagEmb.injective h; cases this; rfl
    have hne : ∀ a : { a : Vertex // a ≠ .p }, word6 [tagExtra (.eTerm a)] ≠ word6 [tagExtra .eRow] :=
      fun a h ↦ hne_head (fun h' ↦ by have := namedTagEmb.injective h'; cases this) h
    rw [WordLaw.eval_subSum _ _ hinj hne, h1, substTagOp_tagExtra, opExtra, opERow]
    simp_rw [h1, substTagOp_tagExtra, opExtra]
    exact sub_self _
  | qOp fam =>
    simp only [extraDefWord]
    rcases fam with (s | f) | (f | a)
    · have hne : word6 [tagExtra (.qOp (Sum.inl (Sum.inl s)))] ≠
          word6 [tagMoveOp spX, tagScalar s, tagProj .star] :=
        hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, h1, h3, substTagOp_tagExtra, substTagOp_tagMoveOp,
        substTagOp_tagScalar, substTagOp_tagProj, opExtra, ProjTag.support, ← projStar, sub_self]
    · have hne : word6 [tagExtra (.qOp (Sum.inl (Sum.inr f)))] ≠ word6 [tagMoveOp spX, tagRow f] :=
        hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, h1, h2, substTagOp_tagExtra, substTagOp_tagMoveOp,
        substTagOp_tagRow, opExtra, sub_self]
    · have hne : word6 [tagExtra (.qOp (Sum.inr (Sum.inl f)))] ≠
          word6 [tagMoveOp spX, tagExtra (.transC f ⟨25, by decide⟩)] :=
        hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, h1, h2, substTagOp_tagExtra, substTagOp_tagMoveOp,
        substTagOp_tagExtra, opExtra, opExtra, sub_self]
    · have hne : word6 [tagExtra (.qOp (Sum.inr (Sum.inr a)))] ≠
          word6 [tagMoveOp spX, tagExtra (.transG a ⟨25, by decide⟩)] :=
        hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, h1, h2, substTagOp_tagExtra, substTagOp_tagMoveOp,
        substTagOp_tagExtra, opExtra, opExtra, sub_self]
  | lrScalar side =>
    simp only [extraDefWord]
    have hneM : ∀ i j : Fin 22, i ≠ j → tagMoveOp i ≠ tagMoveOp j := fun i j hij h ↦ by
      have h1' := Sum.inl.inj (namedTagEmb.injective h)
      simp only [NamedTagConst0.moveOpPre.injEq] at h1'
      exact hij h1'.1
    have hsp1 : spBSelf side ≠ spSSelf side := by cases side <;> decide
    have hsp2 : spBSelf side ≠ spBOther side := by cases side <;> decide
    have hsp3 : spSSelf side ≠ spBOther side := by cases side <;> decide
    rw [WordLaw.eval_subTwoAddOne
      (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
      (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
      (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
      (hne_head (hneM _ _ hsp1))
      (hne_head (hneM _ _ hsp2))
      (hne_head (hneM _ _ hsp3))]
    rw [h1, h5, h3, h2, substTagOp_tagExtra, substTagOp_tagMoveOp, substTagOp_tagMoveOp,
      substTagOp_tagMoveOp, substTagOp_tagF, substTagOp_tagF, substTagOp_tagStep, substTagOp_tagRow,
      substTagOp_tagProj, substTagOp_tagLabelProj, substTagOp_tagExtra, opExtra, opExtra, opPathRow,
      ProjTag.support, ← projStar]
    abel
  | lrE side y =>
    simp only [extraDefWord]
    have hsp : spBSelf side ≠ spD y := by cases side <;> (simp [spBSelf, spBL, spBR, spD, Fin.ext_iff]; omega)
    have hneM : tagMoveOp (spBSelf side) ≠ tagMoveOp (spD y) := fun h ↦ by
      have h1' := Sum.inl.inj (namedTagEmb.injective h)
      simp only [NamedTagConst0.moveOpPre.injEq] at h1'
      exact hsp h1'.1
    rw [WordLaw.eval_subTwo
      (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
      (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
      (hne_head hneM)]
    rw [h1, h5, h2, substTagOp_tagExtra, substTagOp_tagMoveOp, substTagOp_tagMoveOp,
      substTagOp_tagF, substTagOp_tagF, substTagOp_tagStep, substTagOp_tagRow,
      substTagOp_tagExtra, opExtra, opExtra, opPathRow]
    abel
  | lrQ side y fam =>
    simp only [extraDefWord]
    have hsp : spBSelf side ≠ spD y := by cases side <;> (simp [spBSelf, spBL, spBR, spD, Fin.ext_iff]; omega)
    have hneM : tagMoveOp (spBSelf side) ≠ tagMoveOp (spD y) := fun h ↦ by
      have h1' := Sum.inl.inj (namedTagEmb.injective h)
      simp only [NamedTagConst0.moveOpPre.injEq] at h1'
      exact hsp h1'.1
    rw [WordLaw.eval_subTwo
      (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
      (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
      (hne_head hneM)]
    rw [h1, h5, h5, substTagOp_tagExtra, substTagOp_tagMoveOp, substTagOp_tagMoveOp,
      substTagOp_tagF, substTagOp_tagF, substTagOp_tagF, substTagOp_tagF,
      substTagOp_tagStep, substTagOp_tagRow, substTagOp_tagRow, opExtra, opPathRow, opPathRow]
    abel
  | lrG side y fam =>
    have hsp : spBSelf side ≠ spD y := by cases side <;> (simp [spBSelf, spBL, spBR, spD, Fin.ext_iff]; omega)
    have hneM : tagMoveOp (spBSelf side) ≠ tagMoveOp (spD y) := fun h ↦ by
      have h1' := Sum.inl.inj (namedTagEmb.injective h)
      simp only [NamedTagConst0.moveOpPre.injEq] at h1'
      exact hsp h1'.1
    cases fam with
    | pOutside w i β =>
      dsimp only [extraDefWord]
      rw [WordLaw.eval_subTwo
        (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
        (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
        (hne_head hneM)]
      rw [h1, h5, h3, substTagOp_tagExtra, substTagOp_tagMoveOp, substTagOp_tagMoveOp,
        substTagOp_tagF, substTagOp_tagF, substTagOp_tagStep, substTagOp_tagRow,
        substTagOp_tagScalar, substTagOp_tagProj, ProjTag.support, ← projStar]
      dsimp only [opExtra, opPathRow]
      abel
    | pExtra a =>
      dsimp only [extraDefWord]
      rw [WordLaw.eval_subTwo
        (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
        (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
        (hne_head hneM)]
      rw [h1, h5, h3, substTagOp_tagExtra, substTagOp_tagMoveOp, substTagOp_tagMoveOp,
        substTagOp_tagF, substTagOp_tagF, substTagOp_tagStep, substTagOp_tagRow,
        substTagOp_tagScalar, substTagOp_tagProj, ProjTag.support, ← projStar]
      dsimp only [opExtra, opPathRow]
      abel
    | pInH i a =>
      dsimp only [extraDefWord]
      rw [WordLaw.eval_subTwo
        (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
        (hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this))
        (hne_head hneM)]
      rw [h1, h5, h2, substTagOp_tagExtra, substTagOp_tagMoveOp, substTagOp_tagMoveOp,
        substTagOp_tagF, substTagOp_tagF, substTagOp_tagStep, substTagOp_tagRow,
        substTagOp_tagRow]
      dsimp only [opExtra, opPathRow]
      abel

/-- Every structural long law holds in `CommonOp k` under `substTagOp k`. -/
theorem substTagOp_satisfies_longStructLaw (slot : LongStructSlot b₀ m₀) :
    (longStructLawWord slot).eval (evalWordMonoid (substTagOp k)) = 0 := by
  have h1 : ∀ (a : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a]) = substTagOp k a := fun a ↦ by
    rw [evalWordMonoid_substTagOp_word6 k _ (by simp)]; simp
  have h2 : ∀ (a b : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a, b]) =
      substTagOp k a * substTagOp k b := fun a b ↦ by
    rw [evalWordMonoid_substTagOp_word6 k _ (by simp)]; simp
  have h3 : ∀ (a b c : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a, b, c]) =
      substTagOp k a * substTagOp k b * substTagOp k c := fun a b c ↦ by
    rw [evalWordMonoid_substTagOp_word6 k _ (by simp)]; simp [mul_assoc]
  have h4 : ∀ (a b c d : Tag m₀), evalWordMonoid (substTagOp k) (word6 [a, b, c, d]) =
      substTagOp k a * substTagOp k b * substTagOp k c * substTagOp k d := fun a b c d ↦ by
    rw [evalWordMonoid_substTagOp_word6 k _ (by simp)]; simp [mul_assoc]
  have hne_head : ∀ {a b : Tag m₀} {l₁ l₂ : List (Tag m₀)}, a ≠ b → word6 (a :: l₁) ≠ word6 (b :: l₂) := by
    intro a b l₁ l₂ hab heq
    have h := congrFun heq ⟨5, by decide⟩
    simp only [word6, padRightWord, List.getD] at h
    exact hab h
  have hne_1_2 : ∀ {a b c : Tag m₀} {l : List (Tag m₀)}, c ≠ tagU → word6 [a] ≠ word6 (b :: c :: l) := by
    intro a b c l hc heq
    have h := congrFun heq ⟨4, by decide⟩
    simp only [word6, padRightWord, List.getD] at h
    exact hc h.symm
  cases slot with
  | inl p =>
    rcases p with ⟨s | J, pos, u⟩
    · simp only [longStructLawWord]
      have hne : tagScalar s ≠ tagPosUnit pos u := fun h ↦ by
        have := namedTagEmb.injective h; cases this
      rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagScalar, substTagOp_tagPosUnit,
        opScalar_comm_ofUniformPosMat, sub_self]
    · simp only [longStructLawWord]
      by_cases hp : pos ∉ J.activePos
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
        have hne : tagStep J ≠ tagPosUnit pos u := fun h ↦ by
          have := namedTagEmb.injective h; cases this
        rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagStep, substTagOp_tagPosUnit]
        rw [opStep_comm_ofUniformPosMat_of_posUnit]
        · exact sub_self _
        · intro q hq i₁ i₂
          have hqp : pos ≠ q := fun h ↦ hp (h ▸ hq)
          cases u <;> rw [posUnitKindMat] <;>
            simp [posD, posX, posF, posUnit_comm_of_ne hqp]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
  | inr s =>
    cases s with
    | scalarSupport s =>
      simp only [longStructLawWord]
      have hne : word6 [tagScalar s] ≠ word6 [tagLabelProj s.tgt, tagScalar s, tagLabelProj s.src] :=
        hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, h1, h3, substTagOp_tagScalar, substTagOp_tagLabelProj,
        substTagOp_tagLabelProj, opScalar_support, sub_self]
    | scalarCommConst0 s c =>
      simp only [longStructLawWord]
      by_cases hc : c.isUniformConst
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
        have hne : tagScalar s ≠ namedTagEmb (Sum.inl c) := fun h ↦ by
          have h1' := Sum.inl.inj (namedTagEmb.injective h)
          cases h1'; simp [NamedTagConst0.isUniformConst, NamedTagConst0.isConstant] at hc
        have hsub : substTagOp k (namedTagEmb (Sum.inl c)) =
            CommonOp.ofUniformPosMat (const0Mat k Vertex.p c) := by
          rw [substTagOp_namedTagEmb, substTagNamed]
          cases c <;> first
            | (simp [NamedTagConst0.isUniformConst, NamedTagConst0.isConstant] at hc; done)
            | rfl
        rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagScalar, hsub,
          opScalar_comm_ofUniformPosMat, sub_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | scalarCommBlock s blk =>
      simp only [longStructLawWord]
      have hne : tagScalar s ≠ namedTagEmb (Sum.inr (Sum.inr blk)) := fun h ↦ by
        have := namedTagEmb.injective h; cases this
      have hsub : substTagOp k (namedTagEmb (Sum.inr (Sum.inr blk))) =
          CommonOp.ofUniformPosMat (constPosMat k Vertex.p (namedTagEmb (Sum.inr (Sum.inr blk)))) := by
        rw [substTagOp_namedTagEmb, constPosMat_namedTagEmb]
        rcases blk with ⟨r, ⟨I, bk⟩ | ⟨J, sub, mk⟩⟩ <;> rfl
      rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagScalar, hsub,
        opScalar_comm_ofUniformPosMat, sub_self]
    | rowSupport f =>
      simp only [longStructLawWord]
      have hne : word6 [tagRow f] ≠
          word6 [tagProj .star, tagLabelProj (.line f.a), tagRow f, tagLabelProj f.base.v.1] :=
        hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, h1, h4, substTagOp_tagRow, substTagOp_tagProj,
        substTagOp_tagLabelProj, substTagOp_tagLabelProj, ProjTag.support, ← projStar, opRow_support, sub_self]
    | colSupport f =>
      simp only [longStructLawWord]
      have hne : word6 [tagCol f] ≠
          word6 [tagLabelProj f.base.w.1, tagCol f, tagLabelProj (.line f.a), tagProj .star] :=
        hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, h1, h4, substTagOp_tagCol, substTagOp_tagLabelProj,
        substTagOp_tagLabelProj, substTagOp_tagProj, ProjTag.support, ← projStar, opCol_support, sub_self]
    | stepSingSupport a =>
      simp only [longStructLawWord]
      have hne : word6 [tagStep (.singleton a)] ≠
          word6 [tagLabelProj (.line a.succ), tagStep (.singleton a),
            tagLabelProj (.line a.castSucc), tagProj (.slot a)] :=
        hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, h1, h4, substTagOp_tagStep, substTagOp_tagLabelProj,
        substTagOp_tagLabelProj, substTagOp_tagProj]
      have hsrc : (StepInterval.singleton a).src = .line a.castSucc := rfl
      have htgt : (StepInterval.singleton a).tgt = .line a.succ := by
        simp [StepInterval.singleton, StepInterval.tgt]; exact Fin.ext (by simp)
      have hhas : (StepInterval.singleton a).hasSlot a = true := by
        simp [StepInterval.singleton, StepInterval.hasSlot]
      rw [← hsrc, ← htgt, opStep_end_support, ProjTag.support, ← projSlot,
        opStep_mul_projSlot k _ hhas, sub_self]
    | stepSplit J c =>
      simp only [longStructLawWord]
      have hne : word6 [tagStep J.1] ≠ word6 [tagStep (splitLater J c), tagStep (splitEarlier J c)] := by
        apply hne_head; intro h
        have h1' := Sum.inl.inj (namedTagEmb.injective h)
        simp only [NamedTagConst0.stepVar.injEq] at h1'
        have hlen := congrArg StepInterval.len h1'
        simp only [splitLater] at hlen
        have := c.isLt; omega
      rw [WordLaw.eval_sub hne, h1, h2, substTagOp_tagStep, substTagOp_tagStep, substTagOp_tagStep,
        opStep_split, sub_self]
    | stepMultiEnd J =>
      simp only [longStructLawWord]
      have hne : word6 [tagStep J.1] ≠ word6 [tagLabelProj J.1.tgt, tagStep J.1, tagLabelProj J.1.src] :=
        hne_head (fun h ↦ by have := namedTagEmb.injective h; cases this)
      rw [WordLaw.eval_sub hne, h1, h3, substTagOp_tagStep, substTagOp_tagLabelProj,
        substTagOp_tagLabelProj, opStep_end_support, sub_self]
    | stepMultiInput J a =>
      simp only [longStructLawWord]
      by_cases ha : J.1.hasSlot a
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
        have hne : word6 [tagStep J.1, tagProj (.slot a)] ≠ word6 [tagStep J.1] :=
          (hne_1_2 (fun h ↦ by
            rw [tagProj, tagU, ← namedTagEmb_u] at h
            exact absurd (namedTagEmb.injective h) (by simp))).symm
        rw [WordLaw.eval_sub hne, h2, h1, substTagOp_tagStep, substTagOp_tagProj, ProjTag.support,
          ← projSlot, opStep_mul_projSlot k _ ha, sub_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | stepCommProj J P =>
      simp only [longStructLawWord]
      by_cases hd : Disjoint P.support J.activePos
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
        have hne : tagStep J ≠ tagProj P := fun h ↦ by have := namedTagEmb.injective h; cases this
        rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagStep, substTagOp_tagProj]
        rw [opStep_comm_ofUniformPosMat_of_posUnit]
        · exact sub_self _
        · intro p hp i₁ i₂
          exact projZeroSet_comm_posUnit m₀_pos (Finset.disjoint_right.mp hd hp) i₁ i₂
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | stepCommAuxR J c =>
      simp only [longStructLawWord]
      cases c with
      | none =>
        have hne : tagStep J ≠ tagOpRFull := fun h ↦ by have := namedTagEmb.injective h; cases this
        have hEq : substTagOp k tagOpRFull = CommonOp.ofUniformPosMat (opRFull m₀_pos) := by
          rw [tagOpRFull, substTagOp_namedTagEmb]; rfl
        rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagStep, hEq,
          opStep_comm_ofUniformPosMat_of_posUnit]
        · exact sub_self _
        · intro p hp i₁ i₂
          simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have h1' : auxPos1 ≠ p := fun h ↦ by have := J.hbound; simp [auxPos1] at h; omega
          have h2' : auxPos2 ≠ p := fun h ↦ by have := J.hbound; simp [auxPos2] at h; omega
          rw [opRFull, Matrix.mul_assoc, opR_comm_posUnit m₀_pos h2', ← Matrix.mul_assoc,
            opR_comm_posUnit m₀_pos h1', Matrix.mul_assoc]
      | some c' =>
        have hne : tagStep J ≠ tagOpR c' := fun h ↦ by have := namedTagEmb.injective h; cases this
        have hEq : substTagOp k (tagOpR c') =
            CommonOp.ofUniformPosMat (opR m₀_pos (if c'.val = 0 then auxPos1 else auxPos2)) := by
          rw [tagOpR, substTagOp_namedTagEmb]; rfl
        rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagStep, hEq,
          opStep_comm_ofUniformPosMat_of_posUnit]
        · exact sub_self _
        · intro p hp i₁ i₂
          simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hne' : (if c'.val = 0 then auxPos1 else auxPos2) ≠ p := by
            split_ifs <;> intro h <;> have := J.hbound <;> simp [auxPos1, auxPos2] at h <;> omega
          exact opR_comm_posUnit m₀_pos hne' i₁ i₂
    | stepCommDisjL J j =>
      simp only [longStructLawWord]
      by_cases hj : (⟨j.val, by omega⟩ : Fin 26) ∉ J.activePos
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
        have hne : tagStep J ≠ tagOpL j := fun h ↦ by have := namedTagEmb.injective h; cases this
        have hEq : substTagOp k (tagOpL j) = CommonOp.ofUniformPosMat (opL m₀_pos ⟨j.val, by omega⟩) := by
          rw [tagOpL, substTagOp_namedTagEmb]; rfl
        rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagStep, hEq,
          opStep_comm_ofUniformPosMat_of_posUnit]
        · exact sub_self _
        · intro p hp i₁ i₂
          exact opL_comm_posUnit m₀_pos (fun (h : (⟨j.val, by omega⟩ : Fin 26) = p) ↦ hj (h ▸ hp)) i₁ i₂
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | stepCommDisjU J a c =>
      simp only [longStructLawWord]
      by_cases ha : !J.hasSlot a
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
        have hnot1 : slotPos1 a ∉ J.activePos := by
          simp only [Bool.not_eq_true', StepInterval.hasSlot, decide_eq_false_iff_not] at ha
          simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos1]
          omega
        have hnot2 : slotPos2 a ∉ J.activePos := by
          simp only [Bool.not_eq_true', StepInterval.hasSlot, decide_eq_false_iff_not] at ha
          simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos2]
          omega
        cases c with
        | none =>
          have hne : tagStep J ≠ tagOpUSlot a := fun h ↦ by have := namedTagEmb.injective h; cases this
          have hEq : substTagOp k (tagOpUSlot a) = CommonOp.ofUniformPosMat (opUSlot m₀_pos a) := by
            rw [tagOpUSlot, substTagOp_namedTagEmb]; rfl
          rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagStep, hEq,
            opStep_comm_ofUniformPosMat_of_posUnit]
          · exact sub_self _
          · intro p hp i₁ i₂
            have hp1 : slotPos1 a ≠ p := fun h ↦ hnot1 (h ▸ hp)
            have hp2 : slotPos2 a ≠ p := fun h ↦ hnot2 (h ▸ hp)
            simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have ha1 : auxPos1 ≠ p := fun h ↦ by have := J.hbound; simp [auxPos1] at h; omega
            have ha2 : auxPos2 ≠ p := fun h ↦ by have := J.hbound; simp [auxPos2] at h; omega
            rw [opUSlot, Matrix.mul_assoc, opU_comm_posUnit m₀_pos hp2 ha2, ← Matrix.mul_assoc,
              opU_comm_posUnit m₀_pos hp1 ha1, Matrix.mul_assoc]
        | some c' =>
          have hne : tagStep J ≠ tagOpU a c' := fun h ↦ by have := namedTagEmb.injective h; cases this
          have hEq : substTagOp k (tagOpU a c') =
              CommonOp.ofUniformPosMat (if c'.val = 0 then opU m₀_pos (slotPos1 a) auxPos1
                else opU m₀_pos (slotPos2 a) auxPos2) := by
            rw [tagOpU, substTagOp_namedTagEmb]; rfl
          rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagStep, hEq,
            opStep_comm_ofUniformPosMat_of_posUnit]
          · exact sub_self _
          · intro p hp i₁ i₂
            have hp1 : slotPos1 a ≠ p := fun h ↦ hnot1 (h ▸ hp)
            have hp2 : slotPos2 a ≠ p := fun h ↦ hnot2 (h ▸ hp)
            simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have ha1 : auxPos1 ≠ p := fun h ↦ by have := J.hbound; simp [auxPos1] at h; omega
            have ha2 : auxPos2 ≠ p := fun h ↦ by have := J.hbound; simp [auxPos2] at h; omega
            split_ifs
            · exact opU_comm_posUnit m₀_pos hp1 ha1 i₁ i₂
            · exact opU_comm_posUnit m₀_pos hp2 ha2 i₁ i₂
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | stepCommDisjLPre J I step =>
      simp only [longStructLawWord]
      by_cases hd : I.1.isDisjoint J
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
        have hne : tagStep J ≠ tagOpLPrefix I step := fun h ↦ by have := namedTagEmb.injective h; cases this
        have hEq : substTagOp k (tagOpLPrefix I step) =
            CommonOp.ofUniformPosMat (opLRange m₀_pos (2 * I.1.start.val) (step.val + 1)
              (by have := I.1.hbound; omega)) := by
          rw [tagOpLPrefix, substTagOp_namedTagEmb]; rfl
        rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagStep, hEq,
          opStep_comm_ofUniformPosMat_of_posUnit]
        · exact sub_self _
        · intro p hp i₁ i₂
          simp only [StepInterval.isDisjoint, decide_eq_true_eq] at hd
          simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact opLRange_comm_posUnit m₀_pos (2 * I.1.start.val) (step.val + 1)
            (by have := I.1.hbound; omega) (by have := step.isLt; omega) i₁ i₂
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | stepCommDisjBlk J I r bk =>
      simp only [longStructLawWord]
      by_cases hd : I.1.isDisjoint J
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
        have hne : tagStep J ≠ tagBlock I r bk := fun h ↦ by have := namedTagEmb.injective h; cases this
        have hEq : substTagOp k (tagBlock I r bk) =
            CommonOp.ofUniformPosMat (blockKindMat k I r bk) := by
          rw [tagBlock, substTagOp_namedTagEmb]; rfl
        rw [WordLaw.eval_sub (hne_head hne), h2, h2, substTagOp_tagStep, hEq,
          opStep_comm_ofUniformPosMat_of_posUnit]
        · exact sub_self _
        · intro p hp i₁ i₂
          simp only [StepInterval.isDisjoint, decide_eq_true_eq] at hd
          simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hpI : p ∉ I.1.activePos := by
            simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hpI' : ¬ (2 * I.1.start.val ≤ p.val ∧ p.val < 2 * (I.1.start.val + I.1.len)) := by omega
          have ha1 : p ≠ auxPos1 := by have := J.hbound; intro h; simp [auxPos1] at h; omega
          have ha2 : p ≠ auxPos2 := by have := J.hbound; intro h; simp [auxPos2] at h; omega
          have hZ : ∀ s, maskZMat k I r s * posUnit p i₁ i₂ = posUnit p i₁ i₂ * maskZMat k I r s := fun s ↦
            diagMask_comm_posUnit_of_indep _ (lineMask_indep I r s hpI ha1 ha2) i₁ i₂
          have hR : opRFull (k := k) m₀_pos * posUnit p i₁ i₂ = posUnit p i₁ i₂ * opRFull m₀_pos := by
            rw [opRFull, Matrix.mul_assoc, opR_comm_posUnit m₀_pos ha2.symm, ← Matrix.mul_assoc,
              opR_comm_posUnit m₀_pos ha1.symm, Matrix.mul_assoc]
          have hL : opLRange (k := k) m₀_pos (2 * I.1.start.val) (2 * I.1.len)
              (by have := I.1.hbound; omega) * posUnit p i₁ i₂ =
            posUnit p i₁ i₂ * opLRange m₀_pos (2 * I.1.start.val) (2 * I.1.len)
              (by have := I.1.hbound; omega) :=
            opLRange_comm_posUnit m₀_pos (2 * I.1.start.val) (2 * I.1.len)
              (by have := I.1.hbound; omega) (by omega) i₁ i₂
          cases bk with
          | maskZ s => exact hZ s
          | zr s =>
            simp only [blockKindMat, zrMat]
            rw [Matrix.mul_assoc, hR, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc]
          | lzr s =>
            simp only [blockKindMat, lzrMat, zrMat]
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hR, ← Matrix.mul_assoc (maskZMat k I r s),
              hZ, Matrix.mul_assoc, ← Matrix.mul_assoc (opLRange _ _ _ _), hL,
              Matrix.mul_assoc]
          | ulzr s =>
            have h := blockMaskOp_comm_posUnit_outside (k := k) m₀_pos I.1.start I.1.len I.1.hpos
              I.1.hbound (lineMask I r s) hpI' ha1 ha2 (lineMask_indep I r s hpI ha1 ha2) i₁ i₂
            simpa only [blockKindMat, ulzrMat, lzrMat, zrMat, maskZMat, Matrix.mul_assoc] using h
          | blockQ =>
            have h := fun s ↦ blockMaskOp_comm_posUnit_outside (k := k) m₀_pos I.1.start I.1.len I.1.hpos
              I.1.hbound (lineMask I r s) hpI' ha1 ha2 (lineMask_indep I r s hpI ha1 ha2) i₁ i₂
            simp only [blockKindMat, blockQMat, ulzrMat, lzrMat, zrMat, maskZMat,
              Matrix.sub_mul, Matrix.mul_sub]
            have ht := h true; have hf := h false
            simp only [Matrix.mul_assoc] at ht hf ⊢
            rw [ht, hf]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
        simp [zeroWordLaw, WordLaw.eval, SignedCoeff.act]
    | extraDefLaw e =>
      exact substTagOp_satisfies_extraDef k e
    | shortMaskLaw4 I r s =>
      have hEq : (longStructLawWord (Sum.inr (.shortMaskLaw4 I r s))).eval (evalWordMonoid (substTagOp k)) =
          CommonOp.ofPosMat (fun i ↦
            (longStructLawWord (Sum.inr (.shortMaskLaw4 I r s))).eval (evalWordMonoid (constPosMat k i))) := by
        unfold WordLaw.eval
        rw [CommonOp.ofPosMat_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases h0 : longStructLawWord (Sum.inr (.shortMaskLaw4 I r s)) w = .zero
        · simp [h0, SignedCoeff.act]
        · have hall : ∀ j : Fin 6, isConstTag (w j) = true := by
            simp only [longStructLawWord, WordLaw.subPred] at h0
            split_ifs at h0 with h1 h2
            · subst h1
              intro j; unfold word6 padRightWord
              by_cases hj : 6 - 1 - j.val = 0
              · simp only [hj, List.getD]; exact isConstTag_tagBlock _ _ _
              · have hge : [tagMaskZ ⟨I.1, Or.inl I.2⟩ r s].length ≤ 6 - 1 - j.val := by simp; omega
                change isConstTag (padRightWord m₀_pos 6 [tagMaskZ ⟨I.1, Or.inl I.2⟩ r s] j) = true
                rw [padRightWord_apply_of_ge m₀_pos 6 _ j hge]; exact isConstTag_tagU
            · rcases h2 with ⟨xy, _, rfl⟩
              intro j
              fin_cases j <;>
                simp only [shortLaw4Word, word6, padRightWord, List.getD] <;>
                exact isConstTag_tagD _ _
            · exact absurd rfl h0
          have hw : evalWordMonoid (substTagOp k) w =
              CommonOp.ofPosMat (fun i ↦ evalWordMonoid (constPosMat k i) w) := by
            have hstep : ∀ (l : List (Tag m₀)), (∀ t ∈ l, isConstTag t = true) →
                (l.map (substTagOp k)).prod =
                  CommonOp.ofPosMat (fun i ↦ (l.map (constPosMat k i)).prod) := by
              intro l hl
              induction l with
              | nil => simp [CommonOp.ofPosMat_one]
              | cons a t ih =>
                simp only [List.map_cons, List.prod_cons]
                rw [substTagOp_of_isConst k (hl a (List.mem_cons_self ..)),
                  ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)), ← CommonOp.ofPosMat_mul]
            have h6 : evalWordMonoid (substTagOp k) w =
                ((List.ofFn (fun j : Fin 6 ↦ w ⟨5 - j.val, by omega⟩)).map (substTagOp k)).prod := by
              simp [evalWordMonoid]
            have h6' : ∀ i : Vertex, evalWordMonoid (constPosMat k i) w =
                ((List.ofFn (fun j : Fin 6 ↦ w ⟨5 - j.val, by omega⟩)).map (constPosMat k i)).prod := by
              intro i; simp [evalWordMonoid]
            rw [h6]
            simp_rw [h6']
            apply hstep
            intro t ht
            rw [List.mem_ofFn] at ht
            rcases ht with ⟨j, rfl⟩
            exact hall _
          cases hLw : longStructLawWord (Sum.inr (.shortMaskLaw4 I r s)) w with
          | zero => exact absurd hLw h0
          | pos => simp [SignedCoeff.act, hw]
          | neg => simp [SignedCoeff.act, hw, CommonOp.ofPosMat_neg]
      rw [hEq]
      simp_rw [constPosMat_satisfies_law4]
      exact CommonOp.ofPosMat_zero

/-! #### Embedding `CommonOp k` into `PathMat k m₀` and defining `substArrow` / `substPath` / `substPoly` -/

/-- Embed a `CommonOp k` into `PathMat k m₀ (.line a) (.line b)` (zero on extra coordinates). -/
noncomputable def embedLineOp (a b : Fin 13) (T : CommonOp k) : PathMat k m₀ (.line a) (.line b) :=
  fun i j α β ↦
    match α, β with
    | .common h₁, .common h₂ => T i j (hIdxEquivPos m₀ h₁) (hIdxEquivPos m₀ h₂)
    | _, _ => 0

lemma embedLineOp_mul (a b c : Fin 13) (S T : CommonOp k) :
    PathMat.mul (embedLineOp k b c S) (embedLineOp k a b T) = embedLineOp k a c (S * T) := by
  funext i l α γ
  cases α with
  | extra h₁ h₂ =>
      simp only [PathMat.mul, embedLineOp]
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro β _
      cases β <;> simp
  | common h₁ =>
    cases γ with
    | extra h₁' h₂' =>
        simp only [PathMat.mul, embedLineOp]
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro β _
        cases β <;> simp
    | common h₃ =>
        rw [PathMat.mul, embedLineOp, CommonOp.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        -- Sum over CoordIdx m₀ (.line b) j = common HIdx + (maybe extra)
        have hsum : (∑ β : CoordIdx m₀ (.line b) j,
            PathPoly.comp (embedLineOp k b c S j l β (.common h₃))
              (embedLineOp k a b T i j (.common h₁) β)) =
            ∑ h₂ : HIdx m₀, PathPoly.comp
              (S j l (hIdxEquivPos m₀ h₂) (hIdxEquivPos m₀ h₃))
              (T i j (hIdxEquivPos m₀ h₁) (hIdxEquivPos m₀ h₂)) := by
          by_cases hbj : Vertex.line b = j
          · subst hbj
            let ex : CoordIdx m₀ (.line b) (.line b) := .extra rfl (by intro h; cases h)
            have hex : PathPoly.comp (embedLineOp k b c S (.line b) l ex (.common h₃))
                (embedLineOp k a b T i (.line b) (.common h₁) ex) = 0 := by
              simp [ex, embedLineOp]
            rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ ex), hex, add_zero]
            refine Finset.sum_bij (fun β _ ↦ match β with | .common h => h | .extra _ _ => hZero m₀_pos)
              (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
            · intro β₁ h₁' β₂ h₂' heq
              cases β₁ with
              | extra _ _ => exact absurd rfl (Finset.mem_erase.mp h₁').1
              | common c₁ =>
                cases β₂ with
                | extra _ _ => exact absurd rfl (Finset.mem_erase.mp h₂').1
                | common c₂ => exact congrArg CoordIdx.common heq
            · intro h _
              exact ⟨.common h, Finset.mem_erase.mpr ⟨by simp [ex], Finset.mem_univ _⟩, rfl⟩
            · intro β hβ
              cases β with
              | common h => rfl
              | extra _ _ => exact absurd rfl (Finset.mem_erase.mp hβ).1
          · refine Finset.sum_bij (fun β _ ↦ match β with | .common h => h | .extra h' _ => absurd h' hbj)
              (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
            · intro β₁ _ β₂ _ heq
              cases β₁ with
              | extra h' _ => exact absurd h' hbj
              | common h₁' =>
                cases β₂ with
                | extra h' _ => exact absurd h' hbj
                | common h₂' =>
                  have heq' : h₁' = h₂' := heq
                  rw [heq']
            · intro h _
              exact ⟨.common h, Finset.mem_univ _, rfl⟩
            · intro β _
              cases β with
              | extra h' _ => exact absurd h' hbj
              | common h => rfl
        exact hsum.trans (Fintype.sum_equiv (hIdxEquivPos m₀) _ _ (fun _ ↦ rfl))

lemma embedLineOp_add (a b : Fin 13) (S T : CommonOp k) :
    embedLineOp k a b (S + T) = embedLineOp k a b S + embedLineOp k a b T := by
  funext i j α β; cases α <;> cases β <;> simp [embedLineOp]

lemma embedLineOp_sub (a b : Fin 13) (S T : CommonOp k) :
    embedLineOp k a b (S - T) = embedLineOp k a b S - embedLineOp k a b T := by
  funext i j α β; cases α <;> cases β <;> simp [embedLineOp]

lemma embedLineOp_neg (a b : Fin 13) (T : CommonOp k) :
    embedLineOp k a b (-T) = -embedLineOp k a b T := by
  funext i j α β; cases α <;> cases β <;> simp [embedLineOp]

lemma embedLineOp_zero (a b : Fin 13) : embedLineOp k a b 0 = 0 := by
  funext i j α β; cases α <;> cases β <;> simp [embedLineOp]

lemma embedLineOp_smul (a b : Fin 13) (c : k) (T : CommonOp k) :
    embedLineOp k a b (c • T) = c • embedLineOp k a b T := by
  funext i j α β; cases α <;> cases β <;> simp [embedLineOp]

lemma embedLineOp_sum {ι : Type*} (s : Finset ι) (a b : Fin 13) (f : ι → CommonOp k) :
    embedLineOp k a b (∑ x ∈ s, f x) = ∑ x ∈ s, embedLineOp k a b (f x) := by
  funext i j α β; cases α <;> cases β <;> simp [embedLineOp]

/-- Matrix unit in `PathMat k m₀ v w` for a `K`-arrow `e : KUnit m₀ v w`. -/
noncomputable def kUnitPathMat {v w : Vertex} (e : KUnit m₀ v w) : PathMat k m₀ v w :=
  fun i j α β ↦
    if hi : i = e.label then
      if hj : j = e.label then
        if (hi ▸ α) = e.srcCoord ∧ (hj ▸ β) = e.dstCoord then
          hi.symm ▸ hj.symm ▸ PathPoly.one e.label
        else 0
      else 0
    else 0

lemma kUnitPathMat_mul {u v w : Vertex} (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) :
    PathMat.mul (kUnitPathMat k e₂) (kUnitPathMat k e₁) =
      match e₂.comp? e₁ with
      | some e => kUnitPathMat k e
      | none => 0 := by
  rcases e₁ with ⟨l₁, α₁, β₁⟩
  rcases e₂ with ⟨l₂, β₂, γ₂⟩
  funext i j α γ
  simp only [PathMat.mul]
  by_cases h12 : l₁ = l₂
  · subst h12
    by_cases hβ : β₁ = β₂
    · subst hβ
      simp only [KUnit.comp?_same]
      rw [Finset.sum_eq_single l₁]
      · rw [Finset.sum_eq_single β₁]
        · by_cases hi : i = l₁
          · subst hi
            by_cases hj : j = i
            · subst hj
              by_cases hα : α = α₁ <;> by_cases hγ : γ = γ₂ <;> simp [kUnitPathMat, hα, hγ]
            · simp [kUnitPathMat, hj]
          · simp [kUnitPathMat, hi]
        · intro β _ hne; simp [kUnitPathMat, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr; apply Finset.sum_eq_zero; intro β _; simp [kUnitPathMat, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [KUnit.comp?_same_iff, hβ, ↓reduceIte, Pi.zero_apply]
      apply Finset.sum_eq_zero; intro r _
      apply Finset.sum_eq_zero; intro β _
      by_cases hr : r = l₁
      · subst hr
        by_cases hβ1 : β = β₁
        · subst hβ1; simp [kUnitPathMat, hβ]
        · simp [kUnitPathMat, hβ1]
      · simp [kUnitPathMat, hr]
  · simp only [KUnit.comp?_ne_label h12, Pi.zero_apply]
    apply Finset.sum_eq_zero; intro r _
    apply Finset.sum_eq_zero; intro β _
    by_cases hr1 : r = l₁
    · subst hr1; simp [kUnitPathMat, h12]
    · simp [kUnitPathMat, hr1]

/-- Matrix substitution on a single arrow of `CQuiver m₀`. -/
noncomputable def substArrow {v w : Vertex} : CArrow m₀ v w → PathMat k m₀ v w
  | .kUnit _ e => kUnitPathMat k e
  | .step a y hv hw => hv ▸ hw ▸ embedLineOp k a.castSucc a.succ (substTagOp k y)

/-- Matrix substitution on a path in `CQuiver m₀`. -/
noncomputable def substPath {u w : Vertex} : CPath m₀ u w → PathMat k m₀ u w
  | .nil => PathMat.id u
  | .cons α p => PathMat.mul (substArrow k α) (substPath p)

lemma substPath_comp {u v w : Vertex} (p₂ : CPath m₀ v w) (p₁ : CPath m₀ u v) :
    substPath k (CPath.comp p₂ p₁) = PathMat.mul (substPath k p₂) (substPath k p₁) := by
  induction p₂ with
  | nil => simp [substPath, PathMat.id_mul]
  | cons α p₂' ih => simp [CPath.comp, substPath, ih, PathMat.mul_assoc]

/-- Matrix substitution on a path polynomial `PathPoly k m₀ u w`. -/
noncomputable def substPoly {u w : Vertex} (P : PathPoly k m₀ u w) : PathMat k m₀ u w :=
  P.sum fun p c ↦ c • substPath k p

@[simp]
lemma substPoly_zero {u w : Vertex} : substPoly k (0 : PathPoly k m₀ u w) = 0 := by
  simp [substPoly]

@[simp]
lemma substPoly_one (u : Vertex) : substPoly k (PathPoly.one u) = PathMat.id u := by
  simp [substPoly, PathPoly.one, substPath]

@[simp]
lemma substPoly_ofPath {u w : Vertex} (p : CPath m₀ u w) :
    substPoly k (PathPoly.ofPath p) = substPath k p := by
  simp [substPoly, PathPoly.ofPath]

@[simp]
lemma substPoly_ofArrow {u w : Vertex} (α : CArrow m₀ u w) :
    substPoly k (PathPoly.ofArrow α) = substArrow k α := by
  simp [PathPoly.ofArrow, CPath.single, substPath, PathMat.mul_id]

lemma substPoly_add {u w : Vertex} (P Q : PathPoly k m₀ u w) :
    substPoly k (P + Q) = substPoly k P + substPoly k Q := by
  unfold substPoly
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; rw [add_smul]

lemma substPoly_smul {u w : Vertex} (c : k) (P : PathPoly k m₀ u w) :
    substPoly k (c • P) = c • substPoly k P := by
  unfold substPoly
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp [Finsupp.sum, Finset.smul_sum, smul_smul]

lemma substPoly_neg {u w : Vertex} (P : PathPoly k m₀ u w) :
    substPoly k (-P) = -substPoly k P := by
  rw [← neg_one_smul k P, substPoly_smul]
  exact neg_one_smul k (substPoly k P)

lemma substPoly_sub {u w : Vertex} (P Q : PathPoly k m₀ u w) :
    substPoly k (P - Q) = substPoly k P - substPoly k Q := by
  rw [sub_eq_add_neg, substPoly_add, substPoly_neg, ← sub_eq_add_neg]

lemma substPoly_sum {ι : Type*} (s : Finset ι) {u w : Vertex} (f : ι → PathPoly k m₀ u w) :
    substPoly k (∑ x ∈ s, f x) = ∑ x ∈ s, substPoly k (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, substPoly_add, ih, Finset.sum_insert ha]

lemma substPoly_comp {u v w : Vertex} (Q : PathPoly k m₀ v w) (P : PathPoly k m₀ u v) :
    substPoly k (PathPoly.comp Q P) = PathMat.mul (substPoly k Q) (substPoly k P) := by
  unfold PathPoly.comp
  rw [Finsupp.sum]
  rw [substPoly_sum]
  have hL : ∀ p₂ ∈ Q.support,
      substPoly k (P.sum fun p₁ c₁ ↦ Finsupp.single (CPath.comp p₂ p₁) (Q p₂ * c₁)) =
      PathMat.mul (Q p₂ • substPath k p₂) (substPoly k P) := by
    intro p₂ _
    rw [Finsupp.sum, substPoly_sum]
    unfold substPoly
    rw [Finsupp.sum, PathMat.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp), substPath_comp, PathMat.smul_mul, PathMat.mul_smul,
      smul_smul, mul_comm]
  rw [Finset.sum_congr rfl hL, ← PathMat.sum_mul]
  rfl

lemma substPath_wordPath (J : StepInterval) (w : Fin J.len → Tag m₀) :
    substPath k (J.wordPath w) =
      embedLineOp k J.start.castSucc ⟨J.start.val + J.len, by have := J.hbound; omega⟩
        (evalWordMonoid (substTagOp k) w) := by
  -- Prove by induction on len ≥ 1 for wordPathAux
  suffices ∀ (s len : ℕ) (hpos : 0 < len) (hb : s + len ≤ 12) (w : Fin len → Tag m₀),
      substPath k (StepInterval.wordPathAux s len hb w) =
        embedLineOp k ⟨s, by omega⟩ ⟨s + len, by omega⟩ (evalWordMonoid (substTagOp k) w) from
    this J.start.val J.len J.hpos J.hbound w
  intro s len hpos
  induction len with
  | zero => omega
  | succ len' ih =>
    intro hb w
    cases len' with
    | zero =>
      simp only [StepInterval.wordPathAux, substPath, PathMat.mul_id, substArrow]
      have h1 : evalWordMonoid (substTagOp k) w = substTagOp k (w ⟨0, by decide⟩) := by
        simp [evalWordMonoid]
      rw [h1]; rfl
    | succ len'' =>
      conv_lhs => rw [StepInterval.wordPathAux]
      simp only [substPath, substArrow]
      rw [ih (by omega) (by omega)]
      change PathMat.mul
        (embedLineOp k ⟨s + (len'' + 1), by omega⟩ ⟨s + (len'' + 1 + 1), by omega⟩
          (substTagOp k (w ⟨len'' + 1, by omega⟩)))
        (embedLineOp k ⟨s, by omega⟩ ⟨s + (len'' + 1), by omega⟩
          (evalWordMonoid (substTagOp k) (fun i ↦ w i.castSucc))) = _
      rw [embedLineOp_mul]
      congr 1

lemma substPoly_evalWordLawPoly (J : StepInterval) (L : WordLaw J.len m₀) :
    substPoly k (evalWordLawPoly k J L) =
      embedLineOp k J.start.castSucc ⟨J.start.val + J.len, by have := J.hbound; omega⟩
        (L.eval (evalWordMonoid (substTagOp k))) := by
  unfold evalWordLawPoly WordLaw.eval
  rw [substPoly_sum, embedLineOp_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases hL : L w with
  | zero => simp [SignedCoeff.act, embedLineOp_zero]; rfl
  | pos => simp [SignedCoeff.act, substPath_wordPath]; rfl
  | neg => simp [SignedCoeff.act, substPoly_neg, substPath_wordPath, embedLineOp_neg]; rfl

/-- **Fundamental vanishing theorem for `A'`:** matrix substitution sends EVERY structural
relation polynomial `structRelPoly k r` to `0` in the free path algebra! -/
theorem substPoly_structRel_eq_zero (r : StructRel) :
    substPoly k (structRelPoly k r) = 0 := by
  cases r with
  | kComp u v w huv hvw e₂ e₁ =>
    dsimp only [structRelPoly, StructRel.src, StructRel.tgt]
    cases hc : e₂.comp? e₁ with
    | none =>
      rw [substPoly_comp, substPoly_ofArrow, substPoly_ofArrow]
      dsimp only [substArrow]
      rw [kUnitPathMat_mul, hc]
    | some e =>
      rw [substPoly_sub, substPoly_comp, substPoly_ofArrow, substPoly_ofArrow, substPoly_ofArrow]
      dsimp only [substArrow]
      rw [kUnitPathMat_mul, hc, sub_self]
  | stepExtraIn a v y =>
    dsimp only [structRelPoly, StructRel.src, StructRel.tgt]
    rw [substPoly_comp, substPoly_ofArrow, substPoly_ofArrow]
    dsimp only [substArrow]
    funext i j α β
    simp only [PathMat.mul, Pi.zero_apply]
    apply Finset.sum_eq_zero; intro r _
    apply Finset.sum_eq_zero; intro γ _
    rcases γ with h | ⟨hvi, hvp⟩
    · have h0 : kUnitPathMat k (ScalarArrowIdx.toKUnit m₀ (.extraIn v a.castSucc)) i r α (.common h) = 0 := by
        unfold kUnitPathMat
        split_ifs with hi hr hboth
        · exfalso; have h2 := hboth.2
          simp only [ScalarArrowIdx.toKUnit] at h2
          rcases hr with rfl
          cases h2
        · rfl
        · rfl
        · rfl
      exact (congrArg (PathPoly.comp _) h0).trans (PathPoly.comp_zero _)
    · exact PathPoly.zero_comp _
  | stepExtraOut a w y =>
    dsimp only [structRelPoly, StructRel.src, StructRel.tgt]
    rw [substPoly_comp, substPoly_ofArrow, substPoly_ofArrow]
    dsimp only [substArrow]
    funext i j α β
    simp only [PathMat.mul, Pi.zero_apply]
    apply Finset.sum_eq_zero; intro r _
    apply Finset.sum_eq_zero; intro γ _
    rcases γ with h | ⟨hvi, hvp⟩
    · have h0 : kUnitPathMat k (ScalarArrowIdx.toKUnit m₀ (.extraOut a.succ w)) r j (.common h) β = 0 := by
        unfold kUnitPathMat
        split_ifs with hr hj hboth
        · exfalso; have h1 := hboth.1
          simp only [ScalarArrowIdx.toKUnit] at h1
          rcases hr with rfl
          cases h1
        · rfl
        · rfl
        · rfl
      exact (congrArg (fun x ↦ PathPoly.comp x _) h0).trans (PathPoly.zero_comp _)
    · have h0 : embedLineOp k a.castSucc a.succ (substTagOp k y) i r α (.extra hvi hvp) = 0 := by
        cases α <;> rfl
      exact (congrArg (PathPoly.comp _) h0).trans (PathPoly.comp_zero _)
  | constActionEq a base h κ =>
    dsimp only [structRelPoly, StructRel.src, StructRel.tgt]
    rw [substPoly_sub, substPoly_comp, substPoly_ofArrow, substPoly_ofArrow, substPoly_sum]
    dsimp only [substArrow]
    rw [substTagOp_of_isConst k κ.2]
    simp_rw [substPoly_smul, substPoly_ofArrow]
    dsimp only [substArrow]
    change _ - _ = (0 : PathMat k m₀ base.v.1 (.line a.succ))
    rw [sub_eq_zero]
    funext i j α β
    simp only [PathMat.mul, Finset.sum_apply, Pi.smul_apply]
    by_cases hi : i = base.label
    · subst hi
      by_cases hj : j = base.label
      · subst hj
        rw [Finset.sum_eq_single base.label]
        · rw [Finset.sum_eq_single (CoordIdx.common h : CoordIdx m₀ (.line a.castSucc) base.label)]
          · cases β with
            | extra _ _ =>
              simp only [embedLineOp, PathPoly.zero_comp]
              symm; apply Finset.sum_eq_zero; intro h' _
              simp [kUnitPathMat, InFamIdx.toKUnit]
            | common h' =>
              let h'H : HIdx m₀ := h'
              change (embedLineOp k a.castSucc a.succ (CommonOp.ofPosMat (fun l ↦ constPosMat k l κ.1))
                  base.label base.label (.common h) (.common h'H)).comp
                (kUnitPathMat k (InFamIdx.toKUnit m₀ ⟨base, a.castSucc⟩ h) base.label base.label α (.common h)) =
                ∑ h'' : HIdx m₀, constAction k base.label κ.1 h'' h •
                  kUnitPathMat k (InFamIdx.toKUnit m₀ ⟨base, a.succ⟩ h'') base.label base.label α (.common h'H)
              rw [Finset.sum_eq_single h'H]
              · by_cases hα : α = outsideCoordEquiv m₀ base.v.isOutside base.label base.srcCoord
                · simp only [embedLineOp, CommonOp.ofPosMat, ↓reduceDIte, kUnitPathMat,
                    InFamIdx.toKUnit, hα, and_self, ↓reduceIte, PathPoly.smul_comp, PathPoly.one_comp]
                  rw [constAction_apply]
                · unfold kUnitPathMat; simp [InFamIdx.toKUnit, hα]
              · intro h'' _ hh''
                have hne : (CoordIdx.common h'H : CoordIdx m₀ (.line a.succ) base.label) ≠
                    (CoordIdx.common h'' : CoordIdx m₀ (.line a.succ) base.label) :=
                  fun heq ↦ hh'' (CoordIdx.common.inj heq).symm
                unfold kUnitPathMat; simp [InFamIdx.toKUnit, hne]
              · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro γ _ hγ
            unfold kUnitPathMat; simp [InFamIdx.toKUnit, hγ]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro r _ hr
          apply Finset.sum_eq_zero; intro γ _
          unfold kUnitPathMat; simp [InFamIdx.toKUnit, hr]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · -- j ≠ base.label: both sides 0
        have hL : (∑ r : Vertex, ∑ γ : CoordIdx m₀ (.line a.castSucc) r,
            PathPoly.comp (embedLineOp k a.castSucc a.succ (CommonOp.ofPosMat (fun l ↦ constPosMat k l κ.1)) r j γ β)
              (kUnitPathMat k (InFamIdx.toKUnit m₀ ⟨base, a.castSucc⟩ h) base.label r α γ)) = 0 := by
          apply Finset.sum_eq_zero; intro r _
          apply Finset.sum_eq_zero; intro γ _
          by_cases hr : r = base.label
          · subst hr; cases γ <;> cases β <;> simp [embedLineOp, CommonOp.ofPosMat, Ne.symm hj]
          · unfold kUnitPathMat; simp [InFamIdx.toKUnit, hr]
        have hR : (∑ h' : HIdx m₀, constAction k base.label κ.1 h' h •
            kUnitPathMat k (InFamIdx.toKUnit m₀ ⟨base, a.succ⟩ h') base.label j α β) = 0 := by
          apply Finset.sum_eq_zero; intro h' _
          unfold kUnitPathMat; simp [InFamIdx.toKUnit, hj]
        rw [hL, hR]
    · -- i ≠ base.label: both sides 0
      have hL : (∑ r : Vertex, ∑ γ : CoordIdx m₀ (.line a.castSucc) r,
          PathPoly.comp (embedLineOp k a.castSucc a.succ (CommonOp.ofPosMat (fun l ↦ constPosMat k l κ.1)) r j γ β)
            (kUnitPathMat k (InFamIdx.toKUnit m₀ ⟨base, a.castSucc⟩ h) i r α γ)) = 0 := by
        apply Finset.sum_eq_zero; intro r _
        apply Finset.sum_eq_zero; intro γ _
        unfold kUnitPathMat; simp [InFamIdx.toKUnit, hi]
      have hR : (∑ h' : HIdx m₀, constAction k base.label κ.1 h' h •
          kUnitPathMat k (InFamIdx.toKUnit m₀ ⟨base, a.succ⟩ h') i j α β) = 0 := by
        apply Finset.sum_eq_zero; intro h' _
        unfold kUnitPathMat; simp [InFamIdx.toKUnit, hi]
      rw [hL, hR]
  | shortLine I s =>
    rcases I with ⟨⟨st, len, hpos, hb⟩, hlen⟩
    dsimp only at hlen; subst hlen
    dsimp only [structRelPoly, StructRel.src, StructRel.tgt]
    rw [substPoly_evalWordLawPoly, substTagOp_satisfies_shortLaw, embedLineOp_zero]; rfl
  | longLineStruct I s =>
    rcases I with ⟨⟨st, len, hpos, hb⟩, hlen⟩
    dsimp only at hlen; subst hlen
    dsimp only [structRelPoly, StructRel.src, StructRel.tgt]
    rw [substPoly_evalWordLawPoly, substTagOp_satisfies_longStructLaw, embedLineOp_zero]; rfl

end CommonOpAlg

end GorensteinSymmetry.Part1
