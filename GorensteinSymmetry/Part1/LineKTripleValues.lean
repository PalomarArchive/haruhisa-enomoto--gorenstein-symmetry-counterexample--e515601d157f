module

public import GorensteinSymmetry.Part1.LineExtraCompositionRead
public import GorensteinSymmetry.Part1.LineKRelationRead
public import GorensteinSymmetry.Part1.LineConstantOutgoingRead

/-! # The two reductions of a product of three matrix-unit letters

A word of three scalar, row or column letters can be reduced by applying
a product test to its last two letters or to its first two letters. When the
optional results of these tests again form product tests and both routes end
at the same optional letter, the two values agree.
-/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

set_option maxRecDepth 12000

/-- The polynomial of a product test, as a difference of a two-letter word and
its optional result. -/
@[expose] def testKPoly (t : TestKIdx) : FreeWordAlg k :=
  FreeWordAlg.word k [(testKLeftTags t).1, (testKLeftTags t).2] -
    (testKResultTag? t).elim 0 (fun b ↦ FreeWordAlg.word k [b])

private theorem HasVal.optTestK (L : Option TestKIdx) :
    HasVal k Φ (L.elim 0 (testKPoly k)) (L.elim 0 (fun t ↦ longOp k Φ (testKSlot t))) := by
  cases L with
  | none => exact HasVal.zero
  | some t =>
    have h := HasVal.testK k (Φ := Φ) t [] [] (by simp)
    simp only [List.nil_append, List.append_nil, evalTagList_nil, HomOp.one_lmul,
      HomOp.rmul_one] at h
    exact h

/-- Comparison of the two reductions of a three-letter product. Here `L`
continues the reduction of the last two letters, and `R` that of the first two. -/
theorem testK_triple_value (hΦ : IsStructuralClean k X Y Φ) (t₃₂ t₂₁ : TestKIdx)
    (hmid : (testKLeftTags t₃₂).2 = (testKLeftTags t₂₁).1) (L R : Option TestKIdx)
    (hL : (testKResultTag? t₃₂).map (fun b ↦ (b, (testKLeftTags t₂₁).2)) = L.map testKLeftTags)
    (hR : (testKResultTag? t₂₁).map (fun b ↦ ((testKLeftTags t₃₂).1, b)) = R.map testKLeftTags)
    (hres : L.bind testKResultTag? = R.bind testKResultTag?) :
    HomOp.rmul (longOp k Φ (testKSlot t₃₂)) (evalTagList k X.toCRep [(testKLeftTags t₂₁).2]) +
        L.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) =
      HomOp.lmul (evalTagList k Y.toCRep [(testKLeftTags t₃₂).1]) (longOp k Φ (testKSlot t₂₁)) +
        R.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) := by
  let ℓ₃ := (testKLeftTags t₃₂).1
  let ℓ₂ := (testKLeftTags t₂₁).1
  let ℓ₁ := (testKLeftTags t₂₁).2
  let W := FreeWordAlg.word k
  let F : FreeWordAlg k := (L.bind testKResultTag?).elim 0 (fun b ↦ W [b])
  have hA := HasVal.testK k (Φ := Φ) t₃₂ [] [ℓ₁] (by simp)
  have hB := HasVal.testK k (Φ := Φ) t₂₁ [ℓ₃] [] (by simp)
  simp only [List.nil_append, List.append_nil, List.cons_append, evalTagList_nil, HomOp.one_lmul,
    HomOp.rmul_one] at hA hB
  have hA' := hA.add (HasVal.optTestK k (Φ := Φ) L)
  have hB' := hB.add (HasVal.optTestK k (Φ := Φ) R)
  have hpA : W [ℓ₃, (testKLeftTags t₃₂).2, ℓ₁] -
      (testKResultTag? t₃₂).elim 0 (fun b ↦ W [b, ℓ₁]) + L.elim 0 (testKPoly k) =
      W [ℓ₃, ℓ₂, ℓ₁] - F := by
    rw [hmid]
    cases h₃₂ : testKResultTag? t₃₂ with
    | none =>
      rw [h₃₂, Option.map_none] at hL
      cases L with
      | none => simp [F, ℓ₂]
      | some t => cases hL
    | some b =>
      rw [h₃₂, Option.map_some] at hL
      cases L with
      | none => cases hL
      | some t =>
        have ht := (Option.some.inj hL).symm
        simp only [Option.elim, Option.bind_some, F, testKPoly, ht]
        abel
  have hpB : W [ℓ₃, ℓ₂, ℓ₁] -
      (testKResultTag? t₂₁).elim 0 (fun b ↦ W [ℓ₃, b]) + R.elim 0 (testKPoly k) =
      W [ℓ₃, ℓ₂, ℓ₁] - F := by
    change _ = _ - (L.bind testKResultTag?).elim 0 (fun b ↦ W [b])
    rw [hres]
    cases h₂₁ : testKResultTag? t₂₁ with
    | none =>
      rw [h₂₁, Option.map_none] at hR
      cases R with
      | none => simp
      | some t => cases hR
    | some b =>
      rw [h₂₁, Option.map_some] at hR
      cases R with
      | none => cases hR
      | some t =>
        have ht := (Option.some.inj hR).symm
        simp only [Option.elim, Option.bind_some, testKPoly, ht]
        abel
  rw [hpA] at hA'
  rw [hpB] at hB'
  exact hA'.eq_of_same_poly hΦ.toIsPreLineClean hB'

/-- The recovered value of the left-bracketed ordinary product term. -/
@[expose] def kAssocLeftVal {u v w z : Vertex} (huv : level u < level v)
    (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) : X.X u →ₗ[k] Y.X z :=
  match e₃.comp? e₂ with
  | none => 0
  | some e => readKComp k (Φ := Φ) huv (lt_trans hvw hwz) e e₁

/-- The recovered value of the right-bracketed ordinary product term. -/
@[expose] def kAssocRightVal {u v w z : Vertex} (huv : level u < level v)
    (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) : X.X u →ₗ[k] Y.X z :=
  match e₂.comp? e₁ with
  | none => 0
  | some e => readKComp k (Φ := Φ) (lt_trans huv hvw) hwz e₃ e

theorem kAssocLeftVal_none {u v w z : Vertex} (huv : level u < level v)
    (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) (h : e₃.comp? e₂ = none) :
    kAssocLeftVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ = 0 := by
  unfold kAssocLeftVal
  rw [h]

theorem kAssocLeftVal_some {u v w z : Vertex} (huv : level u < level v)
    (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) (e : KUnit m₀ v z)
    (h : e₃.comp? e₂ = some e) :
    kAssocLeftVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
      readKComp k (Φ := Φ) huv (lt_trans hvw hwz) e e₁ := by
  unfold kAssocLeftVal
  rw [h]

theorem kAssocRightVal_none {u v w z : Vertex} (huv : level u < level v)
    (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) (h : e₂.comp? e₁ = none) :
    kAssocRightVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ = 0 := by
  unfold kAssocRightVal
  rw [h]

theorem kAssocRightVal_some {u v w z : Vertex} (huv : level u < level v)
    (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) (e : KUnit m₀ u w)
    (h : e₂.comp? e₁ = some e) :
    kAssocRightVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
      readKComp k (Φ := Φ) (lt_trans huv hvw) hwz e₃ e := by
  unfold kAssocRightVal
  rw [h]

/-- The ordinary associativity expression vanishes once its four terms are
identified with the four values of a three-letter comparison. -/
theorem kAssoc_of_values (u v w z : Vertex) (huv : level u < level v)
    (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
    (A B OL OR : X.X u →ₗ[k] Y.X z) (h : A + OL = B + OR)
    (hA : (readKComp k (Φ := Φ) hvw hwz e₃ e₂).comp (X.toCRep.arrowMap (.kUnit huv e₁)) = A)
    (hB : (Y.toCRep.arrowMap (.kUnit hwz e₃)).comp (readKComp k (Φ := Φ) huv hvw e₂ e₁) = B)
    (hL : kAssocLeftVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ = OL)
    (hR : kAssocRightVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ = OR) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ))
      (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  have key : B - OL + OR - A = 0 := by
    have : B - OL + OR - A = (B + OR) - (A + OL) := by abel
    rw [this, h, sub_self]
  rw [← key, ← hA, ← hB, ← hL, ← hR]
  unfold kAssocExpr kAssocLeftVal kAssocRightVal
  simp only [map_sub, map_add, RelExpr.evalAssign_single, CPath.single, CRep.evalPath,
    LinearMap.comp_id, LinearMap.id_comp]
  congr 2
  · congr 1
    cases e₃.comp? e₂ with
    | none => exact map_zero _
    | some e =>
      simp only [RelExpr.evalAssign_single, CRep.evalPath, LinearMap.comp_id, LinearMap.id_comp]
      rfl
  · cases e₂.comp? e₁ with
    | none => exact map_zero _
    | some e =>
      simp only [RelExpr.evalAssign_single, CRep.evalPath, LinearMap.comp_id, LinearMap.id_comp]
      rfl

/-- The recovered product of two classified units is the entry of a value
whenever the paired reading of the classes is that entry. -/
theorem readKComp_eq_entry {v₀ v₁ v₂ : Vertex} (h₁ : v₀.level < v₁.level)
    (h₂ : v₁.level < v₂.level) (e₂ : KUnit m₀ v₁ v₂) (e₁ : KUnit m₀ v₀ v₁)
    (c₁ c₂ : KUnitClass) (hs : c₁.src = v₀) (hm₁ : c₁.tgt = v₁) (hm₂ : c₂.src = v₁)
    (ht : c₂.tgt = v₂) (he₁ : HEq e₁ c₁.toKUnit) (he₂ : HEq e₂ c₂.toKUnit)
    (M : HomOp k X.X Y.X) (x z : PosVec m₀)
    (hM : readKPair k (Φ := Φ) c₁ c₂ (hm₁.trans hm₂.symm) = M c₁.src c₂.tgt x z) :
    readKComp k (Φ := Φ) h₁ h₂ e₂ e₁ = M v₀ v₂ x z := by
  subst hs ht hm₁
  have transport (d₁ d₂ : KUnitClass) (hs' : d₁.src = c₁.src) (ht' : d₂.tgt = c₂.tgt)
      (hm' : d₁.tgt = d₂.src) (he₁' : d₁ = c₁) (he₂' : d₂ = c₂) :
      (hs' ▸ ht' ▸ readKPair k (Φ := Φ) d₁ d₂ hm') =
        readKPair k (Φ := Φ) c₁ c₂ (rfl.trans hm₂.symm) := by
    subst d₁ d₂
    rfl
  unfold readKComp
  rw [transport _ _ _ _ _ (KUnitClass.ofKUnit_of_heq h₁ e₁ c₁ rfl rfl he₁)
    (KUnitClass.ofKUnit_of_heq h₂ e₂ c₂ hm₂ rfl he₂)]
  exact hM

/-- Right multiplication by a scalar letter, at general endpoint names. -/
theorem HomOp.rmul_scalar_apply' (M : HomOp k X.X Y.X) (s : ScalarArrowIdx) {u v : Vertex}
    (hu : s.src = u) (hv : s.tgt = v) (huv : level u < level v) (e : KUnit m₀ u v)
    (he : HEq e (s.toKUnit m₀)) (j : Vertex) (x z : PosVec m₀) :
    HomOp.rmul M (X.toCRep.evalCommonOp (substTagOp k (tagScalar s))) u j x z =
      (M v j x z).comp (X.toCRep.arrowMap (.kUnit huv e)) := by
  subst hu hv
  cases eq_of_heq he
  exact HomOp.rmul_scalar_apply k M s j x z

/-- Left multiplication by a scalar letter, at general endpoint names. -/
theorem HomOp.scalar_lmul_apply' (M : HomOp k X.X Y.X) (s : ScalarArrowIdx) {v w : Vertex}
    (hv : s.src = v) (hw : s.tgt = w) (hvw : level v < level w) (e : KUnit m₀ v w)
    (he : HEq e (s.toKUnit m₀)) (i : Vertex) (x z : PosVec m₀) :
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar s))) M i w x z =
      (Y.toCRep.arrowMap (.kUnit hvw e)).comp (M i v x z) := by
  subst hv hw
  cases eq_of_heq he
  exact HomOp.scalar_lmul_apply k M s i x z

/-- Right multiplication by a row letter, at general endpoint names. -/
theorem HomOp.rmul_row_apply' (M : HomOp k X.X Y.X) (f : InFamIdx) (a : HIdx m₀) {u v : Vertex}
    (hu : f.base.v.1 = u) (hv : Vertex.line f.a = v) (huv : level u < level v)
    (e : KUnit m₀ u v) (he : HEq e (f.toKUnit m₀ a)) (j : Vertex) (z : PosVec m₀) :
    HomOp.rmul M (X.toCRep.evalCommonOp (substTagOp k (tagRow f))) u j (hIdxEquivPos m₀ a) z =
      (M v j (posZero m₀_pos) z).comp (X.toCRep.arrowMap (.kUnit huv e)) := by
  subst hu hv
  cases eq_of_heq he
  exact HomOp.rmul_row_apply k M f j a z

/-- An outgoing column carries the ordinary output arrow from the first
input coordinate. -/
theorem evalColEntry (Z : ARep k) (f : OutFamIdx) (i j : Vertex) (x z : PosVec m₀) :
    Z.toCRep.evalCommonOp (substTagOp k (tagCol f)) i j x z =
      if hi : i = .line f.a then
        if hj : j = f.base.w.1 then
          if x = posZero m₀_pos then hi.symm ▸ hj.symm ▸
            Z.toCRep.arrowMap (.kUnit (f.base.w.line_lt_level f.a)
              (f.toKUnit m₀ ((hIdxEquivPos m₀).symm z))) else 0
        else 0
      else 0 := by
  rw [substTagOp_tagCol]
  change Z.toCRep.evalPoly (opCol k f i j x z) = _
  unfold opCol
  split
  · rename_i hi
    subst i
    split
    · rename_i hj
      subst j
      by_cases hx : x = posZero m₀_pos <;> simp [hx, CRep.evalPoly_ofArrow]
    · simp
  · simp

theorem HomOp.col_lmul_apply (M : HomOp k X.X Y.X) (f : OutFamIdx) (i : Vertex)
    (x : PosVec m₀) (b : HIdx m₀) :
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagCol f))) M i f.base.w.1 x
        (hIdxEquivPos m₀ b) =
      (Y.toCRep.arrowMap (.kUnit (f.base.w.line_lt_level f.a) (f.toKUnit m₀ b))).comp
        (M i (.line f.a) x (posZero m₀_pos)) := by
  unfold HomOp.lmul
  rw [Finset.sum_eq_single (.line f.a)]
  · rw [Finset.sum_eq_single (posZero m₀_pos)]
    · simp only [evalColEntry, dite_true, ite_true, Equiv.symm_apply_apply]
    · intro y _ hy
      simp only [evalColEntry, dite_true, ite_eq_right hy, LinearMap.zero_comp]
    · simp
  · intro v _ hv
    simp only [evalColEntry, dite_eq_right hv, LinearMap.zero_comp, Finset.sum_const_zero]
  · simp

/-- Left multiplication by a column letter, at general endpoint names. -/
theorem HomOp.col_lmul_apply' (M : HomOp k X.X Y.X) (f : OutFamIdx) (b : HIdx m₀) {v w : Vertex}
    (hv : Vertex.line f.a = v) (hw : f.base.w.1 = w) (hvw : level v < level w)
    (e : KUnit m₀ v w) (he : HEq e (f.toKUnit m₀ b)) (i : Vertex) (x : PosVec m₀) :
    HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagCol f))) M i w x (hIdxEquivPos m₀ b) =
      (Y.toCRep.arrowMap (.kUnit hvw e)).comp (M i v x (posZero m₀_pos)) := by
  subst hv hw
  cases eq_of_heq he
  exact HomOp.col_lmul_apply k M f i x b

/-- An entry of a product test at a supported position depends only on the
recovered map there. -/
theorem testK_entry_congr (hΦ : IsStructuralClean k X Y Φ) (t : TestKIdx) (i j : Vertex)
    (x z x' z' : PosVec m₀) (hs : t.supportsEntry x z) (hs' : t.supportsEntry x' z')
    (hr : readKProduct k (Φ := Φ) t x z = readKProduct k (Φ := Φ) t x' z') :
    longOp k Φ (testKSlot t) i j x z = longOp k Φ (testKSlot t) i j x' z' := by
  rw [testKValue_read_array k hΦ, testKValue_read_array k hΦ]
  simp only [hs, hs', ite_true, hr]

theorem testK_entry_unsupported (hΦ : IsStructuralClean k X Y Φ) (t : TestKIdx) (i j : Vertex)
    (x z : PosVec m₀) (hs : ¬ t.supportsEntry x z) : longOp k Φ (testKSlot t) i j x z = 0 := by
  rw [testKValue_read_array k hΦ]
  simp only [hs, ite_false, dite_eq_ite, ite_self]

theorem evalTagList_single (Z : ARep k) (y : Tag m₀) :
    evalTagList k Z.toCRep [y] = Z.toCRep.evalCommonOp (substTagOp k y) := by
  simp only [evalTagList_cons, evalTagList_nil, mul_one]

/-- The associativity expression vanishes once the four terms are the
entries of the two reductions of a three-letter product. -/
theorem kAssoc_of_triple (hΦ : IsStructuralClean k X Y Φ) {u v w z : Vertex}
    (huv : level u < level v) (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) (t₃₂ t₂₁ : TestKIdx)
    (hmid : (testKLeftTags t₃₂).2 = (testKLeftTags t₂₁).1) (L R : Option TestKIdx)
    (hL : (testKResultTag? t₃₂).map (fun b ↦ (b, (testKLeftTags t₂₁).2)) = L.map testKLeftTags)
    (hR : (testKResultTag? t₂₁).map (fun b ↦ ((testKLeftTags t₃₂).1, b)) = R.map testKLeftTags)
    (hres : L.bind testKResultTag? = R.bind testKResultTag?) (x y : PosVec m₀)
    (hA : (readKComp k (Φ := Φ) hvw hwz e₃ e₂).comp (X.toCRep.arrowMap (.kUnit huv e₁)) =
      HomOp.rmul (longOp k Φ (testKSlot t₃₂))
        (X.toCRep.evalCommonOp (substTagOp k (testKLeftTags t₂₁).2)) u z x y)
    (hB : (Y.toCRep.arrowMap (.kUnit hwz e₃)).comp (readKComp k (Φ := Φ) huv hvw e₂ e₁) =
      HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (testKLeftTags t₃₂).1))
        (longOp k Φ (testKSlot t₂₁)) u z x y)
    (hLv : kAssocLeftVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
      L.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x y)
    (hRv : kAssocRightVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
      R.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x y) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ))
      (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  have h := testK_triple_value k hΦ t₃₂ t₂₁ hmid L R hL hR hres
  rw [evalTagList_single, evalTagList_single] at h
  exact kAssoc_of_values k u v w z huv hvw hwz e₃ e₂ e₁ _ _ _ _
    (congrArg (fun M : HomOp k X.X Y.X ↦ M u z x y) h) hA hB hLv hRv

/-! ### The three-scalar triples -/

theorem kAssoc_SSS (hΦ : IsStructuralClean k X Y Φ) (s₁ s₂ s₃ : ScalarArrowIdx) {u v w z : Vertex}
    (huv : level u < level v) (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
    (hu : s₁.src = u) (hv : s₁.tgt = v) (hv' : s₂.src = v) (hw : s₂.tgt = w)
    (hw' : s₃.src = w) (hz : s₃.tgt = z) (he₁ : HEq e₁ (s₁.toKUnit m₀))
    (he₂ : HEq e₂ (s₂.toKUnit m₀)) (he₃ : HEq e₃ (s₃.toKUnit m₀)) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ))
      (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  have h₁₂ : s₁.tgt = s₂.src := hv.trans hv'.symm
  have h₂₃ : s₂.tgt = s₃.src := hw.trans hw'.symm
  let x₀ := posZero m₀_pos
  have S₃₂ := dd_scalarResult s₃ s₂ h₂₃ e₃ e₂ hv' hw' hz he₂ he₃
  have S₂₁ := dd_scalarResult s₂ s₁ h₁₂ e₂ e₁ hu hv' hw he₁ he₂
  obtain ⟨L, hLt, hLv, hLs⟩ : ∃ L : Option TestKIdx,
      (testKResultTag? (.dd s₃ s₂ h₂₃)).map (fun b ↦ (b, tagScalar s₁)) = L.map testKLeftTags ∧
      kAssocLeftVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
        L.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x₀ x₀ ∧
      ScalarResult (L.bind testKResultTag?) ((e₃.comp? e₂).bind (fun e ↦ e.comp? e₁)) := by
    rcases dd_result_cases s₃ s₂ h₂₃ with hr | ⟨σ, hr⟩
    · rw [hr] at S₃₂ ⊢
      have hc := S₃₂.eq_none
      refine ⟨none, rfl, ?_, ?_⟩
      · rw [kAssocLeftVal_none k huv hvw hwz e₃ e₂ e₁ hc]
        rfl
      · rw [hc]
        exact Or.inl ⟨rfl, rfl⟩
    · rw [hr] at S₃₂ ⊢
      obtain ⟨e, hc, hσs, hσt, hh⟩ := S₃₂.of_some
      have hσ : s₁.tgt = σ.src := hv.trans hσs.symm
      refine ⟨some (.dd σ s₁ hσ), rfl, ?_, ?_⟩
      · rw [kAssocLeftVal_some k huv hvw hwz e₃ e₂ e₁ e hc]
        exact readKComp_eq_entry k _ _ e e₁ (.scalar s₁) (.scalar σ) hu hv hσs hσt he₁ hh _ _ _ rfl
      · rw [hc]
        exact dd_scalarResult σ s₁ hσ e e₁ hu hσs hσt he₁ hh
  obtain ⟨R, hRt, hRv, hRs⟩ : ∃ R : Option TestKIdx,
      (testKResultTag? (.dd s₂ s₁ h₁₂)).map (fun b ↦ (tagScalar s₃, b)) = R.map testKLeftTags ∧
      kAssocRightVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
        R.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x₀ x₀ ∧
      ScalarResult (R.bind testKResultTag?) ((e₂.comp? e₁).bind (fun e ↦ e₃.comp? e)) := by
    rcases dd_result_cases s₂ s₁ h₁₂ with hr | ⟨σ, hr⟩
    · rw [hr] at S₂₁ ⊢
      have hc := S₂₁.eq_none
      refine ⟨none, rfl, ?_, ?_⟩
      · rw [kAssocRightVal_none k huv hvw hwz e₃ e₂ e₁ hc]
        rfl
      · rw [hc]
        exact Or.inl ⟨rfl, rfl⟩
    · rw [hr] at S₂₁ ⊢
      obtain ⟨e, hc, hσs, hσt, hh⟩ := S₂₁.of_some
      have hσ : σ.tgt = s₃.src := hσt.trans hw'.symm
      refine ⟨some (.dd s₃ σ hσ), rfl, ?_, ?_⟩
      · rw [kAssocRightVal_some k huv hvw hwz e₃ e₂ e₁ e hc]
        exact readKComp_eq_entry k _ _ e₃ e (.scalar σ) (.scalar s₃) hσs hσt hw' hz hh he₃ _ _ _ rfl
      · rw [hc]
        exact dd_scalarResult s₃ σ hσ e₃ e hσs hw' hz hh he₃
  refine kAssoc_of_triple k hΦ huv hvw hwz e₃ e₂ e₁ (.dd s₃ s₂ h₂₃) (.dd s₂ s₁ h₁₂) rfl L R
    hLt hRt (result_eq_of_assoc e₃ e₂ e₁ L R hLs hRs) x₀ x₀ ?_ ?_ hLv hRv
  · change _ = HomOp.rmul _ (X.toCRep.evalCommonOp (substTagOp k (tagScalar s₁))) u z x₀ x₀
    rw [HomOp.rmul_scalar_apply' k _ s₁ hu hv huv e₁ he₁]
    congr 1
    exact readKComp_eq_entry k _ _ e₃ e₂ (.scalar s₂) (.scalar s₃) hv' hw hw' hz he₂ he₃ _ _ _ rfl
  · change _ = HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar s₃))) _ u z x₀ x₀
    rw [HomOp.scalar_lmul_apply' k _ s₃ hw' hz hwz e₃ he₃]
    congr 1
    exact readKComp_eq_entry k _ _ e₂ e₁ (.scalar s₁) (.scalar s₂) hu hv hv' hw he₁ he₂ _ _ _ rfl

/-! ### Triples through a column-row product -/

theorem hIdxEquivPos_ne {a b : HIdx m₀} (h : a ≠ b) : hIdxEquivPos m₀ a ≠ hIdxEquivPos m₀ b :=
  fun he ↦ h ((hIdxEquivPos m₀).injective he)

theorem kAssoc_RCS (hΦ : IsStructuralClean k X Y Φ) (f : InFamIdx) (a : HIdx m₀) (c : OutFamIdx)
    (b : HIdx m₀) (s : ScalarArrowIdx) {u v w z : Vertex}
    (huv : level u < level v) (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
    (hu : f.base.v.1 = u) (hv : Vertex.line f.a = v) (hv' : Vertex.line c.a = v)
    (hw : c.base.w.1 = w) (hw' : s.src = w) (hz : s.tgt = z) (he₁ : HEq e₁ (f.toKUnit m₀ a))
    (he₂ : HEq e₂ (c.toKUnit m₀ b)) (he₃ : HEq e₃ (s.toKUnit m₀)) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ))
      (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  have hfc : f.a = c.a := Vertex.line.inj (hv.trans hv'.symm)
  have hcs : c.base.w.1 = s.src := hw.trans hw'.symm
  let x₀ := hIdxEquivPos m₀ a
  let y₀ := hIdxEquivPos m₀ b
  let e₂' : KUnit m₀ v w := hv' ▸ hw ▸ c.toKUnit m₀ a
  have he₂' : HEq e₂' (c.toKUnit m₀ a) := KUnit.heq_rec₂ hv' hw _ _ rfl
  have S₃₂ := d_c_colResult s c hcs b e₃ e₂ hv' hw hz he₂ he₃
  have D₃₂ := d_c_colResult s c hcs a e₃ e₂' hv' hw hz he₂' he₃
  have S₂₁ := c_b_scalarResult c f hfc a b e₂ e₁ hu hv hw he₁ he₂
  have D₂₁ := c_b_scalarResult c f hfc a a e₂' e₁ hu hv hw he₁ he₂'
  obtain ⟨L, hLt, hLv, hLs⟩ : ∃ L : Option TestKIdx,
      (testKResultTag? (.d_c s c hcs)).map (fun b ↦ (b, tagRow f)) = L.map testKLeftTags ∧
      kAssocLeftVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
        L.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x₀ y₀ ∧
      ScalarResult (L.bind testKResultTag?) ((e₃.comp? e₂').bind (fun e ↦ e.comp? e₁)) := by
    rcases S₃₂ with ⟨hr, hc⟩ | ⟨c', e, hr, hc, hca, hcw, hh⟩
    · have hc' : e₃.comp? e₂' = none := by
        rcases D₃₂ with ⟨_, h⟩ | ⟨_, _, hr', _⟩
        · exact h
        · rw [hr] at hr'; cases hr'
      refine ⟨none, by rw [hr]; rfl, ?_, ?_⟩
      · rw [kAssocLeftVal_none k huv hvw hwz e₃ e₂ e₁ hc]
        rfl
      · rw [hc']
        exact Or.inl ⟨rfl, rfl⟩
    · refine ⟨some (.c_b c' f (hfc.trans hca.symm)), by rw [hr]; rfl, ?_, ?_⟩
      · rw [kAssocLeftVal_some k huv hvw hwz e₃ e₂ e₁ e hc]
        exact readKComp_eq_entry k _ _ e e₁ (.inFam f a) (.outFam c' b) hu hv
          (by change Vertex.line c'.a = v; rw [hca]; exact hv') hcw he₁ hh _ _ _ rfl
      · rcases D₃₂ with ⟨hr', _⟩ | ⟨c'', e', hr', hc', _, hcw', hh'⟩
        · rw [hr] at hr'; cases hr'
        · rw [hr] at hr'
          cases tagCol_injective (Option.some.inj hr')
          rw [hc']
          have h := c_b_scalarResult c' f (hfc.trans hca.symm) a a e' e₁ hu hv hcw' he₁ hh'
          simpa only [ite_true, Option.bind_some] using h
  obtain ⟨R, hRt, hRv, hRs⟩ : ∃ R : Option TestKIdx,
      (testKResultTag? (.c_b c f hfc)).map (fun b ↦ (tagScalar s, b)) = R.map testKLeftTags ∧
      kAssocRightVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
        R.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x₀ y₀ ∧
      ScalarResult (R.bind testKResultTag?) ((e₂'.comp? e₁).bind (fun e ↦ e₃.comp? e)) := by
    rcases c_b_result_cases c f hfc with hr | ⟨σ, hr⟩
    · rw [hr, ite_self] at S₂₁ D₂₁
      refine ⟨none, by rw [hr]; rfl, ?_, ?_⟩
      · rw [kAssocRightVal_none k huv hvw hwz e₃ e₂ e₁ S₂₁.eq_none]
        rfl
      · rw [D₂₁.eq_none]
        exact Or.inl ⟨rfl, rfl⟩
    · rw [hr] at S₂₁ D₂₁
      rw [ite_eq_left rfl] at D₂₁
      obtain ⟨e', hc', hσs, hσt, hh'⟩ := D₂₁.of_some
      have hσ : σ.tgt = s.src := hσt.trans hw'.symm
      refine ⟨some (.dd s σ hσ), by rw [hr]; rfl, ?_, ?_⟩
      · by_cases hab : a = b
        · rw [ite_eq_left hab] at S₂₁
          obtain ⟨e, hc, -, -, hh⟩ := S₂₁.of_some
          rw [kAssocRightVal_some k huv hvw hwz e₃ e₂ e₁ e hc]
          rw [readKComp_eq_entry k _ _ e₃ e (.scalar σ) (.scalar s) hσs hσt hw' hz hh he₃
            (longOp k Φ (testKSlot (.dd s σ hσ))) (posZero m₀_pos) (posZero m₀_pos) rfl]
          exact testK_entry_congr k hΦ _ _ _ _ _ _ _ rfl (by subst hab; rfl) rfl
        · rw [ite_eq_right hab] at S₂₁
          rw [kAssocRightVal_none k huv hvw hwz e₃ e₂ e₁ S₂₁.eq_none]
          exact (testK_entry_unsupported k hΦ (.dd s σ hσ) u z x₀ y₀ (hIdxEquivPos_ne hab)).symm
      · rw [hc']
        exact dd_scalarResult s σ hσ e₃ e' hσs hw' hz hh' he₃
  refine kAssoc_of_triple k hΦ huv hvw hwz e₃ e₂ e₁ (.d_c s c hcs) (.c_b c f hfc) rfl L R
    hLt hRt (result_eq_of_assoc e₃ e₂' e₁ L R hLs hRs) x₀ y₀ ?_ ?_ hLv hRv
  · change _ = HomOp.rmul _ (X.toCRep.evalCommonOp (substTagOp k (tagRow f))) u z x₀ y₀
    rw [HomOp.rmul_row_apply' k _ f a hu hv huv e₁ he₁]
    congr 1
    exact readKComp_eq_entry k _ _ e₃ e₂ (.outFam c b) (.scalar s) hv' hw hw' hz he₂ he₃ _ _ _ rfl
  · change _ = HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar s))) _ u z x₀ y₀
    rw [HomOp.scalar_lmul_apply' k _ s hw' hz hwz e₃ he₃]
    congr 1
    exact readKComp_eq_entry k _ _ e₂ e₁ (.inFam f a) (.outFam c b) hu hv hv' hw he₁ he₂ _ _ _ rfl

theorem kAssoc_SRC (hΦ : IsStructuralClean k X Y Φ) (s : ScalarArrowIdx) (f : InFamIdx)
    (a : HIdx m₀) (c : OutFamIdx) (b : HIdx m₀) {u v w z : Vertex}
    (huv : level u < level v) (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
    (hu : s.src = u) (hv : s.tgt = v) (hv' : f.base.v.1 = v) (hw : Vertex.line f.a = w)
    (hw' : Vertex.line c.a = w) (hz : c.base.w.1 = z) (he₁ : HEq e₁ (s.toKUnit m₀))
    (he₂ : HEq e₂ (f.toKUnit m₀ a)) (he₃ : HEq e₃ (c.toKUnit m₀ b)) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ))
      (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  have hsf : s.tgt = f.base.v.1 := hv.trans hv'.symm
  have hfc : f.a = c.a := Vertex.line.inj (hw.trans hw'.symm)
  let x₀ := hIdxEquivPos m₀ a
  let y₀ := hIdxEquivPos m₀ b
  let e₃' : KUnit m₀ w z := hw' ▸ hz ▸ c.toKUnit m₀ a
  have he₃' : HEq e₃' (c.toKUnit m₀ a) := KUnit.heq_rec₂ hw' hz _ _ rfl
  have S₃₂ := c_b_scalarResult c f hfc a b e₃ e₂ hv' hw hz he₂ he₃
  have D₃₂ := c_b_scalarResult c f hfc a a e₃' e₂ hv' hw hz he₂ he₃'
  have S₂₁ := b_d_rowResult f s hsf a e₂ e₁ hu hv' hw he₁ he₂
  obtain ⟨L, hLt, hLv, hLs⟩ : ∃ L : Option TestKIdx,
      (testKResultTag? (.c_b c f hfc)).map (fun b ↦ (b, tagScalar s)) = L.map testKLeftTags ∧
      kAssocLeftVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
        L.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x₀ y₀ ∧
      ScalarResult (L.bind testKResultTag?) ((e₃'.comp? e₂).bind (fun e ↦ e.comp? e₁)) := by
    rcases c_b_result_cases c f hfc with hr | ⟨σ, hr⟩
    · rw [hr, ite_self] at S₃₂ D₃₂
      refine ⟨none, by rw [hr]; rfl, ?_, ?_⟩
      · rw [kAssocLeftVal_none k huv hvw hwz e₃ e₂ e₁ S₃₂.eq_none]
        rfl
      · rw [D₃₂.eq_none]
        exact Or.inl ⟨rfl, rfl⟩
    · rw [hr] at S₃₂ D₃₂
      rw [ite_eq_left rfl] at D₃₂
      obtain ⟨e', hc', hσs, hσt, hh'⟩ := D₃₂.of_some
      have hσ : s.tgt = σ.src := hv.trans hσs.symm
      refine ⟨some (.dd σ s hσ), by rw [hr]; rfl, ?_, ?_⟩
      · by_cases hab : a = b
        · rw [ite_eq_left hab] at S₃₂
          obtain ⟨e, hc, -, -, hh⟩ := S₃₂.of_some
          rw [kAssocLeftVal_some k huv hvw hwz e₃ e₂ e₁ e hc]
          rw [readKComp_eq_entry k _ _ e e₁ (.scalar s) (.scalar σ) hu hv hσs hσt he₁ hh
            (longOp k Φ (testKSlot (.dd σ s hσ))) (posZero m₀_pos) (posZero m₀_pos) rfl]
          exact testK_entry_congr k hΦ _ _ _ _ _ _ _ rfl (by subst hab; rfl) rfl
        · rw [ite_eq_right hab] at S₃₂
          rw [kAssocLeftVal_none k huv hvw hwz e₃ e₂ e₁ S₃₂.eq_none]
          exact (testK_entry_unsupported k hΦ (.dd σ s hσ) u z x₀ y₀ (hIdxEquivPos_ne hab)).symm
      · rw [hc']
        exact dd_scalarResult σ s hσ e' e₁ hu hσs hσt he₁ hh'
  obtain ⟨R, hRt, hRv, hRs⟩ : ∃ R : Option TestKIdx,
      (testKResultTag? (.b_d f s hsf)).map (fun b ↦ (tagCol c, b)) = R.map testKLeftTags ∧
      kAssocRightVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
        R.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x₀ y₀ ∧
      ScalarResult (R.bind testKResultTag?) ((e₂.comp? e₁).bind (fun e ↦ e₃'.comp? e)) := by
    rcases S₂₁ with ⟨hr, hc⟩ | ⟨f', e, hr, hc, hfa, hfv, hh⟩
    · refine ⟨none, by rw [hr]; rfl, ?_, ?_⟩
      · rw [kAssocRightVal_none k huv hvw hwz e₃ e₂ e₁ hc]
        rfl
      · rw [hc]
        exact Or.inl ⟨rfl, rfl⟩
    · have hw₁ : Vertex.line f'.a = w := by rw [hfa]; exact hw
      refine ⟨some (.c_b c f' (hfa.trans hfc)), by rw [hr]; rfl, ?_, ?_⟩
      · rw [kAssocRightVal_some k huv hvw hwz e₃ e₂ e₁ e hc]
        exact readKComp_eq_entry k _ _ e₃ e (.inFam f' a) (.outFam c b) hfv hw₁ hw' hz hh he₃
          _ _ _ rfl
      · rw [hc]
        have h := c_b_scalarResult c f' (hfa.trans hfc) a a e₃' e hfv hw₁ hz hh he₃'
        simpa only [ite_true, Option.bind_some] using h
  refine kAssoc_of_triple k hΦ huv hvw hwz e₃ e₂ e₁ (.c_b c f hfc) (.b_d f s hsf) rfl L R
    hLt hRt (result_eq_of_assoc e₃' e₂ e₁ L R hLs hRs) x₀ y₀ ?_ ?_ hLv hRv
  · change _ = HomOp.rmul _ (X.toCRep.evalCommonOp (substTagOp k (tagScalar s))) u z x₀ y₀
    rw [HomOp.rmul_scalar_apply' k _ s hu hv huv e₁ he₁]
    congr 1
    exact readKComp_eq_entry k _ _ e₃ e₂ (.inFam f a) (.outFam c b) hv' hw hw' hz he₂ he₃ _ _ _ rfl
  · change _ = HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagCol c))) _ u z x₀ y₀
    rw [HomOp.col_lmul_apply' k _ c b hw' hz hwz e₃ he₃]
    congr 1
    exact readKComp_eq_entry k _ _ e₂ e₁ (.scalar s) (.inFam f a) hu hv hv' hw he₁ he₂ _ _ _ rfl

/-! ### Triples through an extra arrow -/

theorem ScalarArrowIdx.eq_extraOut_of_src (σ : ScalarArrowIdx) {a : Fin 13}
    (h : σ.src = .line a) : ∃ w, σ = .extraOut a w := by
  cases σ with
  | outside v w _ _ _ _ =>
    exfalso
    have hv := v.2
    change v.1 = .line a at h
    rw [h] at hv
    simp [Vertex.isOutside, Vertex.isLine] at hv
  | extraIn v _ =>
    exfalso
    change v.1 = .line a at h
    rcases v.2 with hv | hv <;> rw [hv] at h <;> cases h
  | extraOut a' w =>
    change Vertex.line a' = .line a at h
    cases h
    exact ⟨w, rfl⟩

theorem ScalarArrowIdx.eq_extraIn_of_tgt (σ : ScalarArrowIdx) {a : Fin 13}
    (h : σ.tgt = .line a) : ∃ v, σ = .extraIn v a := by
  cases σ with
  | outside v w _ _ _ _ =>
    exfalso
    have hw := w.2
    change w.1 = .line a at h
    rw [h] at hw
    simp [Vertex.isOutside, Vertex.isLine] at hw
  | extraOut _ w =>
    exfalso
    change w.1 = .line a at h
    rcases w.2 with hw | hw <;> rw [hw] at h <;> cases h
  | extraIn v a' =>
    change Vertex.line a' = .line a at h
    cases h
    exact ⟨v, rfl⟩

theorem kAssoc_RSS (hΦ : IsStructuralClean k X Y Φ) (f : InFamIdx) (a : HIdx m₀) (a₂ : Fin 13)
    (w₂ : OutOutsideVertex) (s₃ : ScalarArrowIdx) {u v w z : Vertex}
    (huv : level u < level v) (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
    (hu : f.base.v.1 = u) (hv : Vertex.line f.a = v) (hv' : Vertex.line a₂ = v)
    (hw : w₂.1 = w) (hw' : s₃.src = w) (hz : s₃.tgt = z) (he₁ : HEq e₁ (f.toKUnit m₀ a))
    (he₂ : HEq e₂ ((ScalarArrowIdx.extraOut a₂ w₂).toKUnit m₀)) (he₃ : HEq e₃ (s₃.toKUnit m₀)) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ))
      (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  have hfa : f.a = a₂ := Vertex.line.inj (hv.trans hv'.symm)
  have h₂₃ : (ScalarArrowIdx.extraOut a₂ w₂).tgt = s₃.src := hw.trans hw'.symm
  let x₀ := hIdxEquivPos m₀ a
  let y₀ := posZero m₀_pos
  have S₃₂ := dd_scalarResult s₃ (.extraOut a₂ w₂) h₂₃ e₃ e₂ hv' hw' hz he₂ he₃
  obtain ⟨L, hLt, hLv, hLs⟩ : ∃ L : Option TestKIdx,
      (testKResultTag? (.dd s₃ (.extraOut a₂ w₂) h₂₃)).map (fun b ↦ (b, tagRow f)) =
        L.map testKLeftTags ∧
      kAssocLeftVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
        L.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x₀ y₀ ∧
      L.bind testKResultTag? = none := by
    rcases dd_result_cases s₃ (.extraOut a₂ w₂) h₂₃ with hr | ⟨σ, hr⟩
    · rw [hr] at S₃₂ ⊢
      refine ⟨none, rfl, ?_, rfl⟩
      rw [kAssocLeftVal_none k huv hvw hwz e₃ e₂ e₁ S₃₂.eq_none]
      rfl
    · rw [hr] at S₃₂ ⊢
      obtain ⟨e, hc, hσs, hσt, hh⟩ := S₃₂.of_some
      obtain ⟨w₃, rfl⟩ := ScalarArrowIdx.eq_extraOut_of_src σ (hσs.trans hv.symm)
      refine ⟨some (.exOut_b f.a w₃ f rfl), rfl, ?_, rfl⟩
      rw [kAssocLeftVal_some k huv hvw hwz e₃ e₂ e₁ e hc]
      exact readKComp_eq_entry k _ _ e e₁ (.inFam f a) (.scalar (.extraOut f.a w₃)) hu hv hσs hσt
        he₁ hh _ _ _ rfl
  have hc₂₁ := exOut_b_comp_none a₂ w₂ f hfa a e₂ e₁ hu hv' hw he₁ he₂
  refine kAssoc_of_triple k hΦ huv hvw hwz e₃ e₂ e₁ (.dd s₃ (.extraOut a₂ w₂) h₂₃)
    (.exOut_b a₂ w₂ f hfa) rfl L none hLt rfl (by rw [hLs]; rfl) x₀ y₀ ?_ ?_ hLv ?_
  · change _ = HomOp.rmul _ (X.toCRep.evalCommonOp (substTagOp k (tagRow f))) u z x₀ y₀
    rw [HomOp.rmul_row_apply' k _ f a hu hv huv e₁ he₁]
    congr 1
    exact readKComp_eq_entry k _ _ e₃ e₂ (.scalar (.extraOut a₂ w₂)) (.scalar s₃) hv' hw hw' hz
      he₂ he₃ _ _ _ rfl
  · change _ = HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar s₃))) _ u z x₀ y₀
    rw [HomOp.scalar_lmul_apply' k _ s₃ hw' hz hwz e₃ he₃]
    congr 1
    exact readKComp_eq_entry k _ _ e₂ e₁ (.inFam f a) (.scalar (.extraOut a₂ w₂)) hu hv hv' hw
      he₁ he₂ _ _ _ rfl
  · rw [kAssocRightVal_none k huv hvw hwz e₃ e₂ e₁ hc₂₁]
    rfl

theorem kAssoc_SCS (hΦ : IsStructuralClean k X Y Φ) (v₁ : InOutsideVertex) (a₁ : Fin 13)
    (c : OutFamIdx) (b : HIdx m₀) (s₃ : ScalarArrowIdx) {u v w z : Vertex}
    (huv : level u < level v) (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
    (hu : v₁.1 = u) (hv : Vertex.line a₁ = v) (hv' : Vertex.line c.a = v)
    (hw : c.base.w.1 = w) (hw' : s₃.src = w) (hz : s₃.tgt = z)
    (he₁ : HEq e₁ ((ScalarArrowIdx.extraIn v₁ a₁).toKUnit m₀))
    (he₂ : HEq e₂ (c.toKUnit m₀ b)) (he₃ : HEq e₃ (s₃.toKUnit m₀)) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ))
      (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  have ha : a₁ = c.a := Vertex.line.inj (hv.trans hv'.symm)
  have hcs : c.base.w.1 = s₃.src := hw.trans hw'.symm
  let x₀ := posZero m₀_pos
  let y₀ := hIdxEquivPos m₀ b
  have S₃₂ := d_c_colResult s₃ c hcs b e₃ e₂ hv' hw hz he₂ he₃
  obtain ⟨L, hLt, hLv, hLs⟩ : ∃ L : Option TestKIdx,
      (testKResultTag? (.d_c s₃ c hcs)).map (fun b ↦ (b, tagScalar (.extraIn v₁ a₁))) =
        L.map testKLeftTags ∧
      kAssocLeftVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
        L.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x₀ y₀ ∧
      L.bind testKResultTag? = none := by
    rcases S₃₂ with ⟨hr, hc⟩ | ⟨c', e, hr, hc, hca, hcw, hh⟩
    · refine ⟨none, by rw [hr]; rfl, ?_, rfl⟩
      rw [kAssocLeftVal_none k huv hvw hwz e₃ e₂ e₁ hc]
      rfl
    · refine ⟨some (.c_exIn c' v₁ a₁ (ha.trans hca.symm)), by rw [hr]; rfl, ?_, rfl⟩
      rw [kAssocLeftVal_some k huv hvw hwz e₃ e₂ e₁ e hc]
      exact readKComp_eq_entry k _ _ e e₁ (.scalar (.extraIn v₁ a₁)) (.outFam c' b) hu hv
        (by change Vertex.line c'.a = v; rw [hca]; exact hv') hcw he₁ hh _ _ _ rfl
  have hc₂₁ := c_exIn_comp_none c v₁ a₁ ha b e₂ e₁ hu hv hw he₁ he₂
  refine kAssoc_of_triple k hΦ huv hvw hwz e₃ e₂ e₁ (.d_c s₃ c hcs) (.c_exIn c v₁ a₁ ha) rfl
    L none hLt rfl (by rw [hLs]; rfl) x₀ y₀ ?_ ?_ hLv ?_
  · change _ = HomOp.rmul _ (X.toCRep.evalCommonOp (substTagOp k (tagScalar (.extraIn v₁ a₁))))
      u z x₀ y₀
    rw [HomOp.rmul_scalar_apply' k _ (.extraIn v₁ a₁) hu hv huv e₁ he₁]
    congr 1
    exact readKComp_eq_entry k _ _ e₃ e₂ (.outFam c b) (.scalar s₃) hv' hw hw' hz he₂ he₃ _ _ _ rfl
  · change _ = HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar s₃))) _ u z x₀ y₀
    rw [HomOp.scalar_lmul_apply' k _ s₃ hw' hz hwz e₃ he₃]
    congr 1
    exact readKComp_eq_entry k _ _ e₂ e₁ (.scalar (.extraIn v₁ a₁)) (.outFam c b) hu hv hv' hw
      he₁ he₂ _ _ _ rfl
  · rw [kAssocRightVal_none k huv hvw hwz e₃ e₂ e₁ hc₂₁]
    rfl

theorem kAssoc_SSC (hΦ : IsStructuralClean k X Y Φ) (s₁ : ScalarArrowIdx) (v₂ : InOutsideVertex)
    (a₂ : Fin 13) (c : OutFamIdx) (b : HIdx m₀) {u v w z : Vertex}
    (huv : level u < level v) (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
    (hu : s₁.src = u) (hv : s₁.tgt = v) (hv' : v₂.1 = v) (hw : Vertex.line a₂ = w)
    (hw' : Vertex.line c.a = w) (hz : c.base.w.1 = z) (he₁ : HEq e₁ (s₁.toKUnit m₀))
    (he₂ : HEq e₂ ((ScalarArrowIdx.extraIn v₂ a₂).toKUnit m₀)) (he₃ : HEq e₃ (c.toKUnit m₀ b)) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ))
      (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  have h₁₂ : s₁.tgt = (ScalarArrowIdx.extraIn v₂ a₂).src := hv.trans hv'.symm
  have ha : a₂ = c.a := Vertex.line.inj (hw.trans hw'.symm)
  let x₀ := posZero m₀_pos
  let y₀ := hIdxEquivPos m₀ b
  have S₂₁ := dd_scalarResult (.extraIn v₂ a₂) s₁ h₁₂ e₂ e₁ hu hv' hw he₁ he₂
  obtain ⟨R, hRt, hRv, hRs⟩ : ∃ R : Option TestKIdx,
      (testKResultTag? (.dd (.extraIn v₂ a₂) s₁ h₁₂)).map (fun b ↦ (tagCol c, b)) =
        R.map testKLeftTags ∧
      kAssocRightVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
        R.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x₀ y₀ ∧
      R.bind testKResultTag? = none := by
    rcases dd_result_cases (.extraIn v₂ a₂) s₁ h₁₂ with hr | ⟨σ, hr⟩
    · rw [hr] at S₂₁ ⊢
      refine ⟨none, rfl, ?_, rfl⟩
      rw [kAssocRightVal_none k huv hvw hwz e₃ e₂ e₁ S₂₁.eq_none]
      rfl
    · rw [hr] at S₂₁ ⊢
      obtain ⟨e, hc, hσs, hσt, hh⟩ := S₂₁.of_some
      obtain ⟨v₃, rfl⟩ := ScalarArrowIdx.eq_extraIn_of_tgt σ (hσt.trans hw'.symm)
      refine ⟨some (.c_exIn c v₃ c.a rfl), rfl, ?_, rfl⟩
      rw [kAssocRightVal_some k huv hvw hwz e₃ e₂ e₁ e hc]
      exact readKComp_eq_entry k _ _ e₃ e (.scalar (.extraIn v₃ c.a)) (.outFam c b) hσs hσt hw' hz
        hh he₃ _ _ _ rfl
  have hc₃₂ := c_exIn_comp_none c v₂ a₂ ha b e₃ e₂ hv' hw hz he₂ he₃
  refine kAssoc_of_triple k hΦ huv hvw hwz e₃ e₂ e₁ (.c_exIn c v₂ a₂ ha)
    (.dd (.extraIn v₂ a₂) s₁ h₁₂) rfl none R rfl hRt (by rw [hRs]; rfl) x₀ y₀ ?_ ?_ ?_ hRv
  · change _ = HomOp.rmul _ (X.toCRep.evalCommonOp (substTagOp k (tagScalar s₁))) u z x₀ y₀
    rw [HomOp.rmul_scalar_apply' k _ s₁ hu hv huv e₁ he₁]
    congr 1
    exact readKComp_eq_entry k _ _ e₃ e₂ (.scalar (.extraIn v₂ a₂)) (.outFam c b) hv' hw hw' hz
      he₂ he₃ _ _ _ rfl
  · change _ = HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagCol c))) _ u z x₀ y₀
    rw [HomOp.col_lmul_apply' k _ c b hw' hz hwz e₃ he₃]
    congr 1
    exact readKComp_eq_entry k _ _ e₂ e₁ (.scalar s₁) (.scalar (.extraIn v₂ a₂)) hu hv hv' hw
      he₁ he₂ _ _ _ rfl
  · rw [kAssocLeftVal_none k huv hvw hwz e₃ e₂ e₁ hc₃₂]
    rfl

theorem kAssoc_SRS (hΦ : IsStructuralClean k X Y Φ) (s₁ : ScalarArrowIdx) (f : InFamIdx)
    (a : HIdx m₀) (a₃ : Fin 13) (w₃ : OutOutsideVertex) {u v w z : Vertex}
    (huv : level u < level v) (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
    (hu : s₁.src = u) (hv : s₁.tgt = v) (hv' : f.base.v.1 = v) (hw : Vertex.line f.a = w)
    (hw' : Vertex.line a₃ = w) (hz : w₃.1 = z) (he₁ : HEq e₁ (s₁.toKUnit m₀))
    (he₂ : HEq e₂ (f.toKUnit m₀ a))
    (he₃ : HEq e₃ ((ScalarArrowIdx.extraOut a₃ w₃).toKUnit m₀)) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ))
      (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  have hsf : s₁.tgt = f.base.v.1 := hv.trans hv'.symm
  have hfa : f.a = a₃ := Vertex.line.inj (hw.trans hw'.symm)
  let x₀ := hIdxEquivPos m₀ a
  let y₀ := posZero m₀_pos
  have S₂₁ := b_d_rowResult f s₁ hsf a e₂ e₁ hu hv' hw he₁ he₂
  obtain ⟨R, hRt, hRv, hRs⟩ : ∃ R : Option TestKIdx,
      (testKResultTag? (.b_d f s₁ hsf)).map (fun b ↦ (tagScalar (.extraOut a₃ w₃), b)) =
        R.map testKLeftTags ∧
      kAssocRightVal k (Φ := Φ) huv hvw hwz e₃ e₂ e₁ =
        R.elim 0 (fun t ↦ longOp k Φ (testKSlot t)) u z x₀ y₀ ∧
      R.bind testKResultTag? = none := by
    rcases S₂₁ with ⟨hr, hc⟩ | ⟨f', e, hr, hc, hfa', hfv, hh⟩
    · refine ⟨none, by rw [hr]; rfl, ?_, rfl⟩
      rw [kAssocRightVal_none k huv hvw hwz e₃ e₂ e₁ hc]
      rfl
    · refine ⟨some (.exOut_b a₃ w₃ f' (hfa'.trans hfa)), by rw [hr]; rfl, ?_, rfl⟩
      rw [kAssocRightVal_some k huv hvw hwz e₃ e₂ e₁ e hc]
      exact readKComp_eq_entry k _ _ e₃ e (.inFam f' a) (.scalar (.extraOut a₃ w₃)) hfv
        (by change Vertex.line f'.a = w; rw [hfa']; exact hw) hw' hz hh he₃ _ _ _ rfl
  have hc₃₂ := exOut_b_comp_none a₃ w₃ f hfa a e₃ e₂ hv' hw' hz he₂ he₃
  refine kAssoc_of_triple k hΦ huv hvw hwz e₃ e₂ e₁ (.exOut_b a₃ w₃ f hfa) (.b_d f s₁ hsf) rfl
    none R rfl hRt (by rw [hRs]; rfl) x₀ y₀ ?_ ?_ ?_ hRv
  · change _ = HomOp.rmul _ (X.toCRep.evalCommonOp (substTagOp k (tagScalar s₁))) u z x₀ y₀
    rw [HomOp.rmul_scalar_apply' k _ s₁ hu hv huv e₁ he₁]
    congr 1
    exact readKComp_eq_entry k _ _ e₃ e₂ (.inFam f a) (.scalar (.extraOut a₃ w₃)) hv' hw hw' hz
      he₂ he₃ _ _ _ rfl
  · change _ = HomOp.lmul (Y.toCRep.evalCommonOp (substTagOp k (tagScalar (.extraOut a₃ w₃))))
      _ u z x₀ y₀
    rw [HomOp.scalar_lmul_apply' k _ (.extraOut a₃ w₃) hw' hz hwz e₃ he₃]
    congr 1
    exact readKComp_eq_entry k _ _ e₂ e₁ (.scalar s₁) (.inFam f a) hu hv hv' hw he₁ he₂ _ _ _ rfl
  · rw [kAssocLeftVal_none k huv hvw hwz e₃ e₂ e₁ hc₃₂]
    rfl

/-! ### The ordinary associativity identity -/

/-- The kind of a classified matrix unit: scalar, row or column. -/
@[expose] def KUnitClass.kind : KUnitClass → ℕ
  | .scalar _ => 0
  | .inFam _ _ => 1
  | .outFam _ _ => 2

theorem KUnitClass.level_bounds (c : KUnitClass) :
    (level c.src).val < (level c.tgt).val ∧ (level c.tgt).val < 5 ∧
      (c.kind = 1 → (level c.tgt).val = 2) ∧ (c.kind = 2 → (level c.src).val = 2) := by
  refine ⟨c.level_lt, (level c.tgt).isLt, ?_, ?_⟩
  · intro h
    cases c with
    | inFam f _ => rfl
    | scalar _ => cases h
    | outFam _ _ => cases h
  · intro h
    cases c with
    | outFam f _ => rfl
    | scalar _ => cases h
    | inFam _ _ => cases h

/-- Every recovered ordinary assignment respects associativity of the
matrix-unit products. -/
theorem readOrdinaryAssignment_kAssoc (hΦ : IsStructuralClean k X Y Φ) (u v w z : Vertex)
    (huv : level u < level v) (hvw : level v < level w) (hwz : level w < level z)
    (e₃ : KUnit m₀ w z) (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) :
    RelExpr.evalAssign k (readOrdinaryAssignment k (Φ := Φ))
      (kAssocExpr k u v w z huv hvw hwz e₃ e₂ e₁) = 0 := by
  have hs₁ := KUnitClass.ofKUnit_src huv e₁
  have ht₁ := KUnitClass.ofKUnit_tgt huv e₁
  have he₁ := (KUnitClass.ofKUnit_toKUnit huv e₁).symm
  have hs₂ := KUnitClass.ofKUnit_src hvw e₂
  have ht₂ := KUnitClass.ofKUnit_tgt hvw e₂
  have he₂ := (KUnitClass.ofKUnit_toKUnit hvw e₂).symm
  have hs₃ := KUnitClass.ofKUnit_src hwz e₃
  have ht₃ := KUnitClass.ofKUnit_tgt hwz e₃
  have he₃ := (KUnitClass.ofKUnit_toKUnit hwz e₃).symm
  generalize KUnitClass.ofKUnit huv e₁ = c₁ at hs₁ ht₁ he₁
  generalize KUnitClass.ofKUnit hvw e₂ = c₂ at hs₂ ht₂ he₂
  generalize KUnitClass.ofKUnit hwz e₃ = c₃ at hs₃ ht₃ he₃
  have F₁ := c₁.level_bounds
  have F₂ := c₂.level_bounds
  have F₃ := c₃.level_bounds
  have q₁ := congrArg (fun x ↦ (level x).val) hs₁
  have q₂ := congrArg (fun x ↦ (level x).val) ht₁
  have q₃ := congrArg (fun x ↦ (level x).val) hs₂
  have q₄ := congrArg (fun x ↦ (level x).val) ht₂
  have q₅ := congrArg (fun x ↦ (level x).val) hs₃
  have q₆ := congrArg (fun x ↦ (level x).val) ht₃
  have l₁ : (level u).val < (level v).val := huv
  have l₂ : (level v).val < (level w).val := hvw
  have l₃ : (level w).val < (level z).val := hwz
  have l₄ := (level z).isLt

  cases c₁ <;> cases c₂ <;> cases c₃
  all_goals try (exfalso; simp only [KUnitClass.kind, true_implies, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, false_implies, and_true] at F₁ F₂ F₃; omega)
  · exact kAssoc_SSS k hΦ _ _ _ huv hvw hwz e₃ e₂ e₁ hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ he₁ he₂ he₃
  · rename_i s₁ s₂ c b
    obtain ⟨v₂, rfl⟩ := ScalarArrowIdx.eq_extraIn_of_tgt s₂ (ht₂.trans hs₃.symm)
    exact kAssoc_SSC k hΦ s₁ v₂ c.a c b huv hvw hwz e₃ e₂ e₁ hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ he₁ he₂ he₃
  · rename_i s₁ f a s₃
    obtain ⟨w₃, rfl⟩ := ScalarArrowIdx.eq_extraOut_of_src s₃ (hs₃.trans ht₂.symm)
    exact kAssoc_SRS k hΦ s₁ f a f.a w₃ huv hvw hwz e₃ e₂ e₁ hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ he₁ he₂ he₃
  · exact kAssoc_SRC k hΦ _ _ _ _ _ huv hvw hwz e₃ e₂ e₁ hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ he₁ he₂ he₃
  · rename_i s₁ c b s₃
    obtain ⟨v₁, rfl⟩ := ScalarArrowIdx.eq_extraIn_of_tgt s₁ (ht₁.trans hs₂.symm)
    exact kAssoc_SCS k hΦ v₁ c.a c b s₃ huv hvw hwz e₃ e₂ e₁ hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ he₁ he₂ he₃
  · rename_i f a s₂ s₃
    obtain ⟨w₂, rfl⟩ := ScalarArrowIdx.eq_extraOut_of_src s₂ (hs₂.trans ht₁.symm)
    exact kAssoc_RSS k hΦ f a f.a w₂ s₃ huv hvw hwz e₃ e₂ e₁ hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ he₁ he₂ he₃
  · exact kAssoc_RCS k hΦ _ _ _ _ _ huv hvw hwz e₃ e₂ e₁ hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ he₁ he₂ he₃

end GorensteinSymmetry.Part1
