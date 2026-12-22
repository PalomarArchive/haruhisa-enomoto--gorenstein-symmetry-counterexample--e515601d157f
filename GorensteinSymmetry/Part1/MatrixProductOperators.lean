module

public import GorensteinSymmetry.Part1.CommonOperators
public import GorensteinSymmetry.Part1.MatrixProducts

/-! # Sparse products for matrix-unit tests

For a fixed input and output the two factors of a test have at most
one possible intermediate position. The other term in its differential
is the matrix unit given by the ordinary product, when it exists. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- Formal `k`-linear combinations of relation symbols of `A` from `u` to `w`. -/
abbrev RelPoly (u w : Vertex) : Type u :=
  { r : ARel // r.src = u ∧ r.tgt = w } →₀ k

/-- Single relation symbol `r : ARel` in `RelPoly k r.src r.tgt`. -/
noncomputable def RelPoly.single (r : ARel) : RelPoly k r.src r.tgt :=
  Finsupp.single ⟨r, rfl, rfl⟩ 1

/-- Differential `RelPoly k u w →ₗ[k] PathPoly k m₀ u w` sending each relation symbol to its
polynomial `aRelPoly k r` in the free path algebra. -/
noncomputable def relDiff {u w : Vertex} : RelPoly k u w →ₗ[k] PathPoly k m₀ u w where
  toFun p := p.sum fun ⟨r, hu, hw⟩ c ↦ c • (hu ▸ hw ▸ aRelPoly k r)
  map_add' p q := by
    rw [Finsupp.sum_add_index' (fun ⟨_, _, _⟩ ↦ zero_smul _ _) (fun ⟨_, _, _⟩ _ _ ↦ add_smul _ _ _)]
  map_smul' a p := by
    rw [RingHom.id_apply, Finsupp.sum_smul_index' (fun ⟨_, _, _⟩ ↦ zero_smul _ _)]
    simp only [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ⟨_, _, _⟩ _ ↦ smul_assoc _ _ _

@[simp]
lemma relDiff_single (r : ARel) : relDiff k (RelPoly.single k r) = aRelPoly k r := by
  simp [relDiff, RelPoly.single]

lemma relDiff_single_eq {u w : Vertex} (r : ARel) (hu : r.src = u) (hw : r.tgt = w) :
    relDiff k (hu ▸ hw ▸ RelPoly.single k r) = hu ▸ hw ▸ aRelPoly k r := by
  subst hu; subst hw; exact relDiff_single k r

/-- Operators on common coordinates with entries in `RelPoly k`. -/
abbrev RelCommonOp : Type u :=
  ∀ (i j : Vertex), PosVec m₀ → PosVec m₀ → RelPoly k i j

namespace MatrixTest

variable {a b c : Vertex}

/-- Place a path in the indicated block, with the given support condition. -/
def entry (i j : Vertex) (P : Prop) [Decidable P] (p : PathPoly k m₀ a b) : PathPoly k m₀ i j :=
  if hi : i = a then
    if hj : j = b then
      if P then hi.symm ▸ hj.symm ▸ p else 0
    else 0
  else 0

@[simp] lemma entry_zero (i j : Vertex) (P : Prop) [Decidable P] :
    entry k i j P (0 : PathPoly k m₀ a b) = 0 := by
  unfold entry
  split_ifs <;> subst_vars <;> rfl

/-- Multiplication with just one possible intermediate vertex and position. -/
lemma mul_entry (S T : CommonOp k) (i j : Vertex) (x y z : PosVec m₀)
    (P Q : PosVec m₀ → Prop) [DecidablePred P] [DecidablePred Q]
    (R : Prop) [Decidable R] (s : PosVec m₀ → PathPoly k m₀ b c)
    (t : PosVec m₀ → PathPoly k m₀ a b)
    (hs : ∀ v w, S v j w y = entry k v j (P w) (s w))
    (ht : ∀ v w, T i v x w = entry k i v (Q w) (t w))
    (h : ∀ w, (P w ∧ Q w) ↔ R ∧ w = z) :
    (S * T) i j x y = entry k i j R (PathPoly.comp (s z) (t z)) := by
  rw [CommonOp.mul_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · rw [hs, ht]
      by_cases hi : i = a
      · subst i
        by_cases hj : j = c
        · subst j
          have hz : R ↔ P z ∧ Q z := by simp [h]
          by_cases hp : P z <;> by_cases hq : Q z <;> simp [entry, hz, hp, hq]
        · simp [entry, hj]
      · simp [entry, hi]
    · intro w _ hw
      rw [hs, ht]
      by_cases hp : P w
      · have hq : ¬ Q w := fun hq ↦ hw ((h w).mp ⟨hp, hq⟩).2
        simp [entry, hq]
      · simp [entry, hp]
  · intro v _ hv
    apply Finset.sum_eq_zero
    intro w _
    simp [hs, entry, hv]

abbrev arrow (h : a.level < b.level) (e : KUnit m₀ a b) : PathPoly k m₀ a b :=
  PathPoly.ofArrow (.kUnit h e)

def result (h : a.level < b.level) (e : Option (KUnit m₀ a b)) : PathPoly k m₀ a b :=
  e.elim 0 (arrow k h)

lemma eval (t : TestKIdx) :
    (longTestLawWord (.inr (.testK t))).eval (evalWordMonoid (substTagOp k)) =
      substTagOp k (testKLeftTags t).1 * substTagOp k (testKLeftTags t).2 -
        (testKResultTag? t).elim 0 (substTagOp k) := by
  simp only [longTestLawWord]
  cases testKResultTag? t with
  | none =>
    rw [WordLaw.eval_singlePos, evalWordMonoid_substTagOp_word6 k _ (by simp)]
    simp
  | some r =>
    have h : word6 [(testKLeftTags t).1, (testKLeftTags t).2] ≠ word6 [r] :=
      fun he ↦ testKLeftTags_second_ne_padding t (congrFun he 4)
    rw [WordLaw.eval_sub h, evalWordMonoid_substTagOp_word6 k _ (by simp),
      evalWordMonoid_substTagOp_word6 k _ (by simp)]
    simp

variable (i j : Vertex) (x y : PosVec m₀)

lemma scalar (s : ScalarArrowIdx) (ha : s.src = a) (hb : s.tgt = b)
    (h : a.level < b.level) (e : KUnit m₀ a b) (he : HEq e (s.toKUnit m₀)) :
    opScalar k s i j x y = entry k i j (x = y) (arrow k h e) := by
  subst ha hb
  cases eq_of_heq he
  rfl

lemma row (f : InFamIdx) (ha : f.base.v.1 = a) (hb : Vertex.line f.a = b)
    (h : a.level < b.level) (e : KUnit m₀ a b)
    (he : HEq e (f.toKUnit m₀ ((hIdxEquivPos m₀).symm x))) :
    opRow k f i j x y = entry k i j (y = posZero m₀_pos) (arrow k h e) := by
  subst ha hb
  cases eq_of_heq he
  rfl

lemma col (f : OutFamIdx) (ha : Vertex.line f.a = a) (hb : f.base.w.1 = b)
    (h : a.level < b.level) (e : KUnit m₀ a b)
    (he : HEq e (f.toKUnit m₀ ((hIdxEquivPos m₀).symm y))) :
    opCol k f i j x y = entry k i j (x = posZero m₀_pos) (arrow k h e) := by
  subst ha hb
  cases eq_of_heq he
  rfl

lemma scalar_result (h : a.level < b.level) (r : Option (Tag m₀)) (e : Option (KUnit m₀ a b))
    (hr : ScalarResult r e) :
    r.elim 0 (substTagOp k) i j x y = entry k i j (x = y) (result k h e) := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨s, d, rfl, rfl, ha, hb, he⟩
  · exact (entry_zero k i j (x = y)).symm
  · rw [Option.elim, substTagOp_tagScalar]
    exact scalar k i j x y s ha hb h d he


/-- An entry labelled by the relation for a composable pair of matrix units. -/
def relation (P : Prop) [Decidable P] (hab : a.level < b.level) (hbc : b.level < c.level)
    (e₂ : KUnit m₀ b c) (e₁ : KUnit m₀ a b) : RelPoly k i j :=
  if hi : i = a then
    if hj : j = c then
      if P then hi.symm ▸ hj.symm ▸ RelPoly.single k (.inl (.kComp a b c hab hbc e₂ e₁)) else 0
    else 0
  else 0

/-- The six families differ only in their support and the indices of their two units. -/
def assign : TestKIdx → RelCommonOp k
  | .dd s₂ s₁ h => fun i j x y ↦
    relation k i j (x = y) (h ▸ s₁.level_lt) s₂.level_lt (s₂.toKUnit m₀) (h ▸ s₁.toKUnit m₀)
  | .b_d f s h => fun i j x y ↦
    relation k i j (y = posZero m₀_pos) (h ▸ s.level_lt) (f.base.v.level_lt_line f.a)
      (f.toKUnit m₀ ((hIdxEquivPos m₀).symm x)) (h ▸ s.toKUnit m₀)
  | .d_c s f h => fun i j x y ↦
    relation k i j (x = posZero m₀_pos) (h ▸ f.base.w.line_lt_level f.a) s.level_lt
      (s.toKUnit m₀) (h ▸ f.toKUnit m₀ ((hIdxEquivPos m₀).symm y))
  | .c_b c b h => fun i j x y ↦
    relation k i j True (h ▸ b.base.v.level_lt_line b.a) (c.base.w.line_lt_level c.a)
      (c.toKUnit m₀ ((hIdxEquivPos m₀).symm y)) (h ▸ b.toKUnit m₀ ((hIdxEquivPos m₀).symm x))
  | .c_exIn c v a h => fun i j x y ↦
    relation k i j (x = posZero m₀_pos) (h ▸ v.level_lt_line a) (c.base.w.line_lt_level c.a)
      (c.toKUnit m₀ ((hIdxEquivPos m₀).symm y)) (h ▸ (ScalarArrowIdx.extraIn v a).toKUnit m₀)
  | .exOut_b a w b h => fun i j x y ↦
    relation k i j (y = posZero m₀_pos) (h ▸ b.base.v.level_lt_line b.a) (w.line_lt_level a)
      ((ScalarArrowIdx.extraOut a w).toKUnit m₀) (h ▸ b.toKUnit m₀ ((hIdxEquivPos m₀).symm x))

lemma compare (t : TestKIdx) (P : Prop) [Decidable P] (hab : a.level < b.level)
    (hbc : b.level < c.level) (e₂ : KUnit m₀ b c) (e₁ : KUnit m₀ a b)
    (hprod : (substTagOp k (testKLeftTags t).1 * substTagOp k (testKLeftTags t).2) i j x y =
      entry k i j P (PathPoly.comp (arrow k hbc e₂) (arrow k hab e₁)))
    (hresult : (testKResultTag? t).elim 0 (substTagOp k) i j x y =
      entry k i j P (result k (lt_trans hab hbc) (e₂.comp? e₁))) :
    relDiff k (relation k i j P hab hbc e₂ e₁) =
      (longTestLawWord (.inr (.testK t))).eval (evalWordMonoid (substTagOp k)) i j x y := by
  rw [eval]
  change _ = (substTagOp k (testKLeftTags t).1 * substTagOp k (testKLeftTags t).2) i j x y -
    (testKResultTag? t).elim 0 (substTagOp k) i j x y
  rw [hprod, hresult]
  by_cases hi : i = a
  · subst i
    by_cases hj : j = c
    · subst j
      by_cases h : P
      · simp only [relation, entry, ↓reduceDIte, h, ↓reduceIte]
        refine (relDiff_single k _).trans ?_
        dsimp only [aRelPoly, structRelPoly, result]
        cases e₂.comp? e₁ <;> simp [arrow]
      · simp [relation, entry, h]
    · simp [relation, entry, hj]
  · simp [relation, entry, hi]

lemma relDiff_assign (t : TestKIdx) :
    relDiff k (assign k t i j x y) =
      (longTestLawWord (.inr (.testK t))).eval (evalWordMonoid (substTagOp k)) i j x y := by
  cases t with
  | dd s₂ s₁ h =>
    rw [assign]
    apply compare
    · dsimp only [testKLeftTags]
      rw [substTagOp_tagScalar, substTagOp_tagScalar]
      refine mul_entry (a := s₁.src) (b := s₂.src) (c := s₂.tgt) k
        (opScalar k s₂) (opScalar k s₁) i j x y x (· = y) (x = ·) (x = y)
        (fun _ ↦ arrow k s₂.level_lt (s₂.toKUnit m₀))
        (fun _ ↦ arrow k (h ▸ s₁.level_lt) (h ▸ s₁.toKUnit m₀))
        (fun _ _ ↦ rfl)
        (fun v w ↦ scalar k i v x w s₁ rfl h
          (h ▸ s₁.level_lt) (h ▸ s₁.toKUnit m₀)
          (KUnit.heq_recTgt h _ _ rfl)) ?_
      intro w
      grind
    · exact scalar_result k i j x y _ _ _
        (dd_scalarResult s₂ s₁ h _ _ rfl rfl rfl (KUnit.heq_recTgt h _ _ rfl) HEq.rfl)
  | b_d f s h =>
    rw [assign]
    apply compare
    · dsimp only [testKLeftTags]
      rw [substTagOp_tagRow, substTagOp_tagScalar]
      refine mul_entry (a := s.src) (b := f.base.v.1) (c := .line f.a) k
        (opRow k f) (opScalar k s) i j x y x (fun _ ↦ y = posZero m₀_pos) (x = ·) (y = posZero m₀_pos)
        (fun w ↦ arrow k (f.base.v.level_lt_line f.a) (f.toKUnit m₀ ((hIdxEquivPos m₀).symm w)))
        (fun _ ↦ arrow k (h ▸ s.level_lt) (h ▸ s.toKUnit m₀))
        (fun _ _ ↦ rfl)
        (fun v w ↦ scalar k i v x w s rfl h
          (h ▸ s.level_lt) (h ▸ s.toKUnit m₀)
          (KUnit.heq_recTgt h _ _ rfl)) ?_
      intro w
      simp [eq_comm]
    · rcases b_d_rowResult f s h ((hIdxEquivPos m₀).symm x)
        (f.toKUnit m₀ ((hIdxEquivPos m₀).symm x)) (h ▸ s.toKUnit m₀) rfl rfl rfl (KUnit.heq_recTgt h _ _ rfl) HEq.rfl with
        ⟨hr, he⟩ | ⟨f', e, hr, he, ha, hu, hf⟩
      · rw [hr, he]; exact (entry_zero k i j _).symm
      · rw [hr, he, Option.elim, substTagOp_tagRow]
        exact row k i j x y f' hu (congrArg Vertex.line ha) _ e hf
  | d_c s f h =>
    rw [assign]
    apply compare
    · dsimp only [testKLeftTags]
      rw [substTagOp_tagScalar, substTagOp_tagCol]
      refine mul_entry (a := .line f.a) (b := s.src) (c := s.tgt) k
        (opScalar k s) (opCol k f) i j x y y (· = y) (fun _ ↦ x = posZero m₀_pos) (x = posZero m₀_pos)
        (fun _ ↦ arrow k s.level_lt (s.toKUnit m₀))
        (fun w ↦ arrow k (h ▸ f.base.w.line_lt_level f.a) (h ▸ f.toKUnit m₀ ((hIdxEquivPos m₀).symm w)))
        (fun _ _ ↦ rfl)
        (fun v w ↦ col k i v x w f rfl h
          (h ▸ f.base.w.line_lt_level f.a) (h ▸ f.toKUnit m₀ ((hIdxEquivPos m₀).symm w))
          (KUnit.heq_recTgt h _ _ rfl)) ?_
      intro w
      exact and_comm
    · rcases d_c_colResult s f h ((hIdxEquivPos m₀).symm y)
        (s.toKUnit m₀) (h ▸ f.toKUnit m₀ ((hIdxEquivPos m₀).symm y)) rfl h rfl (KUnit.heq_recTgt h _ _ rfl) HEq.rfl with
        ⟨hr, he⟩ | ⟨f', e, hr, he, ha, hw, hf⟩
      · rw [hr, he]; exact (entry_zero k i j _).symm
      · rw [hr, he, Option.elim, substTagOp_tagCol]
        exact col k i j x y f' (congrArg Vertex.line ha) hw _ e hf
  | c_b c b h =>
    rw [assign]
    apply compare
    · dsimp only [testKLeftTags]
      rw [substTagOp_tagCol, substTagOp_tagRow]
      refine mul_entry (a := b.base.v.1) (b := .line c.a) (c := c.base.w.1) k
        (opCol k c) (opRow k b) i j x y (posZero m₀_pos)
        (· = posZero m₀_pos) (· = posZero m₀_pos) True
        (fun _ ↦ arrow k (c.base.w.line_lt_level c.a) (c.toKUnit m₀ ((hIdxEquivPos m₀).symm y)))
        (fun _ ↦ arrow k (h ▸ b.base.v.level_lt_line b.a) (h ▸ b.toKUnit m₀ ((hIdxEquivPos m₀).symm x)))
        (fun _ _ ↦ rfl)
        (fun v w ↦ row k i v x w b rfl (congrArg Vertex.line h)
          (h ▸ b.base.v.level_lt_line b.a) (h ▸ b.toKUnit m₀ ((hIdxEquivPos m₀).symm x))
          (by cases b; cases h; rfl)) (by simp)
    · have hprod := c_b_scalarResult c b h ((hIdxEquivPos m₀).symm x) ((hIdxEquivPos m₀).symm y)
        (c.toKUnit m₀ ((hIdxEquivPos m₀).symm y))
        (h ▸ b.toKUnit m₀ ((hIdxEquivPos m₀).symm x)) rfl (congrArg Vertex.line h) rfl
        (by cases b; cases h; rfl) HEq.rfl
      simp only [(hIdxEquivPos m₀).symm.injective.eq_iff] at hprod
      by_cases hxy : x = y
      · rw [ite_eq_left hxy] at hprod
        simpa only [entry, hxy, ↓reduceIte] using
          (scalar_result k i j x y (lt_trans (h ▸ b.base.v.level_lt_line b.a)
            (c.base.w.line_lt_level c.a)) _ _ hprod)
      · rw [ite_eq_right hxy] at hprod
        rw [hprod.eq_none]
        rcases c_b_result_cases c b h with hr | ⟨s, hr⟩
        · rw [hr]; exact (entry_zero k i j _).symm
        · rw [hr, Option.elim, substTagOp_tagScalar]
          simp [result, opScalar, hxy]
  | c_exIn c v a h =>
    subst a
    rw [assign]
    apply compare
    · dsimp only [testKLeftTags]
      rw [substTagOp_tagCol, substTagOp_tagScalar]
      refine mul_entry (a := v.1) (b := .line c.a) (c := c.base.w.1) k
        (opCol k c) (opScalar k (.extraIn v c.a)) i j x y x
        (· = posZero m₀_pos) (x = ·) (x = posZero m₀_pos)
        (fun _ ↦ arrow k (c.base.w.line_lt_level c.a) (c.toKUnit m₀ ((hIdxEquivPos m₀).symm y)))
        (fun _ ↦ arrow k (v.level_lt_line c.a) ((ScalarArrowIdx.extraIn v c.a).toKUnit m₀))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
      intro w
      grind
    · rw [c_exIn_comp_none c v c.a rfl ((hIdxEquivPos m₀).symm y) _ _ rfl rfl rfl HEq.rfl HEq.rfl]
      exact (entry_zero k i j _).symm
  | exOut_b a w b h =>
    subst a
    rw [assign]
    apply compare
    · dsimp only [testKLeftTags]
      rw [substTagOp_tagScalar, substTagOp_tagRow]
      refine mul_entry (a := b.base.v.1) (b := .line b.a) (c := w.1) k
        (opScalar k (.extraOut b.a w)) (opRow k b) i j x y y
        (· = y) (· = posZero m₀_pos) (y = posZero m₀_pos)
        (fun _ ↦ arrow k (w.line_lt_level b.a) ((ScalarArrowIdx.extraOut b.a w).toKUnit m₀))
        (fun _ ↦ arrow k (b.base.v.level_lt_line b.a) (b.toKUnit m₀ ((hIdxEquivPos m₀).symm x)))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
      intro v
      grind
    · rw [exOut_b_comp_none b.a w b rfl ((hIdxEquivPos m₀).symm x) _ _ rfl rfl rfl HEq.rfl HEq.rfl]
      exact (entry_zero k i j _).symm

end MatrixTest

end GorensteinSymmetry.Part1
