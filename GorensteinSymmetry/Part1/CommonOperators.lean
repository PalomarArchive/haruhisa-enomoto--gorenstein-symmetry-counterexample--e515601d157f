module

public import GorensteinSymmetry.Part1.ConstantOperators

/-! # The presentations and their common operators -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! ### 4.1: Finite Presentations `A'` (`StructRel`) and `A` (`ARel = StructRel ⊕ TestRel`) -/

/-- Structural relations of the intermediate presentation `A'`. -/
inductive StructRel : Type
  | kComp (u v w : Vertex) (huv : level u < level v) (hvw : level v < level w)
      (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v)
  | stepExtraIn (a : Fin 12) (v : InOutsideVertex) (y : Tag m₀)
  | stepExtraOut (a : Fin 12) (w : OutOutsideVertex) (y : Tag m₀)
  | constActionEq (a : Fin 12) (base : InFamBase) (h : HIdx m₀)
      (κ : { y : Tag m₀ // isConstTag y = true })
  | shortLine (I : ShortInterval) (s : ShortLawSlot b₀ m₀)
  | longLineStruct (I : LongInterval) (s : LongStructSlot b₀ m₀)

noncomputable instance : DecidableEq StructRel := Classical.decEq _

/-- Test relations distinguishing `A` from `A'`. -/
inductive TestRel : Type
  | longLineTest (I : LongInterval) (s : LongTestSlot b₀ m₀)

noncomputable instance : DecidableEq TestRel := Classical.decEq _

/-- Complete finite relation set of `A`. -/
abbrev ARel : Type := StructRel ⊕ TestRel

namespace StructRel

@[reducible] def src : StructRel → Vertex
  | .kComp u _ _ _ _ _ _ => u
  | .stepExtraIn _ v _ => v.1
  | .stepExtraOut a _ _ => .line a.castSucc
  | .constActionEq _ base _ _ => base.v.1
  | .shortLine I _ => I.1.src
  | .longLineStruct I _ => I.1.src

@[reducible] def tgt : StructRel → Vertex
  | .kComp _ _ w _ _ _ _ => w
  | .stepExtraIn a _ _ => .line a.succ
  | .stepExtraOut _ w _ => w.1
  | .constActionEq a _ _ _ => .line a.succ
  | .shortLine I _ => I.1.tgt
  | .longLineStruct I _ => I.1.tgt

def equivSum :
    StructRel ≃
      ((Σ (u v w : Vertex) (_ : PLift (level u < level v)) (_ : PLift (level v < level w)),
          KUnit m₀ v w × KUnit m₀ u v) ⊕
        ((Fin 12 × InOutsideVertex × Tag m₀) ⊕ (Fin 12 × OutOutsideVertex × Tag m₀))) ⊕
      ((Fin 12 × InFamBase × HIdx m₀ × { y : Tag m₀ // isConstTag y = true }) ⊕
        ((ShortInterval × ShortLawSlot b₀ m₀) ⊕ (LongInterval × LongStructSlot b₀ m₀))) where
  toFun
    | .kComp u v w huv hvw e₂ e₁ => Sum.inl (Sum.inl ⟨u, v, w, ⟨huv⟩, ⟨hvw⟩, e₂, e₁⟩)
    | .stepExtraIn a v y => Sum.inl (Sum.inr (Sum.inl (a, v, y)))
    | .stepExtraOut a w y => Sum.inl (Sum.inr (Sum.inr (a, w, y)))
    | .constActionEq a base h κ => Sum.inr (Sum.inl (a, base, h, κ))
    | .shortLine I s => Sum.inr (Sum.inr (Sum.inl (I, s)))
    | .longLineStruct I s => Sum.inr (Sum.inr (Sum.inr (I, s)))
  invFun
    | Sum.inl (Sum.inl ⟨u, v, w, ⟨huv⟩, ⟨hvw⟩, e₂, e₁⟩) => .kComp u v w huv hvw e₂ e₁
    | Sum.inl (Sum.inr (Sum.inl (a, v, y))) => .stepExtraIn a v y
    | Sum.inl (Sum.inr (Sum.inr (a, w, y))) => .stepExtraOut a w y
    | Sum.inr (Sum.inl (a, base, h, κ)) => .constActionEq a base h κ
    | Sum.inr (Sum.inr (Sum.inl (I, s))) => .shortLine I s
    | Sum.inr (Sum.inr (Sum.inr (I, s))) => .longLineStruct I s
  left_inv
    | .kComp _ _ _ _ _ _ _ => rfl
    | .stepExtraIn _ _ _ => rfl
    | .stepExtraOut _ _ _ => rfl
    | .constActionEq _ _ _ _ => rfl
    | .shortLine _ _ => rfl
    | .longLineStruct _ _ => rfl
  right_inv
    | Sum.inl (Sum.inl ⟨_, _, _, ⟨_⟩, ⟨_⟩, _, _⟩) => rfl
    | Sum.inl (Sum.inr (Sum.inl (_, _, _))) => rfl
    | Sum.inl (Sum.inr (Sum.inr (_, _, _))) => rfl
    | Sum.inr (Sum.inl (_, _, _, _)) => rfl
    | Sum.inr (Sum.inr (Sum.inl (_, _))) => rfl
    | Sum.inr (Sum.inr (Sum.inr (_, _))) => rfl

noncomputable instance : Fintype StructRel := by
  classical
  exact Fintype.ofEquiv _ equivSum.symm

end StructRel

namespace TestRel

@[reducible] def src : TestRel → Vertex
  | .longLineTest I _ => I.1.src

@[reducible] def tgt : TestRel → Vertex
  | .longLineTest I _ => I.1.tgt

def equivProd : TestRel ≃ LongInterval × LongTestSlot b₀ m₀ where
  toFun | .longLineTest I s => (I, s)
  invFun p := .longLineTest p.1 p.2
  left_inv | .longLineTest _ _ => rfl
  right_inv | (_, _) => rfl

noncomputable instance : Fintype TestRel := by
  classical
  exact Fintype.ofEquiv _ equivProd.symm

end TestRel

@[reducible] def ARel.src : ARel → Vertex
  | Sum.inl r => r.src
  | Sum.inr t => t.src

@[reducible] def ARel.tgt : ARel → Vertex
  | Sum.inl r => r.tgt
  | Sum.inr t => t.tgt

section RelationPolys

variable (k : Type u) [Field k]

/-- Evaluate a `WordLaw` along a `StepInterval` into the free path algebra `PathPoly k m₀`. -/
noncomputable def evalWordLawPoly (J : StepInterval) (L : WordLaw J.len m₀) :
    PathPoly k m₀ J.src J.tgt :=
  L.eval (fun w ↦ PathPoly.ofPath (J.wordPath w))

/-- Polynomial in `PathPoly k m₀` attached to each structural relation `StructRel`. -/
noncomputable def structRelPoly : (r : StructRel) → PathPoly k m₀ r.src r.tgt
  | .kComp _ _ _ huv hvw e₂ e₁ =>
      let prod := PathPoly.comp (PathPoly.ofArrow (CArrow.kUnit hvw e₂))
        (PathPoly.ofArrow (CArrow.kUnit huv e₁))
      match e₂.comp? e₁ with
      | none => prod
      | some e => prod - PathPoly.ofArrow (CArrow.kUnit (lt_trans huv hvw) e)
  | .stepExtraIn a v y =>
      let s : ScalarArrowIdx := .extraIn v a.castSucc
      PathPoly.comp (PathPoly.ofArrow (CArrow.step a y rfl rfl))
        (PathPoly.ofArrow (CArrow.kUnit s.level_lt (s.toKUnit m₀)))
  | .stepExtraOut a w y =>
      let s : ScalarArrowIdx := .extraOut a.succ w
      PathPoly.comp (PathPoly.ofArrow (CArrow.kUnit s.level_lt (s.toKUnit m₀)))
        (PathPoly.ofArrow (CArrow.step a y rfl rfl))
  | .constActionEq a base h κ =>
      let f₀ : InFamIdx := ⟨base, a.castSucc⟩
      let f₁ : InFamIdx := ⟨base, a.succ⟩
      let lhs := PathPoly.comp (PathPoly.ofArrow (CArrow.step a κ.1 rfl rfl))
        (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a.castSucc) (f₀.toKUnit m₀ h)))
      let rhs := ∑ h' : HIdx m₀,
        constAction k base.label κ.1 h' h •
          PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a.succ) (f₁.toKUnit m₀ h'))
      lhs - rhs
  | .shortLine I s =>
      let L : WordLaw I.1.len m₀ := I.2.symm ▸ shortLawWord s
      evalWordLawPoly k I.1 L
  | .longLineStruct I s =>
      let L : WordLaw I.1.len m₀ := I.2.symm ▸ longStructLawWord s
      evalWordLawPoly k I.1 L

/-- Polynomial in `PathPoly k m₀` attached to each test relation `TestRel`. -/
noncomputable def testRelPoly : (t : TestRel) → PathPoly k m₀ t.src t.tgt
  | .longLineTest I s =>
      let L : WordLaw I.1.len m₀ := I.2.symm ▸ longTestLawWord s
      evalWordLawPoly k I.1 L

/-- Polynomial in `PathPoly k m₀` attached to any relation `ARel`. -/
noncomputable def aRelPoly : (r : ARel) → PathPoly k m₀ r.src r.tgt
  | Sum.inl r => structRelPoly k r
  | Sum.inr t => testRelPoly k t

end RelationPolys

/-! ### 4.2: Common-Operator Algebra `CommonOp k` and Matrix Substitution `substArrow` / `substPoly` -/

section CommonOpAlg

variable (k : Type u) [Field k]

/-- Operators on the common spaces `Vertex × PosVec m₀` with entries in the free path algebra
`PathPoly k m₀`: `T i j x y` is the path polynomial from old label `i` at input position `x`
to old label `j` at output position `y`. -/
abbrev CommonOp : Type u :=
  ∀ (i j : Vertex), PosVec m₀ → PosVec m₀ → PathPoly k m₀ i j

namespace CommonOp

variable {k}

noncomputable def one : CommonOp k :=
  fun i j x y ↦ if h : i = j then if x = y then h ▸ PathPoly.one i else 0 else 0

noncomputable def mul (S T : CommonOp k) : CommonOp k :=
  fun i l x z ↦ ∑ j : Vertex, ∑ y : PosVec m₀, PathPoly.comp (S j l y z) (T i j x y)

lemma one_mul (T : CommonOp k) : mul one T = T := by
  funext i l x z
  simp only [mul]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single z]
    · simp [one]
    · intro y _ hy; simp [one, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    apply Finset.sum_eq_zero; intro y _; simp [one, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_one (T : CommonOp k) : mul T one = T := by
  funext i l x z
  simp only [mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single x]
    · simp [one]
    · intro y _ hy; simp [one, hy.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    apply Finset.sum_eq_zero; intro y _; simp [one, hj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_assoc (R S T : CommonOp k) : mul (mul R S) T = mul R (mul S T) := by
  funext i l x w
  simp only [mul]
  simp_rw [PathPoly.sum_comp, PathPoly.comp_sum, PathPoly.comp_assoc]
  have hL :
      (∑ j₂ : Vertex, ∑ y₂ : PosVec m₀, ∑ j₁ : Vertex, ∑ y₁ : PosVec m₀,
        PathPoly.comp (R j₂ l y₂ w) (PathPoly.comp (S j₁ j₂ y₁ y₂) (T i j₁ x y₁))) =
      ∑ p₂ : Vertex × PosVec m₀, ∑ p₁ : Vertex × PosVec m₀,
        PathPoly.comp (R p₂.1 l p₂.2 w) (PathPoly.comp (S p₁.1 p₂.1 p₁.2 p₂.2) (T i p₁.1 x p₁.2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [Fintype.sum_prod_type]
  have hR :
      (∑ j₁ : Vertex, ∑ y₁ : PosVec m₀, ∑ j₂ : Vertex, ∑ y₂ : PosVec m₀,
        PathPoly.comp (R j₂ l y₂ w) (PathPoly.comp (S j₁ j₂ y₁ y₂) (T i j₁ x y₁))) =
      ∑ p₁ : Vertex × PosVec m₀, ∑ p₂ : Vertex × PosVec m₀,
        PathPoly.comp (R p₂.1 l p₂.2 w) (PathPoly.comp (S p₁.1 p₂.1 p₁.2 p₂.2) (T i p₁.1 x p₁.2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]

lemma left_distrib (R S T : CommonOp k) : mul R (S + T) = mul R S + mul R T := by
  funext i l x z
  simp only [mul, Pi.add_apply, PathPoly.comp_add, Finset.sum_add_distrib]

lemma right_distrib (R S T : CommonOp k) : mul (R + S) T = mul R T + mul S T := by
  funext i l x z
  simp only [mul, Pi.add_apply, PathPoly.add_comp, Finset.sum_add_distrib]

lemma zero_mul (T : CommonOp k) : mul 0 T = 0 := by
  funext i l x z; simp [mul]

lemma mul_zero (T : CommonOp k) : mul T 0 = 0 := by
  funext i l x z; simp [mul]

noncomputable instance instRing : Ring (CommonOp k) where
  mul := mul
  one := one
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero

lemma mul_apply (S T : CommonOp k) (i l : Vertex) (x z : PosVec m₀) :
    (S * T) i l x z = ∑ j : Vertex, ∑ y : PosVec m₀, PathPoly.comp (S j l y z) (T i j x y) := rfl

lemma one_apply (i j : Vertex) (x y : PosVec m₀) :
    (1 : CommonOp k) i j x y = if h : i = j then if x = y then h ▸ PathPoly.one i else 0 else 0 := rfl

lemma smul_mul (c : k) (S T : CommonOp k) : (c • S) * T = c • (S * T) := by
  funext i l x z
  simp only [mul_apply, Pi.smul_apply, PathPoly.smul_comp, Finset.smul_sum]

lemma mul_smul (c : k) (S T : CommonOp k) : S * (c • T) = c • (S * T) := by
  funext i l x z
  simp only [mul_apply, Pi.smul_apply, PathPoly.comp_smul, Finset.smul_sum]

/-- Diagonal embedding of label-indexed `PosMat k m₀` operators into `CommonOp k` (a ring hom!). -/
noncomputable def ofPosMat (f : Vertex → PosMat k m₀) : CommonOp k :=
  fun i j x y ↦ if h : i = j then (f i y x) • (h ▸ PathPoly.one i) else 0

/-- Uniform embedding of a single `PosMat k m₀` into `CommonOp k`. -/
noncomputable def ofUniformPosMat (M : PosMat k m₀) : CommonOp k :=
  ofPosMat (fun _ ↦ M)

@[simp]
lemma ofPosMat_zero : ofPosMat (k := k) (fun _ ↦ 0) = 0 := by
  funext i j x y; simp [ofPosMat]

@[simp]
lemma ofPosMat_one : ofPosMat (k := k) (fun _ ↦ 1) = 1 := by
  funext i j x y
  by_cases h : i = j
  · subst h
    by_cases hxy : x = y
    · subst hxy; simp [ofPosMat, one_apply]
    · simp [ofPosMat, one_apply, hxy, Matrix.one_apply_ne (Ne.symm hxy)]
  · simp [ofPosMat, one_apply, h]

lemma ofPosMat_add (f g : Vertex → PosMat k m₀) :
    ofPosMat (fun i ↦ f i + g i) = ofPosMat f + ofPosMat g := by
  funext i j x y
  by_cases h : i = j
  · subst h; simp [ofPosMat, add_smul]
  · simp [ofPosMat, h]

lemma ofPosMat_sub (f g : Vertex → PosMat k m₀) :
    ofPosMat (fun i ↦ f i - g i) = ofPosMat f - ofPosMat g := by
  funext i j x y
  by_cases h : i = j
  · subst h; simp [ofPosMat, sub_smul]
  · simp [ofPosMat, h]

lemma ofPosMat_neg (f : Vertex → PosMat k m₀) :
    ofPosMat (fun i ↦ -f i) = -ofPosMat f := by
  funext i j x y
  by_cases h : i = j
  · subst h; simp [ofPosMat]
  · simp [ofPosMat, h]

lemma ofPosMat_mul (f g : Vertex → PosMat k m₀) :
    ofPosMat (fun i ↦ f i * g i) = ofPosMat f * ofPosMat g := by
  funext i l x z
  simp only [mul_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hil : i = l
    · subst hil
      simp only [ofPosMat, ↓reduceDIte, PathPoly.comp_smul, PathPoly.smul_comp, PathPoly.one_comp,
        smul_smul, ← Finset.sum_smul, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    · simp only [ofPosMat, hil, ↓reduceDIte, PathPoly.zero_comp, Finset.sum_const_zero]
  · intro j _ hj
    apply Finset.sum_eq_zero; intro y _
    simp [ofPosMat, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ofPosMat_sum {ι : Type*} (s : Finset ι) (f : ι → Vertex → PosMat k m₀) :
    ofPosMat (fun i ↦ ∑ x ∈ s, f x i) = ∑ x ∈ s, ofPosMat (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ofPosMat_add, ih]

/-- `ofPosMat` as a ring homomorphism `(∀ i, PosMat k m₀) →+* CommonOp k`. -/
noncomputable def ofPosMatRingHom : (Vertex → PosMat k m₀) →+* CommonOp k where
  toFun := ofPosMat
  map_one' := ofPosMat_one
  map_mul' := ofPosMat_mul
  map_zero' := ofPosMat_zero
  map_add' := ofPosMat_add

lemma ofPosMat_mul_left (f : Vertex → PosMat k m₀) (T : CommonOp k) (i l : Vertex) (x z : PosVec m₀) :
    (ofPosMat f * T) i l x z = ∑ y : PosVec m₀, (f l z y) • T i l x y := by
  simp only [mul_apply]
  rw [Finset.sum_eq_single l]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [ofPosMat, PathPoly.smul_comp, PathPoly.one_comp]
  · intro j _ hj
    apply Finset.sum_eq_zero; intro y _; simp [ofPosMat, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_ofPosMat_right (T : CommonOp k) (f : Vertex → PosMat k m₀) (i l : Vertex) (x z : PosVec m₀) :
    (T * ofPosMat f) i l x z = ∑ y : PosVec m₀, (f i y x) • T i l y z := by
  simp only [mul_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [ofPosMat, PathPoly.comp_smul, PathPoly.comp_one]
  · intro j _ hj
    apply Finset.sum_eq_zero; intro y _; simp [ofPosMat, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ofUniformPosMat_mul_left (M : PosMat k m₀) (T : CommonOp k) (i l : Vertex) (x z : PosVec m₀) :
    (ofUniformPosMat M * T) i l x z = ∑ y : PosVec m₀, (M z y) • T i l x y :=
  ofPosMat_mul_left (fun _ ↦ M) T i l x z

lemma mul_ofUniformPosMat_right (T : CommonOp k) (M : PosMat k m₀) (i l : Vertex) (x z : PosVec m₀) :
    (T * ofUniformPosMat M) i l x z = ∑ y : PosVec m₀, (M y x) • T i l y z :=
  mul_ofPosMat_right T (fun _ ↦ M) i l x z

/-- Single-position transpose on `CommonOp k`: `∑_{i, j} x_{p, i} f_{p, j} T x_{p, i} f_{p, j}`. -/
noncomputable def posTranspose (p : Fin 26) (T : CommonOp k) : CommonOp k :=
  ∑ r : Fin m₀, ∑ c : Fin m₀,
    ofUniformPosMat (posX m₀_pos p r) * ofUniformPosMat (posF m₀_pos p c) *
      T * ofUniformPosMat (posX m₀_pos p r) * ofUniformPosMat (posF m₀_pos p c)

lemma posTranspose_apply (p : Fin 26) (T : CommonOp k) (i l : Vertex) (x z : PosVec m₀) :
    posTranspose p T i l x z = T i l (Function.update x p (z p)) (Function.update z p (x p)) := by
  unfold posTranspose
  simp only [Finset.sum_apply]
  have hterm : ∀ r c : Fin m₀,
      ((ofUniformPosMat (k := k) (posX m₀_pos p r) * ofUniformPosMat (posF m₀_pos p c) *
        T * ofUniformPosMat (posX m₀_pos p r) * ofUniformPosMat (posF m₀_pos p c)) : CommonOp k) i l x z =
      if z p = r ∧ x p = c then T i l (Function.update x p r) (Function.update z p c) else 0 := by
    intro r c
    have hL : ofUniformPosMat (k := k) (posX m₀_pos p r) * ofUniformPosMat (posF m₀_pos p c) =
        ofUniformPosMat (posUnit p r c) := by
      rw [ofUniformPosMat, ofUniformPosMat, ofUniformPosMat, ← ofPosMat_mul]
      congr 1; funext _; rw [posX, posF, posUnit_mul_same]; simp
    rw [hL, _root_.mul_assoc (ofUniformPosMat (posUnit p r c) * T), hL,
      mul_ofUniformPosMat_right]
    simp_rw [ofUniformPosMat_mul_left]
    rw [Finset.sum_eq_single (Function.update x p r)]
    · rw [Finset.sum_eq_single (Function.update z p c)]
      · by_cases hzr : z p = r <;> by_cases hxc : x p = c
        · simp [posUnit, hzr, hxc]
        · simp [posUnit, hzr, hxc]
        · simp [posUnit, hzr, hxc]
        · simp [posUnit, hzr, hxc]
      · intro y _ hy
        have hzero : posUnit (k := k) p r c z y = 0 := by
          rw [posUnit, ite_eq_right_iff]
          rintro ⟨hzr, hzc⟩
          have heq : y = Function.update z p c := by
            rw [hzr, Function.update_idem, ← hzc, Function.update_eq_self]
          exact absurd heq hy
        simp [hzero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy
      have hzero : posUnit (k := k) p r c y x = 0 := by
        rw [posUnit, ite_eq_right_iff]
        rintro ⟨hyr, _⟩
        exact absurd hyr hy
      simp [hzero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [Finset.sum_eq_single (z p)]
  · rw [Finset.sum_eq_single (x p)]
    · simp only [and_self, ↓reduceIte]
    · intro c _ hc; simp [hc.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    apply Finset.sum_eq_zero; intro c _; simp [hr.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Iterated transpose on positions `0, …, n - 1` of `CommonOp k`. -/
noncomputable def transposeUpTo (T : CommonOp k) : (n : ℕ) → n ≤ 26 → CommonOp k
  | 0, _ => T
  | n + 1, hn => posTranspose ⟨n, by omega⟩ (transposeUpTo T n (by omega))

lemma transposeUpTo_apply (T : CommonOp k) :
    ∀ (n : ℕ) (hn : n ≤ 26) (i l : Vertex) (x z : PosVec m₀),
      transposeUpTo T n hn i l x z =
        T i l (fun p ↦ if p.val < n then z p else x p)
              (fun p ↦ if p.val < n then x p else z p)
  | 0, _, i, l, x, z => by simp [transposeUpTo]
  | n + 1, hn, i, l, x, z => by
      rw [transposeUpTo, posTranspose_apply, transposeUpTo_apply T n (by omega)]
      congr 1
      · funext p
        by_cases hpn : p.val = n
        · have hp : p = ⟨n, by omega⟩ := Fin.ext hpn
          rw [hp]; simp
        · have hp : p ≠ ⟨n, by omega⟩ := fun h ↦ hpn (congrArg Fin.val h)
          rw [Function.update_of_ne hp, Function.update_of_ne hp]
          by_cases hlt : p.val < n
          · have hlt' : p.val < n + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ p.val < n + 1 := by omega
            simp [hlt, hlt']
      · funext p
        by_cases hpn : p.val = n
        · have hp : p = ⟨n, by omega⟩ := Fin.ext hpn
          rw [hp]; simp
        · have hp : p ≠ ⟨n, by omega⟩ := fun h ↦ hpn (congrArg Fin.val h)
          rw [Function.update_of_ne hp, Function.update_of_ne hp]
          by_cases hlt : p.val < n
          · have hlt' : p.val < n + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ p.val < n + 1 := by omega
            simp [hlt, hlt']

lemma transposeUpTo_26 (T : CommonOp k) (i l : Vertex) (x z : PosVec m₀) :
    transposeUpTo T 26 (le_refl 26) i l x z = T i l z x := by
  rw [transposeUpTo_apply]
  congr 1 <;> funext p <;> simp [p.isLt]

end CommonOp

/-- Scalar-arrow operator `I_H ⊗ d` in `CommonOp k`. -/
noncomputable def opScalar (s : ScalarArrowIdx) : CommonOp k :=
  fun i j x y ↦
    if hi : i = s.src then
      if hj : j = s.tgt then
        if x = y then
          hi.symm ▸ hj.symm ▸ PathPoly.ofArrow (CArrow.kUnit s.level_lt (s.toKUnit m₀))
        else 0
      else 0
    else 0

/-- Incoming `H`-family row operator `B_f` in `CommonOp k` (supported on output `posZero`). -/
noncomputable def opRow (f : InFamIdx) : CommonOp k :=
  fun i j x y ↦
    if hi : i = f.base.v.1 then
      if hj : j = .line f.a then
        if y = posZero m₀_pos then
          hi.symm ▸ hj.symm ▸
            PathPoly.ofArrow (CArrow.kUnit (f.base.v.level_lt_line f.a)
              (f.toKUnit m₀ ((hIdxEquivPos m₀).symm x)))
        else 0
      else 0
    else 0

/-- Outgoing `H`-family column operator `C_f` in `CommonOp k` (supported on input `posZero`). -/
noncomputable def opCol (f : OutFamIdx) : CommonOp k :=
  fun i j x y ↦
    if hi : i = .line f.a then
      if hj : j = f.base.w.1 then
        if x = posZero m₀_pos then
          hi.symm ▸ hj.symm ▸
            PathPoly.ofArrow (CArrow.kUnit (f.base.w.line_lt_level f.a)
              (f.toKUnit m₀ ((hIdxEquivPos m₀).symm y)))
        else 0
      else 0
    else 0

/-- Multi-step interval operator `G_J` in `CommonOp k`. -/
noncomputable def opStep (J : StepInterval) : CommonOp k :=
  fun i j x y ↦
    if hi : i = J.src then
      if hj : j = J.tgt then
        if (∀ p ∈ J.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J.activePos, y p = x p) then
          hi.symm ▸ hj.symm ▸ PathPoly.ofPath (J.wordPath (posToWord J y))
        else 0
      else 0
    else 0

/-- Helper for the self-path row `moveOp idx * f_{0, y.1} * f_{1, y.2} * G_0 * B_{i, 0}` used in
`extraDefWord` for `lrScalar, lrE, lrQ, lrG`. -/
noncomputable def opPathRow (idx : Fin 22) (yTag : Tag m₀) (label : Vertex) : CommonOp k :=
  let s0 : Fin 12 := ⟨0, by decide⟩
  CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ idx) *
    CommonOp.ofUniformPosMat (posF m₀_pos (slotPos1 s0) yTag.1) *
    CommonOp.ofUniformPosMat (posF m₀_pos (slotPos2 s0) yTag.2) *
    opStep k (.singleton s0) *
    opRow k (inFamFromP label ⟨0, by decide⟩)

/-- Helper `opERow k` (the `E`-row operator) factored out so `opExtra` is non-recursive. -/
noncomputable def opERow : CommonOp k :=
  ∑ a : { a : Vertex // a ≠ .p },
    opRow k (inFamFromP a.1 ⟨1, by decide⟩) *
      CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ spExch) *
      CommonOp.ofUniformPosMat (projStar m₀_pos)

/-- Extra-definition operator `opExtra k e` in `CommonOp k` (explicit non-circular stage formulas). -/
noncomputable def opExtra : ExtraDefIdx → CommonOp k
  | .gaPStar a =>
      opStep k (.singleton a) * CommonOp.ofUniformPosMat (projStar m₀_pos)
  | .transC f step =>
      CommonOp.transposeUpTo (opCol k f) (step.val + 1) (by omega)
  | .transG a step =>
      CommonOp.transposeUpTo (opStep k (.singleton a) * CommonOp.ofUniformPosMat (projStar m₀_pos))
        (step.val + 1) (by omega)
  | .eTerm a =>
      opRow k (inFamFromP a.1 ⟨1, by decide⟩) *
        CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ spExch) *
        CommonOp.ofUniformPosMat (projStar m₀_pos)
  | .eRow => opERow k
  | .qOp fam =>
      match fam with
      | Sum.inl (Sum.inl s) =>
          CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ spX) *
            opScalar k s * CommonOp.ofUniformPosMat (projStar m₀_pos)
      | Sum.inl (Sum.inr f) =>
          CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ spX) * opRow k f
      | Sum.inr (Sum.inl f) =>
          CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ spX) *
            CommonOp.transposeUpTo (opCol k f) 26 (le_refl 26)
      | Sum.inr (Sum.inr a) =>
          CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ spX) *
            CommonOp.transposeUpTo (opStep k (.singleton a) * CommonOp.ofUniformPosMat (projStar m₀_pos))
              26 (le_refl 26)
  | .lrScalar side =>
      opPathRow k (spBSelf side) (tagExtra (.lrScalar side)) .p +
        CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ (spSSelf side)) *
          CommonOp.ofUniformPosMat (projStar m₀_pos) *
          CommonOp.ofPosMat (fun i ↦ if .p = i then 1 else 0) -
        CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ (spBOther side)) * opERow k
  | .lrE side y =>
      opPathRow k (spBSelf side) (tagExtra (.lrE side y)) .p +
        CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ (spD y)) * opERow k
  | .lrQ side y fam =>
      opPathRow k (spBSelf side) (tagExtra (.lrQ side y fam)) .p +
        opPathRow k (spD y) (tagExtra (.qOp fam)) fam.srcLabel
  | .lrG side y fam =>
      let wG : CommonOp k :=
        match fam with
        | .pOutside w i β =>
            have hwOut : w.1.isOutside = true := by
              rcases w.2 with h | h | h <;> simp [h, Vertex.isOutside, Vertex.isLine]
            have hlt : level Vertex.p < level w.1 := by
              rcases w.2 with h | h | h <;> simp [h, Vertex.level]
            let s : ScalarArrowIdx := .outside ⟨.p, rfl⟩ ⟨w.1, hwOut⟩ hlt i (.common ()) β
            CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ (spD y)) *
              opScalar k s * CommonOp.ofUniformPosMat (projStar m₀_pos)
        | .pExtra a =>
            let s : ScalarArrowIdx := .extraIn ⟨.p, Or.inl rfl⟩ a
            CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ (spD y)) *
              opScalar k s * CommonOp.ofUniformPosMat (projStar m₀_pos)
        | .pInH i a =>
            CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ (spD y)) * opRow k (inFamFromP i a)
      opPathRow k (spBSelf side) (tagExtra (.lrG side y fam)) .p + wG

/-- Operator in `CommonOp k` for each `NamedTagConst0`. -/
noncomputable def substTagConst0 : NamedTagConst0 → CommonOp k
  | .scalarVar s => opScalar k s
  | .rowVar f => opRow k f
  | .colVar f => opCol k f
  | .stepVar J => opStep k J
  | .extraDef e => opExtra k e
  | c => CommonOp.ofPosMat (fun i ↦ const0Mat k i c)

/-- Operator in `CommonOp k` for each `NamedTag b₀ m₀`. -/
noncomputable def substTagNamed : NamedTag b₀ m₀ → CommonOp k
  | Sum.inl c => substTagConst0 k c
  | Sum.inr (Sum.inl (p, u)) => CommonOp.ofUniformPosMat (posUnitKindMat k p u)
  | Sum.inr (Sum.inr (r, Sum.inl (I, bk))) => CommonOp.ofUniformPosMat (blockKindMat k I r bk)
  | Sum.inr (Sum.inr (r, Sum.inr ⟨J, sub, mk⟩)) => CommonOp.ofUniformPosMat (minorKindMat k J sub r mk)

/-- Operator in `CommonOp k` substituted for each tag `y : Tag m₀` on every line step. -/
noncomputable def substTagOp (y : Tag m₀) : CommonOp k :=
  match decodeTag y with
  | none => 0
  | some t => substTagNamed k t

lemma substTagOp_namedTagEmb (t : NamedTag b₀ m₀) :
    substTagOp k (namedTagEmb t) = substTagNamed k t := by
  unfold substTagOp; rw [decodeTag_namedTagEmb]

lemma substTagOp_of_isConst {y : Tag m₀} (hy : isConstTag y = true) :
    substTagOp k y = CommonOp.ofPosMat (fun i ↦ constPosMat k i y) := by
  unfold substTagOp constPosMat
  unfold isConstTag at hy
  cases h : decodeTag y with
  | none =>
      simp only [CommonOp.ofPosMat_zero]
  | some t =>
      rw [h] at hy
      cases t with
      | inl c =>
          cases c <;> simp [NamedTag.isConstant, NamedTagConst0.isConstant] at hy <;> rfl
      | inr t' =>
          rcases t' with ⟨p, u⟩ | ⟨r, ⟨I, bk⟩ | ⟨J, sub, mk⟩⟩ <;> rfl

@[simp]
lemma substTagOp_tagU : substTagOp k tagU = 1 := by
  rw [tagU, ← namedTagEmb_u, substTagOp_namedTagEmb]; exact CommonOp.ofPosMat_one

lemma substTagOp_tagScalar (s : ScalarArrowIdx) : substTagOp k (tagScalar s) = opScalar k s := by
  rw [tagScalar, substTagOp_namedTagEmb]; rfl

lemma substTagOp_tagRow (f : InFamIdx) : substTagOp k (tagRow f) = opRow k f := by
  rw [tagRow, substTagOp_namedTagEmb]; rfl

lemma substTagOp_tagCol (f : OutFamIdx) : substTagOp k (tagCol f) = opCol k f := by
  rw [tagCol, substTagOp_namedTagEmb]; rfl

lemma substTagOp_tagStep (J : StepInterval) : substTagOp k (tagStep J) = opStep k J := by
  rw [tagStep, substTagOp_namedTagEmb]; rfl

lemma substTagOp_tagExtra (e : ExtraDefIdx) : substTagOp k (tagExtra e) = opExtra k e := by
  rw [tagExtra, substTagOp_namedTagEmb]; rfl

lemma substTagOp_tagPosUnit (p : Fin 26) (u : PosUnitKind m₀) :
    substTagOp k (tagPosUnit p u) = CommonOp.ofUniformPosMat (posUnitKindMat k p u) := by
  rw [tagPosUnit, substTagOp_namedTagEmb]; rfl

lemma substTagOp_tagProj (P : ProjTag) :
    substTagOp k (tagProj P) = CommonOp.ofUniformPosMat (projZeroSet m₀_pos P.support) := by
  rw [tagProj, substTagOp_namedTagEmb]; rfl

lemma substTagOp_tagLabelProj (v : Vertex) :
    substTagOp k (tagLabelProj v) = CommonOp.ofPosMat (fun i ↦ if v = i then 1 else 0) := by
  rw [tagLabelProj, substTagOp_namedTagEmb]; rfl

lemma substTagOp_tagMoveOp (idx : Fin 22) :
    substTagOp k (tagMoveOp idx) = CommonOp.ofUniformPosMat (moveOpMat two_le_m₀ idx) := by
  rw [tagMoveOp, tagMoveOpPre, substTagOp_namedTagEmb]; rfl

lemma substTagOp_tagF (p : Fin 26) (r : Fin m₀) :
    substTagOp k (tagF p r) = CommonOp.ofUniformPosMat (posF m₀_pos p r) := by
  unfold tagF
  split_ifs with h
  · have hr : r = ⟨0, m₀_pos⟩ := Fin.ext h
    subst hr
    rw [tagD, substTagOp_namedTagEmb, substTagNamed, posUnitKindMat, posF_zero]
  · rw [substTagOp_namedTagEmb]; rfl

lemma substTagOp_tagX (p : Fin 26) (r : Fin m₀) :
    substTagOp k (tagX p r) = CommonOp.ofUniformPosMat (posX m₀_pos p r) := by
  unfold tagX
  split_ifs with h
  · have hr : r = ⟨0, m₀_pos⟩ := Fin.ext h
    subst hr
    rw [tagD, substTagOp_namedTagEmb, substTagNamed, posUnitKindMat, posX_zero]
  · rw [substTagOp_namedTagEmb]; rfl

lemma evalWordMonoid_substTagOp_word2 (a b : Tag m₀) :
    evalWordMonoid (substTagOp k) (word2 a b) = substTagOp k a * substTagOp k b := by
  rw [word2, evalWordMonoid_padRight m₀_pos (substTagOp k) (substTagOp_tagU k) 2 [a, b] (by simp)]
  simp

lemma evalWordMonoid_substTagOp_word2_1 (a : Tag m₀) :
    evalWordMonoid (substTagOp k) (word2_1 a) = substTagOp k a := by
  rw [word2_1, evalWordMonoid_padRight m₀_pos (substTagOp k) (substTagOp_tagU k) 2 [a] (by simp)]
  simp

lemma evalWordMonoid_substTagOp_word6 (letters : List (Tag m₀)) (hlen : letters.length ≤ 6) :
    evalWordMonoid (substTagOp k) (word6 letters) = (letters.map (substTagOp k)).prod :=
  evalWordMonoid_padRight m₀_pos (substTagOp k) (substTagOp_tagU k) 6 letters hlen

/-! #### Algebraic identities on `CommonOp k` for structural laws -/

lemma opScalar_comm_ofUniformPosMat (s : ScalarArrowIdx) (M : PosMat k m₀) :
    opScalar k s * CommonOp.ofUniformPosMat M = CommonOp.ofUniformPosMat M * opScalar k s := by
  funext i l x z
  rw [CommonOp.mul_ofUniformPosMat_right, CommonOp.ofUniformPosMat_mul_left]
  by_cases hi : i = s.src
  · subst hi
    by_cases hl : l = s.tgt
    · subst hl
      rw [Finset.sum_eq_single z, Finset.sum_eq_single x]
      · simp [opScalar]
      · intro y _ hy; simp [opScalar, hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [opScalar, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [opScalar, hl]
  · simp [opScalar, hi]

lemma opScalar_support (s : ScalarArrowIdx) :
    CommonOp.ofPosMat (fun i ↦ if s.tgt = i then 1 else 0) * opScalar k s *
      CommonOp.ofPosMat (fun i ↦ if s.src = i then 1 else 0) = opScalar k s := by
  funext i l x z
  rw [CommonOp.mul_ofPosMat_right]
  simp_rw [CommonOp.ofPosMat_mul_left]
  by_cases hi : i = s.src
  · subst hi
    by_cases hl : l = s.tgt
    · subst hl
      simp only [↓reduceIte, Matrix.one_apply]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, one_smul]
        rw [Finset.sum_eq_single z]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [opScalar, hl]
  · simp [opScalar, hi]

lemma opRow_support (f : InFamIdx) :
    CommonOp.ofUniformPosMat (projStar m₀_pos) *
      CommonOp.ofPosMat (fun i ↦ if .line f.a = i then 1 else 0) * opRow k f *
      CommonOp.ofPosMat (fun i ↦ if f.base.v.1 = i then 1 else 0) = opRow k f := by
  funext i l x z
  rw [CommonOp.mul_ofPosMat_right]
  rw [mul_assoc (CommonOp.ofUniformPosMat (projStar m₀_pos))]
  simp_rw [CommonOp.ofUniformPosMat_mul_left, CommonOp.ofPosMat_mul_left]
  by_cases hi : i = f.base.v.1
  · subst hi
    by_cases hl : l = .line f.a
    · subst hl
      simp only [↓reduceIte, Matrix.one_apply]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, one_smul]
        rw [Finset.sum_eq_single (posZero m₀_pos)]
        · rw [Finset.sum_eq_single (posZero m₀_pos)]
          · by_cases hz : z = posZero m₀_pos
            · subst hz
              have hP : projStar (k := k) m₀_pos (posZero m₀_pos) (posZero m₀_pos) = 1 := by
                simp [projStar, projZeroSet, posZero]
              simp [hP]
            · have hP : projStar (k := k) m₀_pos z (posZero m₀_pos) = 0 := by
                simp [projStar, projZeroSet, hz]
              simp [hP, opRow, hz]
          · intro y _ hy; simp [opRow, hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          have hP : projStar (k := k) m₀_pos z y = 0 := by
            rw [projStar, projZeroSet, Matrix.diagonal_apply]
            split_ifs with hzy h0
            · exfalso; apply hy; rw [← hzy]; funext p; exact h0 p (Finset.mem_univ p)
            · rfl
            · rfl
          simp [hP]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [opRow, hl]
  · simp [opRow, hi]

lemma opCol_support (f : OutFamIdx) :
    CommonOp.ofPosMat (fun i ↦ if f.base.w.1 = i then 1 else 0) * opCol k f *
      CommonOp.ofPosMat (fun i ↦ if .line f.a = i then 1 else 0) *
      CommonOp.ofUniformPosMat (projStar m₀_pos) = opCol k f := by
  funext i l x z
  rw [CommonOp.mul_ofUniformPosMat_right]
  simp_rw [CommonOp.mul_ofPosMat_right, CommonOp.ofPosMat_mul_left]
  by_cases hi : i = .line f.a
  · subst hi
    by_cases hl : l = f.base.w.1
    · subst hl
      simp only [↓reduceIte, Matrix.one_apply]
      rw [Finset.sum_eq_single (posZero m₀_pos)]
      · rw [Finset.sum_eq_single (posZero m₀_pos)]
        · rw [Finset.sum_eq_single z]
          · by_cases hx : x = posZero m₀_pos
            · subst hx
              have hP : projStar (k := k) m₀_pos (posZero m₀_pos) (posZero m₀_pos) = 1 := by
                simp [projStar, projZeroSet, posZero]
              simp [hP]
            · have hP : projStar (k := k) m₀_pos (posZero m₀_pos) x = 0 := by
                simp [projStar, projZeroSet, Ne.symm hx]
              simp [hP, opCol, hx]
          · intro y _ hy; simp [hy.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy; simp [opCol, hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        have hP : projStar (k := k) m₀_pos y x = 0 := by
          rw [projStar, projZeroSet, Matrix.diagonal_apply]
          split_ifs with hyx h0
          · exfalso; apply hy; funext p; exact h0 p (Finset.mem_univ p)
          · rfl
          · rfl
        simp [hP]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [opCol, hl]
  · simp [opCol, hi]

/-- If `M : PosMat k m₀` commutes with every `posUnit p i₁ i₂` for `p ∈ J.activePos`,
then `opStep k J` commutes with `CommonOp.ofUniformPosMat M`. -/
lemma opStep_comm_ofUniformPosMat_of_posUnit {J : StepInterval} {M : PosMat k m₀}
    (hM : ∀ p ∈ J.activePos, ∀ i₁ i₂ : Fin m₀, M * posUnit p i₁ i₂ = posUnit p i₁ i₂ * M) :
    opStep k J * CommonOp.ofUniformPosMat M = CommonOp.ofUniformPosMat M * opStep k J := by
  have hdiag : ∀ x y : PosVec m₀, M y x ≠ 0 → ∀ p ∈ J.activePos, y p = x p := by
    intro x y hne p hp
    have h := congrFun (congrFun (hM p hp (y p) (y p)) y) x
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    have hR : (∑ z : PosVec m₀, posUnit (k := k) p (y p) (y p) y z * M z x) = M y x := by
      rw [Finset.sum_eq_single y]
      · simp [posUnit, Function.update_eq_self]
      · intro z _ hz
        rw [posUnit, ite_eq_right_iff.mpr]
        · simp
        · rintro ⟨h1, h2⟩
          rw [← h2, Function.update_eq_self] at h1
          exact absurd h1.symm hz
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hL : (∑ z : PosVec m₀, M y z * posUnit (k := k) p (y p) (y p) z x) =
        if x p = y p then M y x else 0 := by
      rw [Finset.sum_eq_single x]
      · by_cases hxy : x p = y p
        · simp [posUnit, hxy]
        · simp [posUnit, hxy]
      · intro z _ hz
        rw [posUnit, ite_eq_right_iff.mpr]
        · simp
        · rintro ⟨hzp, hzx⟩
          rw [← hzx, Function.update_eq_self] at hzp
          exact absurd hzp hz
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hL, hR] at h
    by_contra hne'
    have hxne : x p ≠ y p := Ne.symm hne'
    simp [hxne] at h
    exact hne h.symm
  have hindep_step : ∀ x y : PosVec m₀, (∀ p ∈ J.activePos, y p = x p) →
      ∀ p ∈ J.activePos, ∀ v : Fin m₀,
        M (Function.update y p v) (Function.update x p v) = M y x := by
    intro x y hxy p hp v
    have h := congrFun (congrFun (hM p hp (x p) v) y) (Function.update x p v)
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    have hL : (∑ z : PosVec m₀, M y z * posUnit (k := k) p (x p) v z (Function.update x p v)) = M y x := by
      rw [Finset.sum_eq_single x]
      · simp [posUnit, Function.update_idem, Function.update_eq_self]
      · intro z _ hz
        rw [posUnit, ite_eq_right_iff.mpr]
        · simp
        · rintro ⟨h1, _⟩
          rw [Function.update_idem, Function.update_eq_self] at h1
          exact absurd h1 hz
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hR : (∑ z : PosVec m₀, posUnit (k := k) p (x p) v y z * M z (Function.update x p v)) =
        M (Function.update y p v) (Function.update x p v) := by
      rw [Finset.sum_eq_single (Function.update y p v)]
      · simp [posUnit, hxy p hp, Function.update_idem]
      · intro z _ hz
        rw [posUnit, ite_eq_right_iff.mpr]
        · simp
        · rintro ⟨h1, h2⟩
          have hzy : z = Function.update y p v := by
            have hupd := congrArg (fun f : PosVec m₀ ↦ Function.update f p v) h1
            simp only [Function.update_idem] at hupd
            rw [← h2, Function.update_eq_self] at hupd
            rw [h2] at hupd
            exact hupd.symm
          exact absurd hzy hz
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hL, hR] at h
    exact h.symm
  have hindep : ∀ x y x' y' : PosVec m₀,
      (∀ p ∈ J.activePos, y p = x p) → (∀ p ∈ J.activePos, y' p = x' p) →
      (∀ p ∉ J.activePos, x' p = x p ∧ y' p = y p) → M y' x' = M y x := by
    intro x y x' y' hxy hxy' hoff
    -- Induct on the finset of active positions where x' differs from x
    let S : Finset (Fin 26) := J.activePos.filter (fun p ↦ x' p ≠ x p)
    suffices ∀ (T : Finset (Fin 26)), T ⊆ J.activePos →
        ∀ a b : PosVec m₀, (∀ p ∈ J.activePos, b p = a p) →
        (∀ p ∉ T, a p = x p ∧ b p = y p) → M b a = M y x from
      this J.activePos (Finset.Subset.refl _) x' y' hxy' hoff
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ a b _ h
      have ha : a = x := funext fun p ↦ (h p (Finset.notMem_empty p)).1
      have hb : b = y := funext fun p ↦ (h p (Finset.notMem_empty p)).2
      rw [ha, hb]
    | @insert q s hqs ih =>
      intro hsub a b hab h
      have hq : q ∈ J.activePos := hsub (Finset.mem_insert_self q s)
      have hs : s ⊆ J.activePos := Finset.Subset.trans (Finset.subset_insert q s) hsub
      let a' := Function.update a q (x q)
      let b' := Function.update b q (y q)
      have hab' : ∀ p ∈ J.activePos, b' p = a' p := by
        intro p hp
        by_cases hpq : p = q
        · subst hpq; simp [a', b', hxy p hp]
        · simp [a', b', Function.update_of_ne hpq, hab p hp]
      have h' : ∀ p ∉ s, a' p = x p ∧ b' p = y p := by
        intro p hps
        by_cases hpq : p = q
        · subst hpq; simp [a', b']
        · have hpns : p ∉ insert q s := by simp [hpq, hps]
          simp [a', b', Function.update_of_ne hpq, (h p hpns).1, (h p hpns).2]
      have hstep : M b a = M b' a' := by
        have hba := hindep_step a' b' hab' q hq (a q)
        have ha_eq : Function.update a' q (a q) = a := by
          simp [a', Function.update_idem, Function.update_eq_self]
        have hb_eq : Function.update b' q (a q) = b := by
          rw [← hab q hq]; simp [b', Function.update_idem, Function.update_eq_self]
        rw [ha_eq, hb_eq] at hba
        exact hba
      rw [hstep, ih hs a' b' hab' h']
  -- Now prove commutation of opStep k J and ofUniformPosMat M
  funext i l x z
  rw [CommonOp.mul_ofUniformPosMat_right, CommonOp.ofUniformPosMat_mul_left]
  by_cases hi : i = J.src
  · subst hi
    by_cases hl : l = J.tgt
    · subst hl
      by_cases hx0 : ∀ p ∈ J.activePos, x p = ⟨0, m₀_pos⟩
      · let yL : PosVec m₀ := fun p ↦ if p ∈ J.activePos then ⟨0, m₀_pos⟩ else z p
        let yR : PosVec m₀ := fun p ↦ if p ∈ J.activePos then z p else x p
        rw [Finset.sum_eq_single yL, Finset.sum_eq_single yR]
        · have hyL_cond : (∀ p ∈ J.activePos, yL p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J.activePos, z p = yL p) :=
            ⟨fun p hp ↦ by simp [yL, hp], fun p hp ↦ by simp [yL, hp]⟩
          have hyR_cond : (∀ p ∈ J.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J.activePos, yR p = x p) :=
            ⟨hx0, fun p hp ↦ by simp [yR, hp]⟩
          have hword : posToWord J z = posToWord J yR := by
            funext r
            have hp1 : slotPos1 ⟨J.start.val + r.val, by have := J.hbound; omega⟩ ∈ J.activePos := by
              simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos1]
              omega
            have hp2 : slotPos2 ⟨J.start.val + r.val, by have := J.hbound; omega⟩ ∈ J.activePos := by
              simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos2]
              omega
            simp [posToWord, yR, hp1, hp2]
          have hM_eq : M yL x = M z yR := by
            apply hindep yR z x yL
            · intro p hp; simp [yR, hp]
            · intro p hp; simp [yL, hp, hx0 p hp]
            · intro p hp; simp [yL, yR, hp]
          have hL1 : opStep k J J.src J.tgt yL z = PathPoly.ofPath (J.wordPath (posToWord J z)) := by
            unfold opStep; simp only [↓reduceDIte]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyL_cond h)]
          have hR1 : opStep k J J.src J.tgt x yR = PathPoly.ofPath (J.wordPath (posToWord J yR)) := by
            unfold opStep; simp only [↓reduceDIte]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyR_cond h)]
          rw [hL1, hR1, hword, hM_eq]
        · intro y _ hy
          by_cases hcond : (∀ p ∈ J.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J.activePos, y p = x p)
          · by_cases hMy : M z y = 0
            · simp [hMy]
            · exfalso; apply hy
              funext p
              by_cases hp : p ∈ J.activePos
              · simp [yR, hp, (hdiag y z hMy p hp).symm]
              · simp [yR, hp, hcond.2 p hp]
          · simp [opStep, hcond]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          by_cases hcond : (∀ p ∈ J.activePos, y p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J.activePos, z p = y p)
          · exfalso; apply hy
            funext p
            by_cases hp : p ∈ J.activePos
            · simp [yL, hp, hcond.1 p hp]
            · simp [yL, hp, (hcond.2 p hp).symm]
          · simp [opStep, hcond]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- x is not 0 on J.activePos: both sides are 0!
        have hR : (∑ y : PosVec m₀, M z y • opStep k J J.src J.tgt x y) = 0 := by
          apply Finset.sum_eq_zero; intro y _
          simp [opStep, hx0]
        have hL : (∑ y : PosVec m₀, M y x • opStep k J J.src J.tgt y z) = 0 := by
          apply Finset.sum_eq_zero; intro y _
          by_cases hMy : M y x = 0
          · simp [hMy]
          · have hy0 : ¬ (∀ p ∈ J.activePos, y p = ⟨0, m₀_pos⟩) := by
              intro h; apply hx0; intro p hp
              rw [← hdiag x y hMy p hp]; exact h p hp
            simp [opStep, hy0]
        rw [hL, hR]
    · simp [opStep, hl]
  · simp [opStep, hi]

lemma wordPathAux_comp_split_heq {m : ℕ} (s l₁ l₂ : ℕ) (h : s + (l₁ + l₂) ≤ 12)
    (w : Fin (l₁ + l₂) → Tag m) :
    HEq
      (CPath.comp
        (StepInterval.wordPathAux (s + l₁) l₂ (by omega) (fun i ↦ w ⟨l₁ + i.val, by omega⟩))
        (StepInterval.wordPathAux s l₁ (by omega) (fun i ↦ w ⟨i.val, by omega⟩)))
      (StepInterval.wordPathAux s (l₁ + l₂) h w) := by
  induction l₂ with
  | zero =>
      simp only [StepInterval.wordPathAux, CPath.nil_comp]
      rfl
  | succ l₂' ih =>
      simp only [StepInterval.wordPathAux, CPath.comp]
      have hsub := ih (by omega) (fun i ↦ w ⟨i.val, by omega⟩)
      have hcons : ∀ {u v₁ v₂ : Vertex} {a₁ a₂ : Fin 12} {t₁ t₂ : Tag m}
          {hv₁ : v₁ = .line a₁.castSucc} {hv₂ : v₂ = .line a₂.castSucc}
          {hw₁ : Vertex.line a₁.succ = Vertex.line a₁.succ}
          {hw₂ : Vertex.line a₂.succ = Vertex.line a₂.succ}
          (p : CPath m u v₁) (q : CPath m u v₂),
          a₁ = a₂ → t₁ = t₂ → HEq p q →
          HEq (CPath.cons (CArrow.step a₁ t₁ hv₁ hw₁) p) (CPath.cons (CArrow.step a₂ t₂ hv₂ hw₂) q) := by
        rintro u v₁ v₂ a₁ _ t₁ _ hv₁ hv₂ hw₁ hw₂ p q rfl rfl hpq
        cases hv₁; cases hv₂; cases eq_of_heq hpq; exact HEq.rfl
      apply hcons _ _ (Fin.ext (by simp; omega)) rfl hsub

lemma opStep_split (J : MultiInterval) (c : Fin (J.1.len - 1)) :
    opStep k (splitLater J c) * opStep k (splitEarlier J c) = opStep k J.1 := by
  let J₁ := splitEarlier J c
  let J₂ := splitLater J c
  have hlen : J₁.len + J₂.len = J.1.len := by
    simp only [J₁, J₂, splitEarlier, splitLater]; have := c.isLt; omega
  have hstart : J₂.start.val = J.1.start.val + J₁.len := by
    simp only [J₁, J₂, splitEarlier, splitLater]; omega
  have hmid : J₁.tgt = J₂.src := by
    simp only [StepInterval.tgt, StepInterval.src, J₁, J₂, splitEarlier, splitLater]
    exact congrArg Vertex.line (Fin.ext (by dsimp only; omega))
  have hsrc : J₁.src = J.1.src := rfl
  have htgt : J₂.tgt = J.1.tgt := by
    simp only [StepInterval.tgt, J₂, splitLater]
    congr 1; apply Fin.ext; have := c.isLt; simp; omega
  have hdisj : Disjoint J₁.activePos J₂.activePos := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and,
      J₁, J₂, splitEarlier, splitLater] at hp1 hp2
    omega
  have hunion : J₁.activePos ∪ J₂.activePos = J.1.activePos := by
    ext p
    simp only [Finset.mem_union, StepInterval.activePos, Finset.mem_filter, Finset.mem_univ,
      true_and, J₁, J₂, splitEarlier, splitLater]
    have := c.isLt; omega
  funext i l x z
  rw [CommonOp.mul_apply]
  by_cases hi : i = J.1.src
  · subst hi
    by_cases hl : l = J.1.tgt
    · subst hl
      rw [Finset.sum_eq_single J₁.tgt]
      · by_cases hcond : (∀ p ∈ J.1.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J.1.activePos, z p = x p)
        · let y₀ : PosVec m₀ := fun p ↦ if p ∈ J₂.activePos then ⟨0, m₀_pos⟩ else z p
          rw [Finset.sum_eq_single y₀]
          · have hy₁ : (∀ p ∈ J₁.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J₁.activePos, y₀ p = x p) := by
              refine ⟨fun p hp ↦ hcond.1 p (hunion ▸ Finset.mem_union_left _ hp), fun p hp ↦ ?_⟩
              by_cases hp2 : p ∈ J₂.activePos
              · simp [y₀, hp2, hcond.1 p (hunion ▸ Finset.mem_union_right _ hp2)]
              · have hpJ : p ∉ J.1.activePos := by rw [← hunion]; simp [hp, hp2]
                simp [y₀, hp2, hcond.2 p hpJ]
            have hy₂ : (∀ p ∈ J₂.activePos, y₀ p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J₂.activePos, z p = y₀ p) :=
              ⟨fun p hp ↦ by simp [y₀, hp], fun p hp ↦ by simp [y₀, hp]⟩
            have hop1 : opStep k J₁ J.1.src J₁.tgt x y₀ = PathPoly.ofPath (J₁.wordPath (posToWord J₁ y₀)) := by
              unfold opStep; simp only [hsrc, ↓reduceDIte]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy₁ h)]
            have hop2 : opStep k J₂ J₁.tgt J.1.tgt y₀ z =
                hmid.symm ▸ htgt.symm ▸ PathPoly.ofPath (J₂.wordPath (posToWord J₂ z)) := by
              unfold opStep; simp only [hmid, htgt, ↓reduceDIte]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy₂ h)]
            have hopJ : opStep k J.1 J.1.src J.1.tgt x z = PathPoly.ofPath (J.1.wordPath (posToWord J.1 z)) := by
              unfold opStep; simp only [↓reduceDIte]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
            rw [hop1, hop2, hopJ]
            have hmid_eq : ∀ {v₁ v₂ w₁ w₂ : Vertex} (hv : v₁ = v₂) (hw : w₁ = w₂)
                (p₂ : CPath m₀ v₂ w₂) (p₁ : CPath m₀ J.1.src v₁),
                PathPoly.comp (hv.symm ▸ hw.symm ▸ PathPoly.ofPath (k := k) p₂) (PathPoly.ofPath p₁) =
                  PathPoly.ofPath (CPath.comp (hv.symm ▸ hw.symm ▸ p₂) p₁) := by
              rintro v₁ _ w₁ _ rfl rfl p₂ p₁
              exact PathPoly.ofPath_comp p₂ p₁
            refine (hmid_eq hmid htgt.symm (J₂.wordPath (posToWord J₂ z))
              (J₁.wordPath (posToWord J₁ y₀))).trans ?_
            congr 1
            have hw1 : posToWord J₁ y₀ = fun r ↦ posToWord J.1 z ⟨r.val, by omega⟩ := by
              funext r
              have hp1 : slotPos1 ⟨J.1.start.val + r.val, by have := J.1.hbound; omega⟩ ∉ J₂.activePos :=
                Finset.disjoint_left.mp hdisj (by
                  simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and,
                    slotPos1, J₁, splitEarlier]
                  omega)
              have hp2 : slotPos2 ⟨J.1.start.val + r.val, by have := J.1.hbound; omega⟩ ∉ J₂.activePos :=
                Finset.disjoint_left.mp hdisj (by
                  simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and,
                    slotPos2, J₁, splitEarlier]
                  omega)
              simp only [posToWord, y₀, J₁, splitEarlier, hp1, hp2, ↓reduceIte]
            have hw2 : posToWord J₂ z = fun r ↦ posToWord J.1 z ⟨J₁.len + r.val, by omega⟩ := by
              funext r
              simp only [posToWord, J₁, J₂, splitEarlier, splitLater]
              refine Prod.ext (congrArg z (congrArg slotPos1 (Fin.ext (by simp; omega))))
                (congrArg z (congrArg slotPos2 (Fin.ext (by simp; omega))))
            apply eq_of_heq
            have hcomp_heq : ∀ {u v₁ v₂ w₁ w₂ : Vertex} (hv : v₁ = v₂) (hw : w₁ = w₂)
                (p₂ : CPath m₀ v₂ w₂) (p₁ : CPath m₀ u v₁),
                HEq (CPath.comp (hv.symm ▸ hw.symm ▸ p₂) p₁)
                  (CPath.comp p₂ (hv ▸ p₁)) := by
              rintro u v₁ _ w₁ _ rfl rfl p₂ p₁; exact HEq.rfl
            have hgen : ∀ (s₂ L : ℕ) (hs₂ : s₂ = J.1.start.val + J₁.len) (hL : L = J₁.len + J₂.len)
                (hb₂ : s₂ + J₂.len ≤ 12) (hbL : J.1.start.val + L ≤ 12)
                (w : Fin L → Tag m₀)
                (hv : Vertex.line ⟨J.1.start.val + J₁.len, by omega⟩ = Vertex.line ⟨s₂, by omega⟩)
                (hw : Vertex.line ⟨s₂ + J₂.len, by omega⟩ = Vertex.line ⟨J.1.start.val + L, by omega⟩),
                HEq (CPath.comp
                      (hv.symm ▸ hw.symm ▸ StepInterval.wordPathAux s₂ J₂.len hb₂ (fun r ↦ w ⟨J₁.len + r.val, by omega⟩))
                      (StepInterval.wordPathAux J.1.start.val J₁.len J₁.hbound (fun r ↦ w ⟨r.val, by omega⟩)))
                    (StepInterval.wordPathAux J.1.start.val L hbL w) := by
              rintro s₂ L rfl rfl hb₂ hbL w hv hw
              have hcomp_eq : HEq
                  (CPath.comp
                    (hv.symm ▸ hw.symm ▸ StepInterval.wordPathAux (J.1.start.val + J₁.len) J₂.len hb₂
                      (fun r ↦ w ⟨J₁.len + r.val, by omega⟩))
                    (StepInterval.wordPathAux J.1.start.val J₁.len J₁.hbound (fun r ↦ w ⟨r.val, by omega⟩)))
                  (CPath.comp
                    (StepInterval.wordPathAux (J.1.start.val + J₁.len) J₂.len hb₂
                      (fun r ↦ w ⟨J₁.len + r.val, by omega⟩))
                    (StepInterval.wordPathAux J.1.start.val J₁.len J₁.hbound (fun r ↦ w ⟨r.val, by omega⟩))) :=
                hcomp_heq rfl hw.symm _ _
              exact hcomp_eq.trans (wordPathAux_comp_split_heq J.1.start.val J₁.len J₂.len hbL w)
            rw [hw1, hw2]
            exact hgen J₂.start.val J.1.len hstart hlen.symm J₂.hbound J.1.hbound (posToWord J.1 z) hmid htgt
          · intro y _ hy
            by_cases hc1 : (∀ p ∈ J₁.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J₁.activePos, y p = x p)
            · by_cases hc2 : (∀ p ∈ J₂.activePos, y p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J₂.activePos, z p = y p)
              · exfalso; apply hy
                funext p
                by_cases hp2 : p ∈ J₂.activePos
                · simp [y₀, hp2, hc2.1 p hp2]
                · simp [y₀, hp2, (hc2.2 p hp2).symm]
              · have h0 : opStep k J₂ J₁.tgt J.1.tgt y z = 0 := by unfold opStep; simp [hmid, htgt, hc2]
                rw [h0, PathPoly.zero_comp]
            · have h0 : opStep k J₁ J.1.src J₁.tgt x y = 0 := by unfold opStep; simp [hsrc, hc1]
              rw [h0, PathPoly.comp_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · -- hcond fails: both sides are 0!
          have hopJ : opStep k J.1 J.1.src J.1.tgt x z = 0 := by unfold opStep; simp [hcond]
          rw [hopJ]
          apply Finset.sum_eq_zero; intro y _
          by_cases hc1 : (∀ p ∈ J₁.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J₁.activePos, y p = x p)
          · by_cases hc2 : (∀ p ∈ J₂.activePos, y p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J₂.activePos, z p = y p)
            · exfalso; apply hcond
              refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
              · rw [← hunion, Finset.mem_union] at hp
                rcases hp with hp1 | hp2
                · exact hc1.1 p hp1
                · have hp1 : p ∉ J₁.activePos := Finset.disjoint_right.mp hdisj hp2
                  rw [← hc1.2 p hp1]; exact hc2.1 p hp2
              · have hp1 : p ∉ J₁.activePos := fun h ↦ hp (hunion ▸ Finset.mem_union_left _ h)
                have hp2 : p ∉ J₂.activePos := fun h ↦ hp (hunion ▸ Finset.mem_union_right _ h)
                rw [hc2.2 p hp2, hc1.2 p hp1]
            · have h0 : opStep k J₂ J₁.tgt J.1.tgt y z = 0 := by unfold opStep; simp [hmid, htgt, hc2]
              rw [h0, PathPoly.zero_comp]
          · have h0 : opStep k J₁ J.1.src J₁.tgt x y = 0 := by unfold opStep; simp [hsrc, hc1]
            rw [h0, PathPoly.comp_zero]
      · intro j _ hj
        apply Finset.sum_eq_zero; intro y _
        have h0 : opStep k J₁ J.1.src j x y = 0 := by unfold opStep; simp [hj]
        rw [h0, PathPoly.comp_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hopJ : opStep k J.1 J.1.src l x z = 0 := by unfold opStep; simp [hl]
      rw [hopJ]
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro y _
      have h0 : opStep k J₂ j l y z = 0 := by unfold opStep; simp [htgt, hl]
      rw [h0, PathPoly.zero_comp]
  · have hopJ : opStep k J.1 i l x z = 0 := by unfold opStep; simp [hi]
    rw [hopJ]
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro y _
    have h0 : opStep k J₁ i j x y = 0 := by unfold opStep; simp [hsrc, hi]
    rw [h0, PathPoly.comp_zero]

lemma opStep_end_support (J : StepInterval) :
    CommonOp.ofPosMat (fun i ↦ if J.tgt = i then 1 else 0) * opStep k J *
      CommonOp.ofPosMat (fun i ↦ if J.src = i then 1 else 0) = opStep k J := by
  funext i l x z
  rw [CommonOp.mul_ofPosMat_right]
  simp_rw [CommonOp.ofPosMat_mul_left]
  by_cases hi : i = J.src
  · subst hi
    by_cases hl : l = J.tgt
    · subst hl
      simp only [↓reduceIte, Matrix.one_apply]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, one_smul]
        rw [Finset.sum_eq_single z]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [opStep, hl]
  · simp [opStep, hi]

lemma opStep_mul_projSlot (J : StepInterval) {a : Fin 12} (ha : J.hasSlot a = true) :
    opStep k J * CommonOp.ofUniformPosMat (projSlot m₀_pos a) = opStep k J := by
  have hp1 : slotPos1 a ∈ J.activePos := by
    simp only [StepInterval.hasSlot, decide_eq_true_eq] at ha
    simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos1]; omega
  have hp2 : slotPos2 a ∈ J.activePos := by
    simp only [StepInterval.hasSlot, decide_eq_true_eq] at ha
    simp only [StepInterval.activePos, Finset.mem_filter, Finset.mem_univ, true_and, slotPos2]; omega
  funext i l x z
  rw [CommonOp.mul_ofUniformPosMat_right]
  rw [Finset.sum_eq_single x]
  · by_cases hi : i = J.src
    · subst hi
      by_cases hl : l = J.tgt
      · subst hl
        by_cases hc : (∀ p ∈ J.activePos, x p = ⟨0, m₀_pos⟩) ∧ (∀ p ∉ J.activePos, z p = x p)
        · have hP : projSlot (k := k) m₀_pos a x x = 1 := by
            simp [projSlot, projZeroSet, hc.1 _ hp1, hc.1 _ hp2]
          simp [hP]
        · simp [opStep, hc]
      · simp [opStep, hl]
    · simp [opStep, hi]
  · intro y _ hy
    have hP : projSlot (k := k) m₀_pos a y x = 0 := by
      simp [projSlot, projZeroSet, Matrix.diagonal_apply_ne _ hy]
    simp [hP]
  · intro h; exact absurd (Finset.mem_univ _) h

end CommonOpAlg

end GorensteinSymmetry.Part1
