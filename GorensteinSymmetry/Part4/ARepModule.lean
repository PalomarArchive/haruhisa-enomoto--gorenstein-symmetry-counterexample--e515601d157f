module

public import GorensteinSymmetry.Part4.CohomologyRep
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-! # Modules over `H⁰` from representations

A family of linear maps indexed by the generators of a graded quiver makes `Π v, X v` a right
module over the free path algebra (`rightAct`). For an `A`-representation `X` the relation
symbols act by zero and the displayed relations hold, so `Π v, X v` becomes a right module over
the ordinary quotient `RelationH0 k` (`arepModule`). Its representation is isomorphic to `X`
(`arepModuleIso`). -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

open Part23 Part1

universe u

variable {k : Type u} [Field k]

/-! ### The free path algebra acting on a family of vector spaces -/

section PathAct

variable {Q : FreeGradedQuiver} (X : Q.V → Type u) [∀ v, AddCommGroup (X v)] [∀ v, Module k (X v)]
  (act : ∀ g : Q.G, X (Q.src g) →ₗ[k] X (Q.tgt g))

/-- A graded path acts by composing the generator maps in traversal order. -/
def pathAct : ∀ {u w : Q.V}, GPath Q u w → (X u →ₗ[k] X w)
  | _, _, .nil _ => LinearMap.id
  | _, _, .cons g p => (pathAct p).comp (act g)

lemma pathAct_append {u v w : Q.V} (p : GPath Q u v) (q : GPath Q v w) :
    pathAct X act (p.append q) = (pathAct X act q).comp (pathAct X act p) := by
  induction p with
  | nil => rfl
  | cons g p ih => simp only [GPath.append, pathAct, ih, LinearMap.comp_assoc]

/-- A path word acts on `Π v, X v` through its endpoints. -/
def wordAct (w : PathWord Q) : Module.End k (∀ v, X v) :=
  (LinearMap.single k X w.tgt).comp ((pathAct X act w.path).comp (LinearMap.proj w.src))

/-- The free path algebra acts on the right of `Π v, X v`. -/
def rightAct : PathAlg k Q →ₗ[k] Module.End k (∀ v, X v) := PathAlg.liftWord (wordAct X act)

lemma rightAct_ofWord (w : PathWord Q) : rightAct X act (PathAlg.ofWord w) = wordAct X act w :=
  PathAlg.liftWord_ofWord _ _

lemma rightAct_ofPath {u w : Q.V} (p : GPath Q u w) :
    rightAct X act (PathAlg.ofPath p) =
      (LinearMap.single k X w).comp ((pathAct X act p).comp (LinearMap.proj u)) :=
  rightAct_ofWord X act _

lemma rightAct_ofWord_mul (w₁ w₂ : PathWord Q) :
    rightAct X act (PathAlg.ofWord w₁ * PathAlg.ofWord w₂) =
      (wordAct X act w₂).comp (wordAct X act w₁) := by
  classical
  obtain ⟨u, v, p⟩ := w₁
  obtain ⟨v', w, q⟩ := w₂
  by_cases h : v = v'
  · subst h
    rw [show PathAlg.ofWord (k := k) ⟨u, v, p⟩ = PathAlg.ofPath p from rfl,
      show PathAlg.ofWord (k := k) ⟨v, w, q⟩ = PathAlg.ofPath q from rfl,
      PathAlg.ofPath_mul_ofPath, rightAct_ofPath, pathAct_append]
    refine LinearMap.ext fun x ↦ ?_
    simp [wordAct]
  · rw [PathAlg.ofWord_mul_ofWord_of_ne h, map_zero]
    refine LinearMap.ext fun x ↦ ?_
    simp [wordAct, Ne.symm h]

lemma rightAct_mul (x y : PathAlg k Q) :
    rightAct X act (x * y) = (rightAct X act y).comp (rightAct X act x) := by
  induction x using PathAlg.induction_linear with
  | h0 => rw [zero_mul, map_zero, LinearMap.comp_zero]
  | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, LinearMap.comp_add]
  | hsingle w₁ c =>
    induction y using PathAlg.induction_linear with
    | h0 => rw [mul_zero, map_zero, LinearMap.zero_comp]
    | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, LinearMap.add_comp]
    | hsingle w₂ c' =>
      rw [PathAlg.single_eq_smul_ofWord, PathAlg.single_eq_smul_ofWord, smul_mul_smul_comm,
        map_smul, map_smul, map_smul, rightAct_ofWord_mul, rightAct_ofWord, rightAct_ofWord,
        LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]

lemma rightAct_one : rightAct X act (1 : PathAlg k Q) = LinearMap.id := by
  classical
  rw [← PathAlg.sum_e, map_sum]
  refine LinearMap.ext fun x ↦ funext fun v ↦ ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, LinearMap.id_apply, Finset.sum_eq_single v]
  · rw [show PathAlg.e (k := k) v = PathAlg.ofPath (GPath.nil v) from rfl, rightAct_ofPath]
    simp [pathAct]
  · intro w _ hw
    rw [show PathAlg.e (k := k) w = PathAlg.ofPath (GPath.nil w) from rfl, rightAct_ofPath]
    simp [pathAct, Ne.symm hw]
  · simp

end PathAct

/-! ### The module of an `A`-representation -/

section ARepModule

variable (X : ARep k)

/-- Arrows act through the representation and relation symbols act by zero. -/
def genAct : ∀ g : relationGradedQuiver.G,
    X.X (relationGradedQuiver.src g) →ₗ[k] X.X (relationGradedQuiver.tgt g)
  | .inl ⟨_, _, a⟩ => X.arrowMap a
  | .inr _ => 0

lemma pathAct_ordinary {v w : Vertex} (p : CPath m₀ v w) :
    pathAct (Q := relationGradedQuiver) X.X (genAct X) (relationOrdinaryPath p) = X.evalPath p := by
  induction p with
  | nil => simp only [relationOrdinaryPath, pathAct, CRep.evalPath]
  | cons a p ih =>
    rw [relationOrdinaryPath, pathAct_append, ih]
    simp only [GPath.single, pathAct, genAct, CRep.evalPath, LinearMap.id_comp]

lemma rightAct_ordinaryPoly {v w : Vertex} (P : PathPoly k m₀ v w) :
    rightAct (Q := relationGradedQuiver) X.X (genAct X) (relationOrdinaryPoly k P) =
      (LinearMap.single k X.X w).comp ((X.evalPoly P).comp (LinearMap.proj v)) := by
  induction P using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, CRep.evalPoly_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  | add P P' hP hP' =>
    rw [map_add, map_add, hP, hP', CRep.evalPoly_add, LinearMap.add_comp, LinearMap.comp_add]
  | single p c =>
    have hc : (Finsupp.single p c : PathPoly k m₀ v w) = c • PathPoly.ofPath p := by
      simp [PathPoly.ofPath, Finsupp.smul_single]
    rw [relationOrdinaryPoly_single, map_smul, rightAct_ofPath, pathAct_ordinary, hc,
      CRep.evalPoly_smul, CRep.evalPoly_ofPath, LinearMap.smul_comp, LinearMap.comp_smul]

/-- The degree-zero part of the relation algebra acts on the right of `Π v, X v`. -/
def degZeroAct : degZeroSubalgebra (relationDGA k).toDGA →+* (Module.End k (∀ v, X.X v))ᵐᵒᵖ where
  toFun x := MulOpposite.op (rightAct (Q := relationGradedQuiver) X.X (genAct X) x.1)
  map_one' := by
    change MulOpposite.op (rightAct (Q := relationGradedQuiver) X.X (genAct X)
      (1 : PathAlg k relationGradedQuiver)) = 1
    rw [rightAct_one]
    rfl
  map_mul' x y := congrArg MulOpposite.op (rightAct_mul (Q := relationGradedQuiver) X.X (genAct X)
    (x.1 : PathAlg k relationGradedQuiver) y.1)
  map_zero' := congrArg MulOpposite.op (map_zero (rightAct (Q := relationGradedQuiver) X.X (genAct X)))
  map_add' x y := congrArg MulOpposite.op (map_add (rightAct (Q := relationGradedQuiver) X.X (genAct X))
    (x.1 : PathAlg k relationGradedQuiver) y.1)

lemma degZeroAct_relation (r : ARel) :
    degZeroAct X (relationDegreeZeroPoly k (aRelPoly k r)) = 0 := by
  change MulOpposite.op (rightAct (Q := relationGradedQuiver) X.X (genAct X)
    (relationOrdinaryPoly k (aRelPoly k r))) = 0
  rw [rightAct_ordinaryPoly]
  have h : X.evalPoly (aRelPoly k r) = 0 := by
    cases r with
    | inl r => exact X.struct_rel r
    | inr t => exact X.test_rel t
  rw [h, LinearMap.zero_comp, LinearMap.comp_zero, MulOpposite.op_zero]

/-- `RelationH0 k` acts on the right of `Π v, X v`. -/
def h0RepHom : RelationH0 k →+* (Module.End k (∀ v, X.X v))ᵐᵒᵖ :=
  RingCon.lift _ (degZeroAct X) fun x y hxy ↦ by
    rw [RingCon.ker_apply]
    rw [TwoSidedIdeal.rel_iff, degZeroBoundaries_eq_displayedRelationIdeal] at hxy
    have h := (TwoSidedIdeal.span_le.2 (by
      rintro _ ⟨r, rfl⟩
      exact (TwoSidedIdeal.mem_ker _).2 (degZeroAct_relation X r)) :
        displayedRelationIdeal k ≤ TwoSidedIdeal.ker (degZeroAct X)) hxy
    rwa [TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero] at h

lemma h0RepHom_mk (x : degZeroSubalgebra (relationDGA k).toDGA) :
    h0RepHom X (H0Alg.mkAlgHom _ _ x) = degZeroAct X x := rfl

lemma h0RepHom_relationH0Poly {v w : Vertex} (P : PathPoly k m₀ v w) :
    h0RepHom X (relationH0Poly k P) = MulOpposite.op
      ((LinearMap.single k X.X w).comp ((X.evalPoly P).comp (LinearMap.proj v))) := by
  change degZeroAct X (relationDegreeZeroPoly k P) = _
  exact congrArg MulOpposite.op (rightAct_ordinaryPoly X P)

lemma h0RepHom_smul (c : k) (a : RelationH0 k) : h0RepHom X (c • a) = c • h0RepHom X a := by
  obtain ⟨x, rfl⟩ := H0Alg.mkAlgHom_surjective _ _ a
  rw [← map_smul, h0RepHom_mk, h0RepHom_mk]
  exact congrArg MulOpposite.op (map_smul (rightAct (Q := relationGradedQuiver) X.X (genAct X)) c
    (x.1 : PathAlg k relationGradedQuiver))

/-- The right `RelationH0 k`-module structure on `Π v, X v`. -/
def arepRingHom : (RelationH0 k)ᵐᵒᵖ →+* Module.End k (∀ v, X.X v) where
  toFun a := (h0RepHom X a.unop).unop
  map_one' := by rw [MulOpposite.unop_one, map_one, MulOpposite.unop_one]
  map_mul' a b := by rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
  map_zero' := by rw [MulOpposite.unop_zero, map_zero, MulOpposite.unop_zero]
  map_add' a b := by rw [MulOpposite.unop_add, map_add, MulOpposite.unop_add]

/-- **The `RelationH0 k`-module of an `A`-representation.** -/
abbrev arepModule : Module (RelationH0 k)ᵐᵒᵖ (∀ v, X.X v) := Module.compHom _ (arepRingHom X)

lemma arepModule_smul (a : RelationH0 k) (x : ∀ v, X.X v) :
    (letI := arepModule X; MulOpposite.op a • x) = (h0RepHom X a).unop x := rfl

lemma arepModule_smul_relationH0Poly {v w : Vertex} (P : PathPoly k m₀ v w) (x : ∀ v, X.X v) :
    (letI := arepModule X; MulOpposite.op (relationH0Poly k P) • x) =
      Pi.single w (X.evalPoly P (x v)) := by
  rw [arepModule_smul, h0RepHom_relationH0Poly]
  rfl

lemma arepTower : letI := arepModule X; IsScalarTower k (RelationH0 k)ᵐᵒᵖ (∀ v, X.X v) :=
  letI := arepModule X
  ⟨fun c a x ↦ by
    change (h0RepHom X (c • a.unop)).unop x = c • (h0RepHom X a.unop).unop x
    rw [h0RepHom_smul]
    rfl⟩

lemma arepComm : letI := arepModule X; SMulCommClass (RelationH0 k)ᵐᵒᵖ k (∀ v, X.X v) :=
  letI := arepModule X
  ⟨fun a c x ↦ map_smul (h0RepHom X a.unop).unop c x⟩

lemma arepModule_smul_vertex (v : Vertex) (x : ∀ v, X.X v) :
    (letI := arepModule X; MulOpposite.op (relationVertex k v) • x) = Pi.single v (x v) := by
  rw [relationVertex, arepModule_smul_relationH0Poly, CRep.evalPoly_one, LinearMap.id_apply]

/-- **The representation of the module of `X` is `X`.** -/
def arepModuleIso :
    letI := arepModule X
    have := arepTower X
    have := arepComm X
    ARepIso (relationModuleARep k (∀ v, X.X v)) X :=
  letI := arepModule X
  have := arepTower X
  have := arepComm X
  { equiv := fun v ↦
      { toFun := fun y ↦ y.1 v
        invFun := fun z ↦ ⟨Pi.single v z, (mem_relationVertexSpace k _ v _).2 (by
          rw [arepModule_smul_vertex, Pi.single_eq_same])⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun y ↦ Subtype.ext (by
          have h := (mem_relationVertexSpace k _ v y.1).1 y.2
          rw [arepModule_smul_vertex] at h
          exact h)
        right_inv := fun z ↦ Pi.single_eq_same v z }
    comm := fun {v w} α ↦ LinearMap.ext fun y ↦ by
      change (MulOpposite.op (relationH0Poly k (PathPoly.ofArrow α)) • y.1) w = X.arrowMap α (y.1 v)
      rw [arepModule_smul_relationH0Poly, Pi.single_eq_same, CRep.evalPoly_ofArrow] }

end ARepModule

end GorensteinSymmetry.Part4
