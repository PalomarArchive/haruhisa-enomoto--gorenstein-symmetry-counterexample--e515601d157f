module

public import GorensteinSymmetry.Part23.RelationRepresentations
public import GorensteinSymmetry.Part23.ConnectiveReduction
public import GorensteinSymmetry.Part23.RelationRegularRepresentations
public import GorensteinSymmetry.Part4.ThreeTermCompletion

/-! # Cohomology of a dg module as a module over `H⁰`

Let `π : L ⟶ A₀` exhibit `A₀` as the degree-zero cohomology of a connective dg algebra `L`.
Then each cohomology group `H^q(M)` of a right dg `L`-module is a right `A₀`-module: a class
`[m]` times `a` is `[m t]` for any degree-zero lift `t` of `a`. For `A₀ = RelationH0 k` this
gives an `ARep` (`cohARep`). -/

@[expose] public noncomputable section

open DifferentialGradedModule DifferentialGradedAlgebra

namespace GorensteinSymmetry.Part4

open Part23

universe u

variable {k : Type u} [Field k]

section Action

variable {L : DifferentialGradedAlgebra.{u, u} k} (M : DifferentialGradedModule.{u, u, u} L)
  (q : ℤ)

/-- The degree-`q` cohomology `H^q(M)`. -/
abbrev Hq : Type u := M.gradedCocycles q ⧸ M.gradedCoboundaries q

/-- The class of a cocycle. -/
abbrev Hq.mk (x : M.M) (hx : x ∈ M.grading q) (hd : M.d x = 0) : Hq M q :=
  Submodule.Quotient.mk ⟨⟨x, hx⟩, Subtype.ext hd⟩

lemma Hq.mk_eq_zero_iff (x : M.M) (hx : x ∈ M.grading q) (hd : M.d x = 0) :
    Hq.mk M q x hx hd = 0 ↔ ∃ y ∈ M.grading (q - 1), M.d y = x := by
  rw [Submodule.Quotient.mk_eq_zero, mem_gradedCoboundaries]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, hy⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hy⟩, hyx⟩⟩

lemma Hq.mk_eq_iff (x x' : M.M) (hx : x ∈ M.grading q) (hd : M.d x = 0)
    (hx' : x' ∈ M.grading q) (hd' : M.d x' = 0) :
    Hq.mk M q x hx hd = Hq.mk M q x' hx' hd' ↔ ∃ y ∈ M.grading (q - 1), M.d y = x - x' := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub]
  exact Hq.mk_eq_zero_iff M q (x - x') (sub_mem hx hx') (by rw [map_sub, hd, hd', sub_zero])

lemma Hq.mk_congr {x x' : M.M} (h : x = x') {hx hd hx' hd'} :
    Hq.mk M q x hx hd = Hq.mk M q x' hx' hd' := by
  subst h; rfl

lemma Hq.induction {P : Hq M q → Prop}
    (h : ∀ x hx hd, P (Hq.mk M q x hx hd)) (c : Hq M q) : P c := by
  induction c using Submodule.Quotient.induction_on with
  | H c => exact h c.1.1 c.1.2 (congrArg Subtype.val c.2)

variable {M q}

lemma smul_cocycle {t : L.A} (ht : t ∈ L.grading 0) (hdt : L.d t = 0) {x : M.M}
    (hx : x ∈ M.grading q) (hd : M.d x = 0) :
    MulOpposite.op t • x ∈ M.grading q ∧ M.d (MulOpposite.op t • x) = 0 := by
  refine ⟨by simpa using M.smul_mem q 0 x t hx ht, ?_⟩
  rw [M.leibniz q 0 x t hx ht, hd, hdt, MulOpposite.op_zero, zero_smul, smul_zero, smul_zero,
    add_zero]

variable (M q) in
/-- The action of a degree-zero cycle `t` on `H^q(M)`. -/
def cohAct (t : L.A) (ht : t ∈ L.grading 0) (hdt : L.d t = 0) : Hq M q →ₗ[k] Hq M q :=
  Submodule.liftQ (M.gradedCoboundaries q)
    { toFun := fun c ↦ Hq.mk M q _ (smul_cocycle ht hdt c.1.2 (congrArg Subtype.val c.2)).1
        (smul_cocycle ht hdt c.1.2 (congrArg Subtype.val c.2)).2
      map_add' := fun c₁ c₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (Subtype.ext (smul_add _ _ _)))
      map_smul' := fun r c ↦ by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext (Subtype.ext (smul_comm _ _ _))) }
    (fun c hc ↦ by
      rw [mem_gradedCoboundaries] at hc
      obtain ⟨b, hb⟩ := hc
      rw [LinearMap.mem_ker]
      refine (Hq.mk_eq_zero_iff M q _ _
        (smul_cocycle ht hdt c.1.2 (congrArg Subtype.val c.2)).2).2 ⟨MulOpposite.op t • b.1, by simpa using M.smul_mem (q - 1) 0 b.1 t b.2 ht, ?_⟩
      rw [M.leibniz (q - 1) 0 b.1 t b.2 ht, hdt, MulOpposite.op_zero, zero_smul, smul_zero,
        add_zero, hb])

lemma cohAct_mk (t : L.A) (ht hdt) (x : M.M) (hx hd) :
    cohAct M q t ht hdt (Hq.mk M q x hx hd) =
      Hq.mk M q (MulOpposite.op t • x) (smul_cocycle ht hdt hx hd).1
        (smul_cocycle ht hdt hx hd).2 := Submodule.liftQ_apply _ _ _

lemma cohAct_eq_of_sub {t t' : L.A} (ht hdt ht' hdt') {s : L.A} (hs : s ∈ L.grading (-1))
    (hst : L.d s = t - t') : cohAct M q t ht hdt = cohAct M q t' ht' hdt' := by
  refine LinearMap.ext fun c ↦ ?_
  induction c using Hq.induction with
  | h x hx hd =>
    rw [cohAct_mk, cohAct_mk, Hq.mk_eq_iff]
    refine ⟨(q.negOnePow : ℤ) • MulOpposite.op s • x, ?_, ?_⟩
    · have := M.smul_mem q (-1) x s hx hs
      rw [← sub_eq_add_neg] at this
      exact Submodule.smul_of_tower_mem _ _ this
    · rw [map_zsmul, M.leibniz q (-1) x s hx hs, hd, smul_zero, zero_add, smul_smul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, hst, MulOpposite.op_sub,
        sub_smul]

lemma cohAct_mul {t t' : L.A} (ht hdt ht' hdt') (htt' htt'') :
    cohAct M q (t * t') htt' htt'' = (cohAct M q t' ht' hdt').comp (cohAct M q t ht hdt) := by
  refine LinearMap.ext fun c ↦ ?_
  induction c using Hq.induction with
  | h x hx hd =>
    rw [LinearMap.comp_apply, cohAct_mk, cohAct_mk, cohAct_mk]
    exact Hq.mk_congr M q (by rw [MulOpposite.op_mul, mul_smul])

lemma cohAct_one (h₁ h₂) : cohAct M q (1 : L.A) h₁ h₂ = LinearMap.id := by
  refine LinearMap.ext fun c ↦ ?_
  induction c using Hq.induction with
  | h x hx hd => rw [cohAct_mk, LinearMap.id_apply]; exact Hq.mk_congr M q (one_smul _ _)

lemma cohAct_add {t t' : L.A} (ht hdt ht' hdt') (h₁ h₂) :
    cohAct M q (t + t') h₁ h₂ = cohAct M q t ht hdt + cohAct M q t' ht' hdt' := by
  refine LinearMap.ext fun c ↦ ?_
  induction c using Hq.induction with
  | h x hx hd =>
    rw [LinearMap.add_apply, cohAct_mk, cohAct_mk, cohAct_mk, ← Submodule.Quotient.mk_add]
    exact congrArg _ (Subtype.ext (Subtype.ext (by
      change MulOpposite.op (t + t') • x = MulOpposite.op t • x + MulOpposite.op t' • x
      rw [MulOpposite.op_add, add_smul])))

lemma cohAct_smul (c : k) {t : L.A} (ht hdt) (h₁ h₂) :
    cohAct M q (c • t) h₁ h₂ = c • cohAct M q t ht hdt := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using Hq.induction with
  | h x hx hd =>
    rw [LinearMap.smul_apply, cohAct_mk, cohAct_mk, ← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext (Subtype.ext (by
      change MulOpposite.op (c • t) • x = c • MulOpposite.op t • x
      rw [MulOpposite.op_smul, smul_assoc])))

lemma cohAct_zero (h₁ h₂) : cohAct M q (0 : L.A) h₁ h₂ = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using Hq.induction with
  | h x hx hd =>
    rw [LinearMap.zero_apply, cohAct_mk, Hq.mk_eq_zero_iff]
    exact ⟨0, zero_mem _, by rw [map_zero, MulOpposite.op_zero, zero_smul]⟩

section Map

variable {M' : DifferentialGradedModule.{u, u, u} L} (φ : M.M →ₗ[k] M'.M)
  (hφ : ∀ n, ∀ x ∈ M.grading n, φ x ∈ M'.grading n) (hφd : ∀ x, φ (M.d x) = M'.d (φ x))

variable (M q) in
include φ hφ hφd in
/-- The map on `H^q` induced by a degree-preserving chain map. -/
def Hq.map : Hq M q →ₗ[k] Hq M' q :=
  Submodule.liftQ (M.gradedCoboundaries q)
    { toFun := fun c ↦ Hq.mk M' q (φ c.1.1) (hφ q _ c.1.2)
        (by rw [← hφd, show M.d c.1.1 = 0 from congrArg Subtype.val c.2, map_zero])
      map_add' := fun c₁ c₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (Subtype.ext (map_add φ _ _)))
      map_smul' := fun r c ↦ by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext (Subtype.ext (map_smul φ _ _))) }
    (fun c hc ↦ by
      rw [mem_gradedCoboundaries] at hc
      obtain ⟨b, hb⟩ := hc
      rw [LinearMap.mem_ker]
      exact (Hq.mk_eq_zero_iff M' q _ _
        (by rw [← hφd, show M.d c.1.1 = 0 from congrArg Subtype.val c.2, map_zero])).2
          ⟨φ b.1, hφ _ _ b.2, by rw [← hφd, hb]⟩)

lemma Hq.map_mk (x : M.M) (hx hd) :
    Hq.map M q φ hφ hφd (Hq.mk M q x hx hd) =
      Hq.mk M' q (φ x) (hφ q x hx) (by rw [← hφd, hd, map_zero]) :=
  Submodule.liftQ_apply _ _ _

lemma cohAct_map {t : L.A} (ht hdt) (hφt : ∀ x, φ (MulOpposite.op t • x) = MulOpposite.op t • φ x)
    (c : Hq M q) :
    Hq.map M q φ hφ hφd (cohAct M q t ht hdt c) = cohAct M' q t ht hdt (Hq.map M q φ hφ hφd c) := by
  induction c using Hq.induction with
  | h x hx hd =>
    rw [cohAct_mk, Hq.map_mk, Hq.map_mk, cohAct_mk]
    exact Hq.mk_congr M' q (hφt x)

end Map

end Action

section Module

variable {L : DifferentialGradedAlgebra.{u, u} k} (hL : IsConnective L)
  {A₀ : Type u} [Ring A₀] [Algebra k A₀] {π : L.Hom (degreeZero k A₀)} (hπ : IsH0Quotient π)
  (M : DifferentialGradedModule.{u, u, u} L) (q : ℤ)

include hL in
lemma d_eq_zero_of_mem_zero {t : L.A} (ht : t ∈ L.grading 0) : L.d t = 0 :=
  hL.eq_zero_of_pos (by norm_num : (0 : ℤ) < 0 + 1) (L.d_mem 0 t ht)

/-- A degree-zero lift of an element of `A₀`. -/
def h0Lift (a : A₀) : L.A := Classical.choose (hπ.surj_zero a)

lemma h0Lift_mem (a : A₀) : h0Lift hπ a ∈ L.grading 0 :=
  (Classical.choose_spec (hπ.surj_zero a)).1

lemma π_h0Lift (a : A₀) : π.toAlgebraHom (h0Lift hπ a) = a :=
  (Classical.choose_spec (hπ.surj_zero a)).2

include hπ in
/-- Two degree-zero cycles with the same image in `A₀` act equally on `H^q(M)`. -/
lemma cohAct_eq_of_π {t t' : L.A} (ht hdt ht' hdt')
    (h : π.toAlgebraHom t = π.toAlgebraHom t') :
    cohAct M q t ht hdt = cohAct M q t' ht' hdt' := by
  obtain ⟨s, hs, hst⟩ := hπ.ker_zero (t - t') (sub_mem ht ht') (by rw [map_sub, h, sub_self])
  exact cohAct_eq_of_sub _ _ _ _ hs hst

/-- The action of `a : A₀` on `H^q(M)`. -/
def h0Act (a : A₀) : Hq M q →ₗ[k] Hq M q :=
  cohAct M q (h0Lift hπ a) (h0Lift_mem hπ a) (d_eq_zero_of_mem_zero hL (h0Lift_mem hπ a))

lemma h0Act_eq (a : A₀) {t : L.A} (ht : t ∈ L.grading 0) (h : π.toAlgebraHom t = a) :
    h0Act hL hπ M q a = cohAct M q t ht (d_eq_zero_of_mem_zero hL ht) :=
  cohAct_eq_of_π hπ M q _ _ _ _ (by rw [π_h0Lift, h])

/-- `A₀ᵐᵒᵖ` acts on `H^q(M)`. -/
def h0RingHom : A₀ᵐᵒᵖ →+* Module.End k (Hq M q) where
  toFun a := h0Act hL hπ M q a.unop
  map_one' := by
    rw [MulOpposite.unop_one, h0Act_eq hL hπ M q 1 (SetLike.one_mem_graded L.grading) (map_one _), cohAct_one]
    rfl
  map_mul' a b := by
    have hm := SetLike.mul_mem_graded (h0Lift_mem hπ b.unop) (h0Lift_mem hπ a.unop)
    rw [zero_add] at hm
    rw [MulOpposite.unop_mul, h0Act_eq hL hπ M q _ hm (by rw [map_mul, π_h0Lift, π_h0Lift]),
      cohAct_mul (h0Lift_mem hπ b.unop) (d_eq_zero_of_mem_zero hL (h0Lift_mem hπ b.unop))
        (h0Lift_mem hπ a.unop) (d_eq_zero_of_mem_zero hL (h0Lift_mem hπ a.unop))]
    rfl
  map_zero' := by
    rw [MulOpposite.unop_zero, h0Act_eq hL hπ M q 0 (zero_mem _) (map_zero _), cohAct_zero]
  map_add' a b := by
    rw [MulOpposite.unop_add, h0Act_eq hL hπ M q _ (add_mem (h0Lift_mem hπ a.unop)
      (h0Lift_mem hπ b.unop)) (by rw [map_add, π_h0Lift, π_h0Lift]),
      cohAct_add (h0Lift_mem hπ a.unop) (d_eq_zero_of_mem_zero hL (h0Lift_mem hπ a.unop))
        (h0Lift_mem hπ b.unop) (d_eq_zero_of_mem_zero hL (h0Lift_mem hπ b.unop))]
    rfl

lemma h0Act_map {M' : DifferentialGradedModule.{u, u, u} L} (φ : M.M →ₗ[k] M'.M) (hφ hφd)
    (hφt : ∀ t ∈ L.grading 0, ∀ x, φ (MulOpposite.op t • x) = MulOpposite.op t • φ x)
    (a : A₀) (c : Hq M q) :
    Hq.map M q φ hφ hφd (h0Act hL hπ M q a c) = h0Act hL hπ M' q a (Hq.map M q φ hφ hφd c) :=
  cohAct_map φ hφ hφd _ _ (hφt _ (h0Lift_mem hπ a)) c

/-- The right `A₀`-module `H^q(M)`. -/
abbrev hqModule : Module A₀ᵐᵒᵖ (Hq M q) := Module.compHom (Hq M q) (h0RingHom hL hπ M q)

lemma hqModule_smul (a : A₀ᵐᵒᵖ) (c : Hq M q) :
    (letI := hqModule hL hπ M q; a • c) = h0Act hL hπ M q a.unop c := rfl

lemma hqTower : letI := hqModule hL hπ M q; IsScalarTower k A₀ᵐᵒᵖ (Hq M q) :=
  letI := hqModule hL hπ M q
  ⟨fun c a x ↦ by
    rw [hqModule_smul, hqModule_smul, MulOpposite.unop_smul,
      h0Act_eq hL hπ M q _ (Submodule.smul_mem _ c (h0Lift_mem hπ a.unop))
        (by rw [map_smul, π_h0Lift]),
      cohAct_smul c (h0Lift_mem hπ a.unop) (d_eq_zero_of_mem_zero hL (h0Lift_mem hπ a.unop))]
    rfl⟩

lemma hqComm : letI := hqModule hL hπ M q; SMulCommClass A₀ᵐᵒᵖ k (Hq M q) :=
  letI := hqModule hL hπ M q
  ⟨fun a c x ↦ by rw [hqModule_smul, hqModule_smul, map_smul]⟩

end Module


/-! ### `K`-linear maps as elements of `H⁰` -/

section KElem

open Part1

/-- The path polynomial of a `K`-linear map. -/
def kPoly {u w : Vertex} (f : KLinMap k m₀ u w) : PathPoly k m₀ u w :=
  if h : level u < level w then
    ∑ e : KUnit m₀ u w, KLinMap.coeff f e • PathPoly.ofArrow (CArrow.kUnit h e)
  else 0

lemma evalPoly_kPoly (X : A'Rep k) {u w : Vertex} (f : KLinMap k m₀ u w) :
    X.toCRep.evalPoly (kPoly f) = KLinMap.eval X.toKRep f := by
  unfold kPoly KLinMap.eval
  split_ifs with h
  · rw [CRep.evalPoly_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [CRep.evalPoly_smul, CRep.evalPoly_ofArrow]
    rfl
  · exact CRep.evalPoly_zero _

variable (k) in
/-- The element of `H⁰ = RelationH0 k` of a `K`-linear map. -/
def kElem {u w : Vertex} (f : KLinMap k m₀ u w) : RelationH0 k := relationH0Poly k (kPoly f)

@[simp]
lemma relationVertex_mul_kElem {u w : Vertex} (f : KLinMap k m₀ u w) :
    relationVertex k u * kElem k f = kElem k f := relationVertex_mul_path k _

@[simp]
lemma kElem_mul_relationVertex {u w : Vertex} (f : KLinMap k m₀ u w) :
    kElem k f * relationVertex k w = kElem k f := relationPath_mul_vertex k _

section Module

variable (Y : Type u) [AddCommGroup Y] [Module k Y] [Module (RelationH0 k)ᵐᵒᵖ Y]
  [SMulCommClass (RelationH0 k)ᵐᵒᵖ k Y] [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y]

/-- **`K`-linear maps act on a module through `kElem`.** -/
lemma eval_relationModuleARep {u w : Vertex} (f : KLinMap k m₀ u w)
    (y : (relationModuleARep k Y).X u) :
    (KLinMap.eval (relationModuleARep k Y).toKRep f y).1 = MulOpposite.op (kElem k f) • y.1 := by
  rw [← evalPoly_kPoly]
  change ((relationModuleCRep k Y).evalPoly (kPoly f) y).1 = _
  rw [relationModuleCRep_evalPoly]
  rfl

end Module

/-- The composite of the two maps of a test vanishes in `H⁰`. -/
lemma sum_kElem_mul_eq_zero (T : ThreeTermKTest k m₀) (a : T.I₀) (c : T.I₂) :
    ∑ b, kElem k (T.f₁ a b) * kElem k (T.f₂ b c) = 0 := by
  classical
  let X := relationRegularRep k
  have hv : relationVertex k (T.v₀ a) ∈ relationVertexSpace k (RelationH0 k) (T.v₀ a) := by
    rw [mem_relationVertexSpace]
    exact relationVertex_sq k _
  let x₀ : X.toKRep.X (T.v₀ a) := ⟨relationVertex k (T.v₀ a), hv⟩
  let x : ∀ a', X.toKRep.X (T.v₀ a') := Pi.single a x₀
  have h := congrFun (LinearMap.congr_fun (T.eval₂_comp_eval₁ X.toKRep) x) c
  change ∑ b, KLinMap.eval X.toKRep (T.f₂ b c)
    (∑ a', KLinMap.eval X.toKRep (T.f₁ a' b) (x a')) = 0 at h
  have h1 : ∀ b, ∑ a', KLinMap.eval X.toKRep (T.f₁ a' b) (x a') =
      KLinMap.eval X.toKRep (T.f₁ a b) x₀ := fun b ↦ by
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by
      rw [show x a' = 0 from Pi.single_eq_of_ne ha' _, map_zero]) (by simp),
      show x a = x₀ from Pi.single_eq_same _ _]
  simp only [h1] at h
  have h2 := congrArg Subtype.val h
  erw [Submodule.coe_sum] at h2
  refine Eq.trans ?_ h2
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have e1 := eval_relationModuleARep (RelationH0 k) (T.f₁ a b) x₀
  have e2 := eval_relationModuleARep (RelationH0 k) (T.f₂ b c)
    (KLinMap.eval X.toKRep (T.f₁ a b) x₀)
  refine Eq.trans ?_ e2.symm
  change _ = (KLinMap.eval X.toKRep (T.f₁ a b) x₀).1 * kElem k (T.f₂ b c)
  rw [show (KLinMap.eval X.toKRep (T.f₁ a b) x₀).1 = _ from e1]
  change _ = (relationVertex k (T.v₀ a) * kElem k (T.f₁ a b)) * kElem k (T.f₂ b c)
  rw [relationVertex_mul_kElem]

section ModuleIso

variable {Y Y' : Type u} [AddCommGroup Y] [Module k Y] [Module (RelationH0 k)ᵐᵒᵖ Y]
  [SMulCommClass (RelationH0 k)ᵐᵒᵖ k Y] [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y]
  [AddCommGroup Y'] [Module k Y'] [Module (RelationH0 k)ᵐᵒᵖ Y']
  [SMulCommClass (RelationH0 k)ᵐᵒᵖ k Y'] [IsScalarTower k (RelationH0 k)ᵐᵒᵖ Y']

/-- An `H⁰`-linear isomorphism of modules gives an isomorphism of `A`-representations. -/
def relationModuleARepIso (e : Y ≃ₗ[k] Y')
    (he : ∀ (a : RelationH0 k) (y : Y), e (MulOpposite.op a • y) = MulOpposite.op a • e y) :
    ARepIso (relationModuleARep k Y) (relationModuleARep k Y') where
  equiv v :=
    { toFun := fun y ↦ ⟨e y.1, (mem_relationVertexSpace k Y' v _).2
        (by rw [← he, (mem_relationVertexSpace k Y v _).1 y.2])⟩
      invFun := fun y ↦ ⟨e.symm y.1, (mem_relationVertexSpace k Y v _).2 (by
        apply e.injective
        rw [he, e.apply_symm_apply, (mem_relationVertexSpace k Y' v _).1 y.2])⟩
      map_add' := fun y y' ↦ Subtype.ext (map_add e y.1 y'.1)
      map_smul' := fun c y ↦ Subtype.ext (map_smul e c y.1)
      left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply _) }
  comm _ := LinearMap.ext fun y ↦ Subtype.ext (he _ y.1)

@[simp]
lemma relationModuleARepIso_apply (e : Y ≃ₗ[k] Y') (he) (v : Vertex)
    (y : (relationModuleARep k Y).X v) : ((relationModuleARepIso e he).equiv v y).1 = e y.1 := rfl

end ModuleIso

end KElem

section ARep

open Part1

variable {L : DifferentialGradedAlgebra.{u, u} k} (hL : IsConnective L)
  {π : L.Hom (degreeZero k (RelationH0 k))} (hπ : IsH0Quotient π)
  (M : DifferentialGradedModule.{u, u, u} L) (q : ℤ)

/-- **The `A`-representation `H^q(M)`.** -/
def cohARep : ARep k :=
  letI := hqModule hL hπ M q
  have := hqTower hL hπ M q
  have := hqComm hL hπ M q
  relationModuleARep k (Hq M q)

variable {hL hπ M q}

/-- An element of a vertex space of `cohARep`. -/
def cohARepMk {v : Vertex} (c : Hq M q) (hc : h0Act hL hπ M q (relationVertex k v) c = c) :
    (cohARep hL hπ M q).X v :=
  ⟨c, by
    let := hqModule hL hπ M q
    have := hqComm hL hπ M q
    exact (mem_relationVertexSpace k (Hq M q) v c).2 hc⟩

@[simp]
lemma cohARepMk_val {v : Vertex} (c : Hq M q) (hc) :
    (cohARepMk (hL := hL) (hπ := hπ) (v := v) c hc).1 = c := rfl

lemma cohARep_fix {v : Vertex} (y : (cohARep hL hπ M q).X v) :
    h0Act hL hπ M q (relationVertex k v) y.1 = y.1 := by
  let := hqModule hL hπ M q
  have := hqComm hL hπ M q
  exact (mem_relationVertexSpace k (Hq M q) v y.1).1 y.2

lemma cohARep_ext {v : Vertex} {y y' : (cohARep hL hπ M q).X v} (h : y.1 = y'.1) : y = y' :=
  Subtype.ext h

lemma cohARep_val_add {v : Vertex} (y y' : (cohARep hL hπ M q).X v) : (y + y').1 = y.1 + y'.1 :=
  rfl

lemma cohARep_val_zero {v : Vertex} : (0 : (cohARep hL hπ M q).X v).1 = 0 := rfl

/-- `K`-linear maps act on `cohARep` through `kElem`. -/
lemma eval_cohARep {u w : Vertex} (f : KLinMap k m₀ u w) (y : (cohARep hL hπ M q).X u) :
    (KLinMap.eval (cohARep hL hπ M q).toKRep f y).1 = h0Act hL hπ M q (kElem k f) y.1 := by
  let := hqModule hL hπ M q
  have := hqTower hL hπ M q
  have := hqComm hL hπ M q
  exact eval_relationModuleARep (Hq M q) f y

variable {M' : DifferentialGradedModule.{u, u, u} L} {q' : ℤ}

/-- An `H⁰`-linear isomorphism of cohomology groups gives an isomorphism of
`A`-representations. -/
def cohARepIso (e : Hq M q ≃ₗ[k] Hq M' q')
    (he : ∀ a c, e (h0Act hL hπ M q a c) = h0Act hL hπ M' q' a (e c)) :
    ARepIso (cohARep hL hπ M q) (cohARep hL hπ M' q') :=
  let := hqModule hL hπ M q
  have := hqTower hL hπ M q
  have := hqComm hL hπ M q
  let := hqModule hL hπ M' q'
  have := hqTower hL hπ M' q'
  have := hqComm hL hπ M' q'
  relationModuleARepIso e fun a y ↦ he a y

end ARep

end GorensteinSymmetry.Part4
