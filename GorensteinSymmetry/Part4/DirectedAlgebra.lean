module

public import GorensteinSymmetry.Part4.DirectedSimple

/-! # Finite directed dg algebras and their simple modules

A finite directed dg algebra has a finite family of closed degree-zero orthogonal
idempotents summing to one, whose corners vanish against a rank function and whose
diagonal corners are the scalars. Each vertex gives a character to the ground field
and a one-dimensional simple module. Every finite-dimensional dg module lies in any
triangulated subcategory containing the simples of its support. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k]

/-- A finite directed structure on a dg algebra. -/
structure DirectedStructure (C : DifferentialGradedAlgebra.{u, u} k) where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  rank : ι → ℕ
  e : ι → C.A
  e_mem : ∀ v, e v ∈ C.grading 0
  d_e : ∀ v, C.d (e v) = 0
  e_mul_self : ∀ v, e v * e v = e v
  e_mul_ne : ∀ v w, v ≠ w → e v * e w = 0
  sum_e : ∑ v, e v = 1
  e_ne_zero : ∀ v, e v ≠ 0
  corner : ∀ v w (x : C.A), e v * x * e w ≠ 0 → v = w ∨ rank v < rank w
  diag : ∀ v (x : C.A), ∃ c : k, e v * x * e v = c • e v
  findim : FiniteDimensional k C.A

attribute [instance] DirectedStructure.fintype DirectedStructure.decEq

namespace DirectedStructure

variable {C : DifferentialGradedAlgebra.{u, u} k} (D : DirectedStructure C)

lemma exists_dual (v : D.ι) : ∃ φ : Module.Dual k C.A, φ (D.e v) = 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k C.A, φ (D.e v) ≠ 0 := by
    by_contra h
    push Not at h
    exact D.e_ne_zero v ((Module.forall_dual_apply_eq_zero_iff k (D.e v)).mp h)
  exact ⟨(φ (D.e v))⁻¹ • φ, by simp [hφ]⟩

/-- A functional taking the value one on a vertex idempotent. -/
def dualAt (v : D.ι) : Module.Dual k C.A := (D.exists_dual v).choose

lemma dualAt_e (v : D.ι) : D.dualAt v (D.e v) = 1 := (D.exists_dual v).choose_spec

/-- The scalar of the diagonal corner of an element at a vertex. -/
def chiLin (v : D.ι) : C.A →ₗ[k] k :=
  (D.dualAt v).comp ((LinearMap.mulRight k (D.e v)).comp (LinearMap.mulLeft k (D.e v)))

lemma chiLin_apply (v : D.ι) (x : C.A) : D.chiLin v x = D.dualAt v (D.e v * x * D.e v) := rfl

lemma e_mul_mul_e (v : D.ι) (x : C.A) : D.e v * x * D.e v = D.chiLin v x • D.e v := by
  obtain ⟨c, hc⟩ := D.diag v x
  rw [chiLin_apply, hc, map_smul, dualAt_e, smul_eq_mul, mul_one]

lemma smul_e_injective (v : D.ι) : Function.Injective (fun c : k ↦ c • D.e v) :=
  smul_left_injective k (D.e_ne_zero v)

lemma e_mul_e (v w : D.ι) : D.e v * D.e w = if v = w then D.e v else 0 := by
  split_ifs with h
  · subst h; exact D.e_mul_self v
  · exact D.e_mul_ne v w h

lemma chiLin_one (v : D.ι) : D.chiLin v 1 = 1 := by
  apply D.smul_e_injective v
  simp only
  rw [← e_mul_mul_e, mul_one, D.e_mul_self, one_smul]

lemma chiLin_mul (v : D.ι) (x y : C.A) : D.chiLin v (x * y) = D.chiLin v x * D.chiLin v y := by
  apply D.smul_e_injective v
  simp only
  rw [← e_mul_mul_e]
  have hsplit : D.e v * (x * y) * D.e v = ∑ w, (D.e v * x * D.e w) * (D.e w * y * D.e v) := by
    have h1 : x * y = x * (∑ w, D.e w) * y := by rw [D.sum_e, mul_one]
    rw [h1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    calc D.e v * (x * D.e w * y) * D.e v
        = D.e v * x * (D.e w * D.e w) * y * D.e v := by rw [D.e_mul_self]; noncomm_ring
      _ = (D.e v * x * D.e w) * (D.e w * y * D.e v) := by noncomm_ring
  rw [hsplit, Finset.sum_eq_single v]
  · rw [e_mul_mul_e, e_mul_mul_e, smul_mul_smul_comm, D.e_mul_self]
  · intro w _ hw
    by_cases h1 : D.e v * x * D.e w = 0
    · rw [h1, zero_mul]
    by_cases h2 : D.e w * y * D.e v = 0
    · rw [h2, mul_zero]
    exfalso
    rcases D.corner v w x h1 with h | h
    · exact hw h.symm
    rcases D.corner w v y h2 with h' | h'
    · exact hw h'
    omega
  · simp

lemma chiLin_eq_zero_of_mem {v : D.ι} {n : ℤ} (hn : n ≠ 0) {x : C.A} (hx : x ∈ C.grading n) :
    D.chiLin v x = 0 := by
  have h1 : D.e v * x * D.e v ∈ C.grading n := by
    have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (D.e_mem v) hx) (D.e_mem v)
    simpa using this
  have h2 : D.e v * x * D.e v ∈ C.grading 0 := by
    rw [e_mul_mul_e]; exact Submodule.smul_mem _ _ (D.e_mem v)
  have h3 : D.e v * x * D.e v = 0 := by
    have := DirectSum.decompose_of_mem_same C.grading h1
    rw [DirectSum.decompose_of_mem_ne C.grading h2 hn.symm] at this
    exact this.symm
  apply D.smul_e_injective v
  simp only [zero_smul]
  rw [← e_mul_mul_e, h3]

lemma d_e_mul (v : D.ι) (x : C.A) : C.d (D.e v * x) = D.e v * C.d x := by
  induction x using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | homogeneous x =>
    rw [C.leibniz 0 _ _ _ (D.e_mem v) x.2, D.d_e]
    simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

lemma d_mul_e (v : D.ι) (x : C.A) : C.d (x * D.e v) = C.d x * D.e v := by
  induction x using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | homogeneous x =>
    rw [C.leibniz _ 0 _ _ x.2 (D.e_mem v), D.d_e]
    simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

lemma chiLin_d (v : D.ι) (x : C.A) : D.chiLin v (C.d x) = 0 := by
  apply D.smul_e_injective v
  simp only [zero_smul]
  rw [← e_mul_mul_e, ← D.d_e_mul, ← D.d_mul_e, e_mul_mul_e, map_smul, D.d_e, smul_zero]

/-- The character of a vertex, as an algebra homomorphism. -/
def chiAlg (v : D.ι) : C.A →ₐ[k] k where
  toFun := D.chiLin v
  map_one' := D.chiLin_one v
  map_mul' := D.chiLin_mul v
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, D.chiLin_one]
    simp

/-- The character of a vertex, as a dg algebra homomorphism to the ground field. -/
def chi (v : D.ι) : C.Hom (DifferentialGradedAlgebra.degreeZero k k) where
  toAlgebraHom := D.chiAlg v
  map_grading n x hx := by
    by_cases hn : n = 0
    · subst hn
      change _ ∈ DifferentialGradedAlgebra.degreeZeroGrading k k 0
      rw [DifferentialGradedAlgebra.degreeZeroGrading_zero]
      trivial
    · change D.chiLin v x ∈ DifferentialGradedAlgebra.degreeZeroGrading k k n
      rw [D.chiLin_eq_zero_of_mem hn hx]
      exact Submodule.zero_mem _
  map_d x := by
    change D.chiLin v (C.d x) = 0
    exact D.chiLin_d v x

/-- The simple module of a vertex. -/
abbrev simple (v : D.ι) : DifferentialGradedModule.{u, u, u} C :=
  restrictScalars (D.chi v) (regularModule (DifferentialGradedAlgebra.degreeZero k k))

/-! ### Supports and the reduction to simple modules -/

variable {D}

/-- A vertex lies in the support of a module when its idempotent acts nontrivially. -/
def Supp (X : DifferentialGradedModule.{u, u, u} C) (v : D.ι) : Prop :=
  ∃ x : X.M, MulOpposite.op (D.e v) • x ≠ 0

lemma sum_op_e_smul (X : DifferentialGradedModule.{u, u, u} C) (x : X.M) :
    ∑ v, MulOpposite.op (D.e v) • x = x := by
  rw [← Finset.sum_smul, ← Finset.op_sum, D.sum_e, MulOpposite.op_one, one_smul]

lemma op_smul_op_smul (X : DifferentialGradedModule.{u, u, u} C) (a b : C.A) (x : X.M) :
    MulOpposite.op a • MulOpposite.op b • x = MulOpposite.op (b * a) • x := by
  rw [← mul_smul, MulOpposite.op_mul]

/-- On an element fixed by a vertex idempotent of maximal rank in the support, the algebra acts
through the character of that vertex. -/
lemma smul_eq_chi_of_max (X : DifferentialGradedModule.{u, u, u} C) {v : D.ι} {z : X.M}
    (hz : MulOpposite.op (D.e v) • z = z)
    (hmax : ∀ w, D.Supp X w → D.rank w ≤ D.rank v) (c : C.A) :
    MulOpposite.op c • z = D.chiLin v c • z := by
  have h1 : MulOpposite.op c • z = ∑ w, MulOpposite.op (D.e v * c * D.e w) • z := by
    conv_lhs => rw [← hz]
    rw [op_smul_op_smul, ← Finset.sum_smul, ← Finset.op_sum]
    congr 2
    rw [← Finset.mul_sum, D.sum_e, mul_one]
  rw [h1, Finset.sum_eq_single v]
  · rw [e_mul_mul_e, MulOpposite.op_smul, smul_assoc, hz]
  · intro w _ hw
    by_cases h : D.e v * c * D.e w = 0
    · rw [h, MulOpposite.op_zero, zero_smul]
    rcases D.corner v w c h with h' | h'
    · exact absurd h'.symm hw
    have hns : ¬ D.Supp X w := fun hs ↦ by have := hmax w hs; omega
    simp only [Supp, not_exists, not_not] at hns
    rw [← op_smul_op_smul, hns]
  · simp

/-- A nonzero module has a nonzero homogeneous cycle on which the algebra acts through the
character of a vertex of its support. -/
lemma exists_simple_cycle (X : DifferentialGradedModule.{u, u, u} C) (hX : Nontrivial X.M) :
    ∃ (v : D.ι) (n : ℤ) (z : X.M), D.Supp X v ∧ z ≠ 0 ∧ z ∈ X.grading n ∧ X.d z = 0 ∧
      ∀ c : C.A, MulOpposite.op c • z = D.chiLin v c • z := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : X.M)
  have hsupp : (Finset.univ.filter (fun w ↦ D.Supp X w)).Nonempty := by
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ w, MulOpposite.op (D.e w) • x ≠ 0 by rw [sum_op_e_smul]; exact hx)
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hw⟩⟩
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image _ D.rank hsupp
  have hvS : D.Supp X v := (Finset.mem_filter.mp hv).2
  have hmax : ∀ w, D.Supp X w → D.rank w ≤ D.rank v :=
    fun w hw ↦ hvmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
  obtain ⟨x₀, hx₀⟩ := hvS
  set y₀ := MulOpposite.op (D.e v) • x₀ with hy₀
  have hy₀fix : MulOpposite.op (D.e v) • y₀ = y₀ := by
    rw [hy₀, op_smul_op_smul, D.e_mul_self]
  let act : X.M →ₗ[k] X.M :=
    { toFun := fun y ↦ MulOpposite.op (D.e v) • y
      map_add' := fun a b ↦ smul_add _ a b
      map_smul' := fun c a ↦ smul_comm _ c a }
  have hact : ∀ i (y : X.M), y ∈ X.grading i → act y ∈ X.grading i := fun i y hy ↦ by
    have := X.smul_mem i 0 y (D.e v) hy (D.e_mem v)
    rw [add_zero] at this
    exact this
  obtain ⟨n, hn⟩ : ∃ n, (DirectSum.decompose X.grading y₀ n : X.M) ≠ 0 := by
    by_contra h
    push Not at h
    apply hx₀
    have : DirectSum.decompose X.grading y₀ = 0 := DFinsupp.ext fun n ↦ Subtype.ext (h n)
    have h2 := congrArg (DirectSum.decompose X.grading).symm this
    simpa using h2
  set y := (DirectSum.decompose X.grading y₀ n : X.M) with hy
  have hyn : y ∈ X.grading n := (DirectSum.decompose X.grading y₀ n).2
  have hyfix : MulOpposite.op (D.e v) • y = y := by
    have := (DirectSum.coe_decompose_apply_map X.grading X.grading act hact y₀ n)
    change act y = y
    rw [hy, ← this]
    change (DirectSum.decompose X.grading (MulOpposite.op (D.e v) • y₀) n : X.M) = _
    rw [hy₀fix]
  by_cases hdy : X.d y = 0
  · exact ⟨v, n, y, ⟨x₀, hx₀⟩, hn, hyn, hdy, smul_eq_chi_of_max X hyfix hmax⟩
  · refine ⟨v, n + 1, X.d y, ⟨x₀, hx₀⟩, hdy, X.d_mem n y hyn,
      LinearMap.congr_fun X.d_comp_d y, smul_eq_chi_of_max X ?_ hmax⟩
    have hl := X.leibniz n 0 y (D.e v) hyn (D.e_mem v)
    rw [D.d_e, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hyfix] at hl
    exact hl.symm

/-- The map from a shifted simple module onto the line spanned by a simple cycle. -/
def simpleLineHom (X : DifferentialGradedModule.{u, u, u} C) (v : D.ι) (n : ℤ) (z : X.M)
    (hzn : z ∈ X.grading n) (hdz : X.d z = 0)
    (hz : ∀ c : C.A, MulOpposite.op c • z = D.chiLin v c • z) :
    shift (D.simple v) (-n) ⟶ X where
  toFun := LinearMap.toSpanSingleton k X.M z
  map_smul t a := by
    change ((show k from t) * D.chiLin v a) • z = MulOpposite.op a • ((show k from t) • z)
    rw [smul_comm, hz, smul_smul, mul_comm]
  map_grading m t ht := by
    change (show k from t) ∈ DifferentialGradedAlgebra.degreeZeroGrading k k (m + -n) at ht
    by_cases hm : m + -n = 0
    · have : m = n := by omega
      subst this
      exact Submodule.smul_mem _ _ hzn
    · rw [DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k k hm] at ht
      rw [(Submodule.mem_bot k).mp ht]
      simp
  map_d := by
    apply LinearMap.ext
    intro t
    change LinearMap.toSpanSingleton k X.M z ((-n).negOnePow • (0 : k →ₗ[k] k) t) =
      X.d ((show k from t) • z)
    simp [hdz]

lemma simpleLineHom_injective (X : DifferentialGradedModule.{u, u, u} C) (v : D.ι) (n : ℤ)
    (z : X.M) (hz0 : z ≠ 0) (hzn : z ∈ X.grading n) (hdz : X.d z = 0)
    (hz : ∀ c : C.A, MulOpposite.op c • z = D.chiLin v c • z) :
    Function.Injective (simpleLineHom X v n z hzn hdz hz).toFun := by
  intro t t' h
  change (show k from t) • z = (show k from t') • z at h
  exact smul_left_injective k hz0 h

/-- The derived image of a shifted module is the shift of the derived image. -/
def toDerivedShiftIso (M : DifferentialGradedModule.{u, u, u} C) (m : ℤ) :
    (toDerivedCategory' C).obj (shift M m) ≅ ((toDerivedCategory' C).obj M)⟦m⟧ :=
  (quasiIsomorphisms' C).Q.mapIso (quotientShiftIso M m) ≪≫
    ((quasiIsomorphisms' C).Q.commShiftIso m).app _

lemma isZero_toDerived_of_subsingleton (X : DifferentialGradedModule.{u, u, u} C)
    (h : Subsingleton X.M) : IsZero ((toDerivedCategory' C).obj X) := by
  apply Functor.map_isZero
  rw [IsZero.iff_id_eq_zero]
  exact Hom.ext (LinearMap.ext fun x ↦ Subsingleton.elim _ _)

/-- **Finite-dimensional modules lie in the triangulated closure of the simples of their
support.** -/
theorem prop_of_finiteDimensional (P : ObjectProperty (derivedCategory' C)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (T : D.ι → Prop)
    (hT : ∀ v, T v → P ((toDerivedCategory' C).obj (D.simple v)))
    (X : DifferentialGradedModule.{u, u, u} C) [FiniteDimensional k X.M]
    (hX : ∀ v, D.Supp X v → T v) : P ((toDerivedCategory' C).obj X) := by
  induction hd : Module.finrank k X.M using Nat.strong_induction_on generalizing X with
  | _ d ih =>
  by_cases htriv : Subsingleton X.M
  · exact P.prop_of_isZero (isZero_toDerived_of_subsingleton X htriv)
  rw [not_subsingleton_iff_nontrivial] at htriv
  obtain ⟨v, n, z, hv, hz0, hzn, hdz, hz⟩ := D.exists_simple_cycle X htriv
  let g := simpleLineHom X v n z hzn hdz hz
  let Q := g.cokernelObj
  let p : Submodule k X.M := (g.range).restrictScalars k
  let eQ : (X.M ⧸ p) ≃ₗ[k] Q.M := Submodule.Quotient.restrictScalarsEquiv k g.range
  have hQfin : FiniteDimensional k Q.M := Module.Finite.equiv eQ
  have hQrank : Module.finrank k Q.M < d := by
    rw [← hd, ← eQ.finrank_eq]
    have hzp : z ∈ p := ⟨(show (shift (D.simple v) (-n)).M from (1 : k)), by
        change (1 : k) • z = z; rw [one_smul]⟩
    have hpos : 0 < Module.finrank k p :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z, hzp⟩, fun h ↦ hz0 (congrArg Subtype.val h)⟩
    have := Submodule.finrank_quotient_add_finrank p
    omega
  have hQ : P ((toDerivedCategory' C).obj Q) := by
    refine ih _ hQrank Q (fun w hw ↦ hX w ?_) rfl
    obtain ⟨q, hq⟩ := hw
    induction q using Submodule.Quotient.induction_on with
    | _ y =>
      refine ⟨y, fun hy ↦ hq ?_⟩
      change MulOpposite.op (D.e w) • Submodule.Quotient.mk y = (0 : X.M ⧸ g.range)
      rw [← Submodule.Quotient.mk_smul, hy, Submodule.Quotient.mk_zero]
  have hS : P ((toDerivedCategory' C).obj (shift (D.simple v) (-n))) :=
    P.prop_of_iso (toDerivedShiftIso _ _).symm (P.le_shift (-n) _ (hT v (hX v hv)))
  refine prop_mid_of_ses P g g.cokernelπ
    (simpleLineHom_injective X v n z hz0 hzn hdz hz) ?_ ?_ hS hQ
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨y, rfl⟩
  · intro y
    change Submodule.Quotient.mk y = (0 : X.M ⧸ g.range) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    rfl

/-! ### Fixed submodules of idempotent endomorphisms -/

section Fix

variable {M : DifferentialGradedModule.{u, u, u} C} (f : M ⟶ M)

/-- The submodule fixed by an endomorphism. -/
abbrev fixObj : DifferentialGradedModule.{u, u, u} C := (𝟙 M - f).kernelObj

lemma mem_fix_iff (x : M.M) : x ∈ (𝟙 M - f).ker ↔ f.toFun x = x := by
  rw [Hom.mem_ker, Hom.hom_sub_toFun, LinearMap.sub_apply, sub_eq_zero, eq_comm]
  rfl

variable {f}

/-- The retraction onto the fixed submodule of an idempotent endomorphism. -/
def fixRetr (hf : f ≫ f = f) : M ⟶ fixObj f where
  toFun := LinearMap.codRestrict (((𝟙 M - f).ker).restrictScalars k) f.toFun (fun x ↦ by
    change f.toFun x ∈ (𝟙 M - f).ker
    rw [mem_fix_iff]
    exact congrArg (fun φ : M ⟶ M ↦ φ.toFun x) hf)
  map_smul x a := Subtype.ext (f.map_smul x a)
  map_grading n x hx := f.map_grading n x hx
  map_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun f.map_d x)

lemma fix_retract (hf : f ≫ f = f) : (𝟙 M - f).kernelι ≫ fixRetr hf = 𝟙 _ := by
  apply Hom.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (mem_fix_iff f x.1).mp x.2

lemma prop_fix (hf : f ≫ f = f) (P : ObjectProperty (derivedCategory' C))
    [P.IsStableUnderRetracts] (hM : P ((toDerivedCategory' C).obj M)) :
    P ((toDerivedCategory' C).obj (fixObj f)) :=
  P.prop_of_retract
    { i := (toDerivedCategory' C).map (𝟙 M - f).kernelι
      r := (toDerivedCategory' C).map (fixRetr hf)
      retract := by rw [← Functor.map_comp, fix_retract]; exact CategoryTheory.Functor.map_id _ _ } hM

end Fix

/-! ### Simples from projectives -/

variable (D)

/-- Left multiplication by a vertex idempotent on the regular module. -/
def leftE (v : D.ι) : regularModule C ⟶ regularModule C where
  toFun := LinearMap.mulLeft k (D.e v)
  map_smul x a := by
    change D.e v * (x * a) = D.e v * x * a
    rw [mul_assoc]
  map_grading n x hx := by
    have := SetLike.mul_mem_graded (D.e_mem v) hx
    simpa using this
  map_d := LinearMap.ext fun x ↦ (D.d_e_mul v x).symm

lemma leftE_idem (v : D.ι) : D.leftE v ≫ D.leftE v = D.leftE v :=
  Hom.ext (LinearMap.ext fun x ↦ by
    change D.e v * (D.e v * x) = D.e v * x
    rw [← mul_assoc, D.e_mul_self])

/-- The vertex projective `e_v C`. -/
abbrev proj (v : D.ι) : DifferentialGradedModule.{u, u, u} C := fixObj (D.leftE v)

lemma mem_proj_iff (v : D.ι) (x : C.A) : x ∈ (𝟙 _ - D.leftE v).ker ↔ D.e v * x = x :=
  mem_fix_iff (D.leftE v) x

/-- The projection of the vertex projective onto the simple. -/
def projToSimple (v : D.ι) : D.proj v ⟶ D.simple v where
  toFun := (D.chiLin v).comp ((((𝟙 _ - D.leftE v).ker).restrictScalars k).subtype)
  map_smul x a := by
    change D.chiLin v (x.1 * a) = D.chiLin v x.1 * D.chiLin v a
    exact D.chiLin_mul v _ _
  map_grading n x hx := by
    have := (D.chi v).map_grading n x.1 hx
    exact this
  map_d := LinearMap.ext fun x ↦ by
    change D.chiLin v (C.d x.1) = (D.simple v).d (D.chiLin v x.1)
    rw [D.chiLin_d]; rfl

lemma projToSimple_surjective (v : D.ι) : Function.Surjective (D.projToSimple v).toFun := by
  intro t
  refine ⟨⟨(show k from t) • D.e v, ?_⟩, ?_⟩
  · rw [mem_proj_iff, mul_smul_comm, D.e_mul_self]
  · change D.chiLin v ((show k from t) • D.e v) = t
    rw [map_smul, ← mul_one (D.chiLin v (D.e v)), ← D.chiLin_one v]
    have : D.chiLin v (D.e v) = 1 := by
      apply D.smul_e_injective v
      simp only [one_smul]
      rw [← e_mul_mul_e, D.e_mul_self, D.e_mul_self]
    rw [this, D.chiLin_one]; simp

/-- **Simple modules lie in every thick subcategory containing the regular module.** -/
theorem prop_simple_of_regular (P : ObjectProperty (derivedCategory' C)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]
    (hreg : P ((toDerivedCategory' C).obj (regularModule C))) (v : D.ι) :
    P ((toDerivedCategory' C).obj (D.simple v)) := by
  classical
  let N := Finset.univ.sup D.rank
  have hN : ∀ w, D.rank w ≤ N := fun w ↦ Finset.le_sup (Finset.mem_univ w)
  suffices h : ∀ m, ∀ w, N - D.rank w = m → P ((toDerivedCategory' C).obj (D.simple w)) from
    h _ v rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hw
  let π := D.projToSimple w
  let K := π.kernelObj
  have hKfin : FiniteDimensional k K.M := by
    have := D.findim
    exact Module.Finite.of_injective
      (((((𝟙 _ - D.leftE w).ker).restrictScalars k).subtype).comp
        (((π.ker).restrictScalars k).subtype))
      (fun x y h ↦ Subtype.ext (Subtype.ext h))
  have hK : P ((toDerivedCategory' C).obj K) := by
    refine D.prop_of_finiteDimensional P (fun u ↦ D.rank w < D.rank u) (fun u hu ↦ ?_) K ?_
    · exact ih (N - D.rank u) (by have := hN u; omega) u rfl
    · rintro u ⟨x, hx⟩
      have hx1 : D.e w * x.1.1 = x.1.1 := (mem_proj_iff D w _).mp x.1.2
      have hx2 : D.chiLin w x.1.1 = 0 := x.2
      have hne : x.1.1 * D.e u ≠ 0 := fun h ↦ hx (Subtype.ext (Subtype.ext h))
      rw [← hx1] at hne
      rcases D.corner w u x.1.1 hne with h | h
      · subst h
        rw [e_mul_mul_e, hx2, zero_smul] at hne
        exact absurd rfl hne
      · exact h
  have hProj : P ((toDerivedCategory' C).obj (D.proj w)) := prop_fix (D.leftE_idem w) P hreg
  refine prop_right_of_ses P π.kernelι π (fun x y h ↦ Subtype.ext h)
    (D.projToSimple_surjective w) (fun y ↦ ?_) hK hProj
  exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩

/-! ### Simples from the dual bimodule -/

open Part5 in
/-- Right multiplication by a vertex idempotent, a map of left modules. -/
def rightE (v : D.ι) :
    DifferentialGraded.LeftModule.regular C ⟶ DifferentialGraded.LeftModule.regular C where
  toFun := LinearMap.mulRight k (D.e v)
  map_smul a x := mul_assoc a x (D.e v)
  map_grading n x hx := by
    have := SetLike.mul_mem_graded hx (D.e_mem v)
    simpa using this
  map_d := LinearMap.ext fun x ↦ (D.d_mul_e v x).symm

/-- The dual of the regular left module, the dual bimodule as a right module. -/
abbrev dualMod (C : DifferentialGradedAlgebra.{u, u} k) : DifferentialGradedModule.{u, u, u} C :=
  (Part5.dualBimodule k C).rightModule

/-- The idempotent on the dual induced by right multiplication by a vertex idempotent. -/
def dualE (v : D.ι) : dualMod C ⟶ dualMod C := Part5.DualPairing.kDualLeftMap (D.rightE v)

lemma dualFun_dualE (v : D.ι) (φ : (dualMod C).M) (x : C.A) :
    Part5.KDual.dualFun ((D.dualE v).toFun φ) x = Part5.KDual.dualFun φ (x * D.e v) := rfl

lemma dualE_idem (v : D.ι) : D.dualE v ≫ D.dualE v = D.dualE v :=
  Hom.ext (LinearMap.ext fun φ ↦ Part5.KDual.dualFun_injective (LinearMap.ext fun x ↦ by
    change Part5.KDual.dualFun φ (x * D.e v * D.e v) = Part5.KDual.dualFun φ (x * D.e v)
    rw [mul_assoc, D.e_mul_self]))

/-- The vertex injective. -/
abbrev inj (v : D.ι) : DifferentialGradedModule.{u, u, u} C := fixObj (D.dualE v)

lemma mem_inj_iff (v : D.ι) (φ : (dualMod C).M) :
    φ ∈ (𝟙 _ - D.dualE v).ker ↔ ∀ x, Part5.KDual.dualFun φ (x * D.e v) =
      Part5.KDual.dualFun φ x := by
  rw [mem_fix_iff (D.dualE v)]
  constructor
  · intro h x
    rw [← dualFun_dualE, h]
  · intro h
    exact Part5.KDual.dualFun_injective (LinearMap.ext fun x ↦ by rw [dualFun_dualE, h])

lemma chiLin_mem_dualCarrier (v : D.ι) :
    D.chiLin v ∈ Part5.KDual.dualCarrier (DifferentialGraded.LeftModule.regular C) := by
  refine Submodule.mem_iSup_of_mem 0 ?_
  intro m hm x hx
  exact D.chiLin_eq_zero_of_mem (by simpa using hm) hx

/-- The character of a vertex as an element of the dual. -/
def chiDual (v : D.ι) : (dualMod C).M := Part5.KDual.dualOf (D.chiLin v) (D.chiLin_mem_dualCarrier v)

lemma chiLin_e (v : D.ι) : D.chiLin v (D.e v) = 1 := by
  apply D.smul_e_injective v
  simp only [one_smul]
  rw [← e_mul_mul_e, D.e_mul_self, D.e_mul_self]

/-- Read an element of a simple module as a scalar. -/
abbrev sval {v : D.ι} (t : (D.simple v).M) : k := t

lemma chiLin_mul_e (v : D.ι) (x : C.A) : D.chiLin v (x * D.e v) = D.chiLin v x := by
  rw [D.chiLin_mul, D.chiLin_e, mul_one]

lemma smul_chiDual_mem (v : D.ι) (t : k) : t • D.chiDual v ∈ (𝟙 _ - D.dualE v).ker := by
  rw [mem_inj_iff]
  intro x
  change t • D.chiLin v (x * D.e v) = t • D.chiLin v x
  rw [chiLin_mul_e]

/-- The inclusion of the simple module into the vertex injective. -/
def socle (v : D.ι) : D.simple v ⟶ D.inj v where
  toFun := LinearMap.codRestrict ((((𝟙 _ - D.dualE v).ker)).restrictScalars k)
    (LinearMap.toSpanSingleton k (dualMod C).M (D.chiDual v))
    (by intro t; exact D.smul_chiDual_mem v t)
  map_smul t a := by
    apply Subtype.ext
    apply Part5.KDual.dualFun_injective
    apply LinearMap.ext
    intro y
    change (D.sval t * D.chiLin v a) * D.chiLin v y =
      D.sval t * D.chiLin v (a * y)
    rw [D.chiLin_mul, mul_assoc]
  map_grading m t ht := by
    change Part5.KDual.dualFun (D.sval t • D.chiDual v) ∈
      Part5.KDual.dualPiece (DifferentialGraded.LeftModule.regular C) m
    change D.sval t ∈ DifferentialGradedAlgebra.degreeZeroGrading k k m at ht
    by_cases hm : m = 0
    · subst hm
      refine Submodule.smul_mem _ _ ?_
      intro m' hm' x hx
      exact D.chiLin_eq_zero_of_mem (by simpa using hm') hx
    · rw [DifferentialGradedAlgebra.degreeZeroGrading_eq_bot k k hm] at ht
      rw [(Submodule.mem_bot k).mp ht, zero_smul]
      exact Submodule.zero_mem _
  map_d := by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    apply Part5.KDual.dualFun_injective
    apply LinearMap.ext
    intro y
    change D.sval ((D.simple v).d t) * D.chiLin v y =
      Part5.KDual.dualFun ((dualMod C).d (D.sval t • D.chiDual v)) y
    rw [show D.sval ((D.simple v).d t) = 0 from rfl, zero_mul]
    change (0 : k) = D.sval t * D.chiLin v (C.d (DirectSum.parity C.grading y))
    rw [D.chiLin_d, mul_zero]

lemma socle_injective (v : D.ι) : Function.Injective (D.socle v).toFun := by
  intro t t' h
  have h1 := congrArg (fun x : (D.inj v).M ↦ Part5.KDual.dualFun x.1 (D.e v)) h
  change D.sval t * D.chiLin v (D.e v) = D.sval t' * D.chiLin v (D.e v) at h1
  rw [D.chiLin_e, mul_one, mul_one] at h1
  exact h1

/-- Elements of the cokernel of the socle are killed by the idempotents of rank at least that of
the vertex. -/
lemma op_e_smul_mem_range (v w : D.ι) (hw : ¬ D.rank w < D.rank v) (φ : (D.inj v).M) :
    MulOpposite.op (D.e w) • φ ∈ (D.socle v).range := by
  have hfix := (mem_inj_iff D v φ.1).mp φ.2
  by_cases hwv : w = v
  · subst hwv
    refine ⟨Part5.KDual.dualFun φ.1 (D.e w), ?_⟩
    apply Subtype.ext
    apply Part5.KDual.dualFun_injective
    apply LinearMap.ext
    intro y
    change Part5.KDual.dualFun φ.1 (D.e w) * D.chiLin w y = Part5.KDual.dualFun φ.1 (D.e w * y)
    rw [← hfix (D.e w * y), e_mul_mul_e, map_smul, smul_eq_mul, mul_comm]
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    apply Part5.KDual.dualFun_injective
    apply LinearMap.ext
    intro y
    change (show k from (0 : k)) * D.chiLin v y = Part5.KDual.dualFun φ.1 (D.e w * y)
    rw [← hfix (D.e w * y)]
    have : D.e w * y * D.e v = 0 := by
      by_contra h
      rcases D.corner w v y h with h' | h'
      · exact hwv h'
      · exact hw h'
    rw [this, map_zero, zero_mul]

/-- **Simple modules lie in every thick subcategory containing the dual bimodule.** -/
theorem prop_simple_of_dual (P : ObjectProperty (derivedCategory' C)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]
    (hdual : P ((toDerivedCategory' C).obj (dualMod C))) (v : D.ι) :
    P ((toDerivedCategory' C).obj (D.simple v)) := by
  classical
  suffices h : ∀ m, ∀ w, D.rank w = m → P ((toDerivedCategory' C).obj (D.simple w)) from
    h _ v rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hw
  let σ := D.socle w
  let Q := σ.cokernelObj
  have hdualfin : FiniteDimensional k (dualMod C).M := by
    have := D.findim
    let ι : (dualMod C).M →ₗ[k] Module.Dual k C.A :=
      { toFun := Part5.KDual.dualFun
        map_add' := Part5.KDual.dualFun_add
        map_smul' := Part5.KDual.dualFun_smul }
    exact Module.Finite.of_injective ι Part5.KDual.dualFun_injective
  have hinjfin : FiniteDimensional k (D.inj w).M :=
    Module.Finite.of_injective ((((𝟙 _ - D.dualE w).ker).restrictScalars k).subtype)
      (fun x y h ↦ Subtype.ext h)
  have hQfin : FiniteDimensional k Q.M :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv k σ.range)
  have hQ : P ((toDerivedCategory' C).obj Q) := by
    refine D.prop_of_finiteDimensional P (fun u ↦ D.rank u < D.rank w) (fun u hu ↦ ?_) Q ?_
    · exact ih _ (hw ▸ hu) u rfl
    · rintro u ⟨q, hq⟩
      by_contra hu
      apply hq
      induction q using Submodule.Quotient.induction_on with
      | _ φ =>
        change MulOpposite.op (D.e u) • Submodule.Quotient.mk φ = (0 : (D.inj w).M ⧸ σ.range)
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact D.op_e_smul_mem_range w u hu φ
  have hInj : P ((toDerivedCategory' C).obj (D.inj w)) := prop_fix (D.dualE_idem w) P hdual
  refine prop_left_of_ses P σ σ.cokernelπ (D.socle_injective w) ?_ ?_ hInj hQ
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨y, rfl⟩
  · intro y
    change Submodule.Quotient.mk y = (0 : (D.inj w).M ⧸ σ.range) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    rfl

end DirectedStructure

end GorensteinSymmetry.Part4
