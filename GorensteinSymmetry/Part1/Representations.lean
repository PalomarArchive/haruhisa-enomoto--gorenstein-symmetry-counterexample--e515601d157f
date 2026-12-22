module

public import GorensteinSymmetry.Part1.LineOperatorsCore

/-! # Representations and full faithfulness of matrix substitution -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

/-! #### Representations of `CQuiver m`, `A'`, and `A` -/

/-- A `k`-linear representation of the finite directed quiver `CQuiver m` (in arbitrary dimensions). -/
structure CRep (k : Type u) [Field k] (m : ℕ) where
  X : Vertex → Type u
  [addCommGroup : ∀ v, AddCommGroup (X v)]
  [module : ∀ v, Module k (X v)]
  arrowMap : ∀ {v w : Vertex}, CArrow m v w → (X v →ₗ[k] X w)

attribute [instance] CRep.addCommGroup CRep.module

/-- Convenience conversion between linear maps `MatrixSpace m L u →ₗ[k] MatrixSpace m L' w`
and their coordinate-indexed block matrices `(i, j, α, β) ↦ (L i →ₗ[k] L' j)`. -/
def matrixLinearEquiv {k : Type u} [Field k] {m : ℕ}
    {L L' : Vertex → Type u}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)]
    (u w : Vertex) :
    (MatrixSpace m L u →ₗ[k] MatrixSpace m L' w) ≃ₗ[k]
    (∀ (i j : Vertex), CoordIdx m u i → CoordIdx m w j → (L i →ₗ[k] L' j)) where
  toFun T i j α β :=
    (LinearMap.proj β).comp ((LinearMap.proj j).comp (T.comp (MatrixSpace.single u i α)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun M :=
    { toFun := fun x j β ↦ ∑ i : Vertex, ∑ α : CoordIdx m u i, M i j α β (x i α)
      map_add' := fun x y ↦ by
        funext j β
        simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        funext j β
        simp [map_smul, Finset.smul_sum] }
  left_inv T := by
    apply LinearMap.ext; intro x
    funext j β
    change (∑ i : Vertex, ∑ α : CoordIdx m u i,
      T (MatrixSpace.single (k := k) u i α (x i α)) j β) = T x j β
    conv_rhs => rw [← MatrixSpace.sum_single (k := k) u x]
    simp [map_sum]
  right_inv M := by
    funext i j α β
    apply LinearMap.ext
    intro x
    change (∑ i', ∑ γ, M i' j γ β (MatrixSpace.single (k := k) u i α x i' γ)) = _
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single α]
      · simp
      · intro γ _ hγ
        simp [MatrixSpace.single_apply_eq_ite, Ne.symm hγ]
      · simp
    · intro i' _ hi'
      simp [MatrixSpace.single_apply_ne_label u (Ne.symm hi')]
    · simp

namespace CRep

variable {k : Type u} [Field k] {m : ℕ}

/-- Evaluate a path `CPath m u w` on a representation `R : CRep k m`. -/
def evalPath (R : CRep k m) : ∀ {u w : Vertex}, CPath m u w → (R.X u →ₗ[k] R.X w)
  | _, _, .nil => LinearMap.id
  | _, _, .cons α p => (R.arrowMap α).comp (R.evalPath p)

lemma evalPath_comp (R : CRep k m) {u v w : Vertex} (p₂ : CPath m v w) (p₁ : CPath m u v) :
    R.evalPath (CPath.comp p₂ p₁) = (R.evalPath p₂).comp (R.evalPath p₁) := by
  induction p₂ with
  | nil => simp [evalPath, CPath.nil_comp]
  | cons α p₂' ih => simp [evalPath, CPath.comp, ih, LinearMap.comp_assoc]

/-- Evaluate a path polynomial `PathPoly k m u w` on `R : CRep k m`. -/
noncomputable def evalPoly (R : CRep k m) {u w : Vertex} (P : PathPoly k m u w) :
    R.X u →ₗ[k] R.X w :=
  P.sum fun p c ↦ c • R.evalPath p

@[simp]
lemma evalPoly_zero (R : CRep k m) {u w : Vertex} : R.evalPoly (0 : PathPoly k m u w) = 0 := by
  simp [evalPoly]

@[simp]
lemma evalPoly_one (R : CRep k m) (u : Vertex) : R.evalPoly (PathPoly.one u) = LinearMap.id := by
  simp [evalPoly, PathPoly.one, evalPath]

@[simp]
lemma evalPoly_ofPath (R : CRep k m) {u w : Vertex} (p : CPath m u w) :
    R.evalPoly (PathPoly.ofPath p) = R.evalPath p := by
  simp [evalPoly, PathPoly.ofPath]

@[simp]
lemma evalPoly_ofArrow (R : CRep k m) {u w : Vertex} (α : CArrow m u w) :
    R.evalPoly (PathPoly.ofArrow α) = R.arrowMap α := by
  simp [PathPoly.ofArrow, CPath.single, evalPath]

lemma evalPoly_add (R : CRep k m) {u w : Vertex} (P Q : PathPoly k m u w) :
    R.evalPoly (P + Q) = R.evalPoly P + R.evalPoly Q := by
  unfold evalPoly
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; rw [add_smul]

lemma evalPoly_smul (R : CRep k m) {u w : Vertex} (c : k) (P : PathPoly k m u w) :
    R.evalPoly (c • P) = c • R.evalPoly P := by
  unfold evalPoly
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp [Finsupp.sum, Finset.smul_sum, smul_smul]

lemma evalPoly_neg (R : CRep k m) {u w : Vertex} (P : PathPoly k m u w) :
    R.evalPoly (-P) = -R.evalPoly P := by
  rw [← neg_one_smul k P, evalPoly_smul, neg_one_smul]

lemma evalPoly_sub (R : CRep k m) {u w : Vertex} (P Q : PathPoly k m u w) :
    R.evalPoly (P - Q) = R.evalPoly P - R.evalPoly Q := by
  rw [sub_eq_add_neg, evalPoly_add, evalPoly_neg, ← sub_eq_add_neg]

lemma evalPoly_sum (R : CRep k m) {ι : Type*} (s : Finset ι) {u w : Vertex}
    (f : ι → PathPoly k m u w) :
    R.evalPoly (∑ x ∈ s, f x) = ∑ x ∈ s, R.evalPoly (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, evalPoly_add, ih, Finset.sum_insert ha]

lemma evalPoly_comp (R : CRep k m) {u v w : Vertex} (Q : PathPoly k m v w) (P : PathPoly k m u v) :
    R.evalPoly (PathPoly.comp Q P) = (R.evalPoly Q).comp (R.evalPoly P) := by
  unfold PathPoly.comp
  rw [Finsupp.sum, evalPoly_sum]
  have hL : ∀ p₂ ∈ Q.support,
      R.evalPoly (P.sum fun p₁ c₁ ↦ Finsupp.single (CPath.comp p₂ p₁) (Q p₂ * c₁)) =
      (Q p₂ • R.evalPath p₂).comp (R.evalPoly P) := by
    intro p₂ _
    rw [Finsupp.sum, evalPoly_sum]
    ext x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    have hR : (R.evalPoly P) x = ∑ p₁ ∈ P.support, P p₁ • R.evalPath p₁ x := by
      simp [evalPoly, Finsupp.sum]
    rw [hR, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    unfold evalPoly
    rw [Finsupp.sum_single_index (zero_smul k (R.evalPath (CPath.comp p₂ p₁)))]
    simp only [LinearMap.smul_apply, evalPath_comp, LinearMap.comp_apply, map_smul, smul_smul]
  rw [Finset.sum_congr rfl hL]
  ext x
  simp [evalPoly, Finsupp.sum, LinearMap.sum_apply]

/-- Evaluate a path-polynomial matrix `PathMat k m v w` as a linear map
`MatrixSpace m R.X v →ₗ[k] MatrixSpace m R.X w`. -/
noncomputable def evalMat (R : CRep k m) {v w : Vertex} (M : PathMat k m v w) :
    MatrixSpace m R.X v →ₗ[k] MatrixSpace m R.X w where
  toFun f j β := ∑ i : Vertex, ∑ α : CoordIdx m v i, R.evalPoly (M i j α β) (f i α)
  map_add' f g := by
    funext j β
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext j β
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

@[simp]
lemma evalMat_zero (R : CRep k m) {v w : Vertex} : R.evalMat (0 : PathMat k m v w) = 0 := by
  apply LinearMap.ext; intro f; funext j β; simp [evalMat]

@[simp]
lemma evalMat_id (R : CRep k m) (v : Vertex) : R.evalMat (PathMat.id v) = LinearMap.id := by
  apply LinearMap.ext; intro f; funext j β
  simp only [evalMat, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single β]
    · simp [PathMat.id]
    · intro α _ hα; simp [PathMat.id, hα]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi; apply Finset.sum_eq_zero; intro α _; simp [PathMat.id, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evalMat_add (R : CRep k m) {v w : Vertex} (A B : PathMat k m v w) :
    R.evalMat (A + B) = R.evalMat A + R.evalMat B := by
  apply LinearMap.ext; intro f; funext j β
  simp only [evalMat, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
    evalPoly_add, Finset.sum_add_distrib]

lemma evalMat_smul (R : CRep k m) {v w : Vertex} (c : k) (A : PathMat k m v w) :
    R.evalMat (c • A) = c • R.evalMat A := by
  apply LinearMap.ext; intro f; funext j β
  simp only [evalMat, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
    evalPoly_smul, Finset.smul_sum]

lemma evalMat_sum (R : CRep k m) {ι : Type*} (s : Finset ι) {v w : Vertex}
    (f : ι → PathMat k m v w) :
    R.evalMat (∑ x ∈ s, f x) = ∑ x ∈ s, R.evalMat (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, evalMat_add, ih, Finset.sum_insert ha]

lemma evalMat_mul (R : CRep k m) {u v w : Vertex} (B : PathMat k m v w) (A : PathMat k m u v) :
    R.evalMat (PathMat.mul B A) = (R.evalMat B).comp (R.evalMat A) := by
  apply LinearMap.ext; intro f; funext l γ
  simp only [evalMat, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, PathMat.mul]
  simp_rw [evalPoly_sum, evalPoly_comp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  have hL :
      (∑ i : Vertex, ∑ α : CoordIdx m u i, ∑ j : Vertex, ∑ β : CoordIdx m v j,
        R.evalPoly (B j l β γ) (R.evalPoly (A i j α β) (f i α))) =
      ∑ p : Σ i : Vertex, CoordIdx m u i, ∑ q : Σ j : Vertex, CoordIdx m v j,
        R.evalPoly (B q.1 l q.2 γ) (R.evalPoly (A p.1 q.1 p.2 q.2) (f p.1 p.2)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦
      (Fintype.sum_sigma (fun q : Σ j : Vertex, CoordIdx m v j ↦
        R.evalPoly (B q.1 l q.2 γ) (R.evalPoly (A i q.1 α q.2) (f i α)))).symm
  have hR :
      (∑ j : Vertex, ∑ β : CoordIdx m v j, ∑ i : Vertex, ∑ α : CoordIdx m u i,
        R.evalPoly (B j l β γ) (R.evalPoly (A i j α β) (f i α))) =
      ∑ q : Σ j : Vertex, CoordIdx m v j, ∑ p : Σ i : Vertex, CoordIdx m u i,
        R.evalPoly (B q.1 l q.2 γ) (R.evalPoly (A p.1 q.1 p.2 q.2) (f p.1 p.2)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦
      (Fintype.sum_sigma (fun p : Σ i : Vertex, CoordIdx m u i ↦
        R.evalPoly (B j l β γ) (R.evalPoly (A p.1 j p.2 β) (f p.1 p.2)))).symm
  rw [hL, hR, Finset.sum_comm]

lemma evalMat_single (R : CRep k m) {v w : Vertex} (M : PathMat k m v w)
    (i : Vertex) (α : CoordIdx m v i) (a : R.X i) (j : Vertex) (β : CoordIdx m w j) :
    R.evalMat M (MatrixSpace.single (k := k) v i α a) j β = R.evalPoly (M i j α β) a := by
  let A : ∀ i j, CoordIdx m v i → CoordIdx m w j → (R.X i →ₗ[k] R.X j) :=
    fun i j α β ↦ R.evalPoly (M i j α β)
  change matrixLinearEquiv v w ((matrixLinearEquiv v w).symm A) i j α β a = A i j α β a
  rw [LinearEquiv.apply_symm_apply]

lemma evalMat_kUnitPathMat (R : CRep k m₀) {v w : Vertex} (e : KUnit m₀ v w) :
    R.evalMat (kUnitPathMat k e) = matrixUnitMap (k := k) e := by
  apply LinearMap.ext; intro f; funext j β
  simp only [evalMat, LinearMap.coe_mk, AddHom.coe_mk, matrixUnitMap]
  by_cases hj : e.label = j
  · subst hj
    rw [Finset.sum_eq_single e.label]
    · rw [Finset.sum_eq_single e.srcCoord]
      · by_cases hβ : e.dstCoord = β
        · subst hβ; simp [kUnitPathMat]
        · simp [kUnitPathMat, Ne.symm hβ, hβ]
      · intro α _ hα; simp [kUnitPathMat, hα]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; apply Finset.sum_eq_zero; intro α _; simp [kUnitPathMat, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, ↓reduceDIte]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro α _
    simp [kUnitPathMat, Ne.symm hj]

end CRep

/-- Morphism of `CQuiver m`-representations. -/
structure CRepHom {k : Type u} [Field k] {m : ℕ} (R S : CRep k m) where
  toFun : ∀ v : Vertex, R.X v →ₗ[k] S.X v
  comm : ∀ {v w : Vertex} (α : CArrow m v w),
    (toFun w).comp (R.arrowMap α) = (S.arrowMap α).comp (toFun v)

namespace CRepHom

variable {k : Type u} [Field k] {m : ℕ}

@[ext]
lemma ext {R S : CRep k m} {f g : CRepHom R S} (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; congr; funext v; exact h v

instance instAdd (R S : CRep k m) : Add (CRepHom R S) where
  add f g := ⟨fun v ↦ f.toFun v + g.toFun v, fun α ↦ by
    simp only [LinearMap.add_comp, LinearMap.comp_add, f.comm α, g.comm α]⟩

instance instZero (R S : CRep k m) : Zero (CRepHom R S) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ by simp⟩

instance instNeg (R S : CRep k m) : Neg (CRepHom R S) where
  neg f := ⟨fun v ↦ -f.toFun v, fun α ↦ by
    simp only [LinearMap.neg_comp, LinearMap.comp_neg, f.comm α]⟩

instance instAddCommGroup (R S : CRep k m) : AddCommGroup (CRepHom R S) where
  add_assoc f g h := ext fun v ↦ add_assoc (f.toFun v) (g.toFun v) (h.toFun v)
  zero_add f := ext fun v ↦ zero_add (f.toFun v)
  add_zero f := ext fun v ↦ add_zero (f.toFun v)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := ext fun v ↦ neg_add_cancel (f.toFun v)
  add_comm f g := ext fun v ↦ add_comm (f.toFun v) (g.toFun v)

instance instSMul (R S : CRep k m) : SMul k (CRepHom R S) where
  smul c f := ⟨fun v ↦ c • f.toFun v, fun α ↦ by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, f.comm α]⟩

instance instModule (R S : CRep k m) : Module k (CRepHom R S) where
  one_smul f := ext fun v ↦ one_smul k (f.toFun v)
  mul_smul c d f := ext fun v ↦ mul_smul c d (f.toFun v)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c f g := ext fun v ↦ smul_add c (f.toFun v) (g.toFun v)
  add_smul c d f := ext fun v ↦ add_smul c d (f.toFun v)
  zero_smul f := ext fun v ↦ zero_smul k (f.toFun v)

lemma comm_evalPath {R S : CRep k m} (f : CRepHom R S) {u w : Vertex} (p : CPath m u w) :
    (f.toFun w).comp (R.evalPath p) = (S.evalPath p).comp (f.toFun u) := by
  induction p with
  | nil => simp [CRep.evalPath]
  | cons α p' ih =>
    simp only [CRep.evalPath, ← LinearMap.comp_assoc, f.comm α]
    rw [LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

lemma comm_evalPoly {R S : CRep k m} (f : CRepHom R S) {u w : Vertex} (P : PathPoly k m u w) :
    (f.toFun w).comp (R.evalPoly P) = (S.evalPoly P).comp (f.toFun u) := by
  ext x
  simp only [CRep.evalPoly, Finsupp.sum, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h := LinearMap.congr_fun (f.comm_evalPath p) x
  simp only [LinearMap.comp_apply] at h
  rw [h]

end CRepHom

/-- Isomorphism of `CQuiver m`-representations. -/
structure CRepIso {k : Type u} [Field k] {m : ℕ} (R S : CRep k m) where
  equiv : ∀ v : Vertex, R.X v ≃ₗ[k] S.X v
  comm : ∀ {v w : Vertex} (α : CArrow m v w),
    (equiv w).toLinearMap.comp (R.arrowMap α) = (S.arrowMap α).comp (equiv v).toLinearMap

namespace CRepIso

variable {k : Type u} [Field k] {m : ℕ}

def symm {R S : CRep k m} (e : CRepIso R S) : CRepIso S R where
  equiv v := (e.equiv v).symm
  comm α := by
    ext x
    apply (e.equiv _).injective
    have h := LinearMap.congr_fun (e.comm α) ((e.equiv _).symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h ⊢
    exact h.symm

def trans {R S T : CRep k m} (e₁ : CRepIso R S) (e₂ : CRepIso S T) : CRepIso R T where
  equiv v := (e₁.equiv v).trans (e₂.equiv v)
  comm α := by
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
    have h1 := LinearMap.congr_fun (e₁.comm α) x
    have h2 := LinearMap.congr_fun (e₂.comm α) ((e₁.equiv _) x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
    rw [h1, h2]

def toHom {R S : CRep k m} (e : CRepIso R S) : CRepHom R S where
  toFun v := (e.equiv v).toLinearMap
  comm := e.comm

end CRepIso

/-- Representation of the intermediate algebra `A'` (satisfying all structural relations `StructRel`). -/
structure A'Rep (k : Type u) [Field k] extends CRep k m₀ where
  struct_rel : ∀ r : StructRel, toCRep.evalPoly (structRelPoly k r) = 0

/-- Representation of the full algebra `A` (satisfying both `StructRel` and `TestRel`). -/
structure ARep (k : Type u) [Field k] extends A'Rep k where
  test_rel : ∀ t : TestRel, toCRep.evalPoly (testRelPoly k t) = 0

/-- Morphisms and isomorphisms of `A'`- and `A`-representations. -/
abbrev A'RepHom {k : Type u} [Field k] (M N : A'Rep k) : Type u := CRepHom M.toCRep N.toCRep
abbrev A'RepIso {k : Type u} [Field k] (M N : A'Rep k) : Type u := CRepIso M.toCRep N.toCRep
abbrev ARepHom {k : Type u} [Field k] (M N : ARep k) : Type u := CRepHom M.toCRep N.toCRep
abbrev ARepIso {k : Type u} [Field k] (M N : ARep k) : Type u := CRepIso M.toCRep N.toCRep

/-- Restriction of an `A'Rep k` to a `KRep k m₀`. -/
def A'Rep.toKRep {k : Type u} [Field k] (M : A'Rep k) : KRep k m₀ where
  X := M.X
  map hvw e := M.arrowMap (CArrow.kUnit hvw e)
  map_comp huv hvw e₂ e₁ := by
    have h := M.struct_rel (.kComp _ _ _ huv hvw e₂ e₁)
    dsimp only [structRelPoly, StructRel.src, StructRel.tgt] at h
    cases hc : e₂.comp? e₁ with
    | none =>
      rw [hc] at h
      rw [CRep.evalPoly_comp, CRep.evalPoly_ofArrow, CRep.evalPoly_ofArrow] at h
      exact h
    | some e =>
      have h' : M.toCRep.evalPoly
          ((PathPoly.ofArrow (CArrow.kUnit hvw e₂)).comp (PathPoly.ofArrow (CArrow.kUnit huv e₁)) -
            PathPoly.ofArrow (CArrow.kUnit (lt_trans huv hvw) e)) = 0 := by
        rw [hc] at h; exact h
      rw [CRep.evalPoly_sub, CRep.evalPoly_comp, CRep.evalPoly_ofArrow, CRep.evalPoly_ofArrow,
        CRep.evalPoly_ofArrow, sub_eq_zero] at h'
      exact h'

def A'RepIso.toKRepIso {k : Type u} [Field k] {M N : A'Rep k} (e : A'RepIso M N) :
    KRepIso M.toKRep N.toKRep where
  equiv := e.equiv
  comm hvw u := e.comm (CArrow.kUnit hvw u)

/-! #### Matrix Substitution Functor `F' : CRep k m₀ → A'Rep k` -/

section FunctorF'

variable (k : Type u) [Field k]

/-- Underlying `CRep` of `F'(X)` on `MatrixSpace m₀ X.X`. -/
noncomputable def F'_toCRep (X : CRep k m₀) : CRep k m₀ where
  X := MatrixSpace m₀ X.X
  arrowMap α := X.evalMat (substArrow k α)

lemma F'_toCRep_evalPath (X : CRep k m₀) {u w : Vertex} (p : CPath m₀ u w) :
    (F'_toCRep k X).evalPath p = X.evalMat (substPath k p) := by
  induction p with
  | nil =>
    rw [CRep.evalPath, substPath, CRep.evalMat_id]; rfl
  | cons α p' ih =>
    rw [CRep.evalPath, substPath, ih, CRep.evalMat_mul]; rfl

lemma F'_toCRep_evalPoly (X : CRep k m₀) {u w : Vertex} (P : PathPoly k m₀ u w) :
    (F'_toCRep k X).evalPoly P = X.evalMat (substPoly k P) := by
  unfold CRep.evalPoly substPoly
  rw [Finsupp.sum, Finsupp.sum, X.evalMat_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [X.evalMat_smul, F'_toCRep_evalPath]; rfl

/-- The matrix substitution functor `F'` on objects: `CRep k m₀ → A'Rep k`. -/
noncomputable def F'_obj (X : CRep k m₀) : A'Rep k where
  toCRep := F'_toCRep k X
  struct_rel r := by
    rw [F'_toCRep_evalPoly, substPoly_structRel_eq_zero, X.evalMat_zero]; rfl

lemma F'_obj_toKRep (X : CRep k m₀) :
    (F'_obj k X).toKRep = matrixDiag k m₀ X.X := by
  unfold A'Rep.toKRep F'_obj F'_toCRep matrixDiag
  congr 1
  funext v w hvw e
  exact X.evalMat_kUnitPathMat e

/-- The matrix substitution functor `F'` on morphisms: `CRepHom X Y → A'RepHom (F'_obj X) (F'_obj Y)`. -/
noncomputable def F'_map {X Y : CRep k m₀} (f : CRepHom X Y) :
    A'RepHom (F'_obj k X) (F'_obj k Y) where
  toFun v := (matrixDiagMap (k := k) (m := m₀) f.toFun).toFun v
  comm α := by
    apply LinearMap.ext; intro g; funext j β
    change f.toFun j (∑ i : Vertex, ∑ γ : CoordIdx m₀ _ i,
        X.evalPoly (substArrow k α i j γ β) (g i γ)) =
      ∑ i : Vertex, ∑ γ : CoordIdx m₀ _ i,
        Y.evalPoly (substArrow k α i j γ β) (f.toFun i (g i γ))
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    exact LinearMap.congr_fun (f.comm_evalPoly (substArrow k α i j γ β)) (g i γ)

/-- **Exactness of `F'`:** a sequence `X → Y → Z` is exact at every vertex iff `F' X → F' Y → F' Z`
is exact at every vertex (in arbitrary dimensions). -/
theorem F'_exact {X Y Z : CRep k m₀} (f : CRepHom X Y) (g : CRepHom Y Z) :
    (∀ v : Vertex, Function.Exact (f.toFun v) (g.toFun v)) ↔
    (∀ v : Vertex, Function.Exact ((F'_map k f).toFun v) ((F'_map k g).toFun v)) := by
  constructor
  · intro hex v y
    constructor
    · intro hy
      have hcoord : ∀ i (α : CoordIdx m₀ v i), ∃ x : X.X i, f.toFun i x = y i α := fun i α ↦
        (hex i (y i α)).mp (congrFun (congrFun hy i) α)
      choose x hx using hcoord
      exact ⟨x, by funext i α; exact hx i α⟩
    · rintro ⟨x, rfl⟩
      funext i α
      exact (hex i (f.toFun i (x i α))).mpr ⟨x i α, rfl⟩
  · intro hex v y
    constructor
    · intro hy
      have h1 : (F'_map k g).toFun Vertex.p (MatrixSpace.single (k := k) Vertex.p v (.common ()) y) = 0 := by
        funext j β
        change g.toFun j (MatrixSpace.single (k := k) Vertex.p v (.common ()) y j β) = 0
        by_cases hj : v = j
        · subst hj; cases β with
          | common u0 =>
            cases u0
            simpa [MatrixSpace.single] using hy
          | extra _ hnp => exact absurd rfl hnp
        · simp [MatrixSpace.single, hj]
      obtain ⟨x, hx⟩ := (hex Vertex.p _).mp h1
      refine ⟨x v (.common ()), ?_⟩
      have h2 : f.toFun v (x v (.common ())) =
          MatrixSpace.single (k := k) Vertex.p v (.common ()) y v (.common ()) :=
        congrFun (congrFun hx v) (.common ())
      simpa [MatrixSpace.single] using h2
    · rintro ⟨x, rfl⟩
      have h1 := (hex Vertex.p ((F'_map k f).toFun Vertex.p
        (MatrixSpace.single (k := k) Vertex.p v (.common ()) x))).mpr ⟨_, rfl⟩
      have h2 : g.toFun v (f.toFun v (MatrixSpace.single (k := k) Vertex.p v (.common ()) x v (.common ()))) = 0 :=
        congrFun (congrFun h1 v) (.common ())
      simpa [MatrixSpace.single] using h2

/-- The active positions of a singleton are precisely those of its input
projection. -/
theorem singleton_activePos_eq_support (a : Fin 12) :
    (StepInterval.singleton a).activePos = (ProjTag.slot a).support := by
  apply Finset.ext
  intro p
  rw [StepInterval.activePos, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ProjTag.support, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  change (2 * a.val ≤ p.val ∧ p.val < 2 * (a.val + 1)) ↔ p.val = 2 * a.val ∨ p.val = 2 * a.val + 1
  omega
/-- Position vector with tag `t` in slot `a` and `0` in all other 24 positions. -/
noncomputable def slotOnlyPosVec (a : Fin 12) (t : Tag m₀) : PosVec m₀ :=
  Function.update (Function.update (posZero m₀_pos) (slotPos1 a) t.1) (slotPos2 a) t.2

lemma slotOnlyPosVec_apply_off (a : Fin 12) (t : Tag m₀) {p : Fin 26}
    (hp : p ∉ (StepInterval.singleton a).activePos) :
    slotOnlyPosVec a t p = ⟨0, m₀_pos⟩ := by
  rw [singleton_activePos_eq_support] at hp
  simp only [ProjTag.support, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp [slotOnlyPosVec, hp.1, hp.2, posZero]

lemma opStep_singleton_apply (a : Fin 12) (x y : PosVec m₀)
    (hx0 : ∀ p ∈ (StepInterval.singleton a).activePos, x p = ⟨0, m₀_pos⟩)
    (hoff : ∀ p ∉ (StepInterval.singleton a).activePos, y p = x p) :
    opStep k (.singleton a) (.line a.castSucc) (.line a.succ) x y =
      PathPoly.ofArrow (CArrow.step a (y (slotPos1 a), y (slotPos2 a)) rfl rfl) := by
  have htgt : (StepInterval.singleton a).tgt = .line a.succ := by
    simp [StepInterval.singleton, StepInterval.tgt]; exact Fin.ext (by simp)
  unfold opStep
  split_ifs with h1 h2 h3
  · have hheq : HEq ((StepInterval.singleton a).wordPath (posToWord (.singleton a) y))
        (CPath.single (CArrow.step a (y (slotPos1 a), y (slotPos2 a)) rfl rfl)) := by
      have hw0 : posToWord (.singleton a) y ⟨0, by simp [StepInterval.singleton]⟩ =
          (y (slotPos1 a), y (slotPos2 a)) := by
        simp [posToWord, StepInterval.singleton]
      have hgen : ∀ (w : Fin 1 → Tag m₀), w ⟨0, by decide⟩ = (y (slotPos1 a), y (slotPos2 a)) →
          HEq (StepInterval.wordPathAux a.val 1 (by omega) w)
            (CPath.single (CArrow.step a (y (slotPos1 a), y (slotPos2 a)) rfl rfl)) := by
        intro w hw
        dsimp only [StepInterval.wordPathAux, CPath.single]
        rw [hw]
        have hstep_heq : ∀ (a₁ a₂ : Fin 12) (b₁ b₂ : Fin 13)
            (h1 : Vertex.line a₁.castSucc = Vertex.line a₁.castSucc)
            (h2 : Vertex.line b₁ = Vertex.line a₁.succ)
            (h3 : Vertex.line a₂.castSucc = Vertex.line a₂.castSucc)
            (h4 : Vertex.line b₂ = Vertex.line a₂.succ),
            a₁ = a₂ → b₁ = b₂ →
            HEq (CPath.cons (CArrow.step a₁ (y (slotPos1 a), y (slotPos2 a)) h1 h2) CPath.nil)
                (CPath.cons (CArrow.step a₂ (y (slotPos1 a), y (slotPos2 a)) h3 h4) CPath.nil) := by
          rintro a₁ _ b₁ _ _ _ _ _ rfl rfl; exact HEq.rfl
        exact hstep_heq ⟨a.val + 0, by omega⟩ a ⟨a.val + 1, by omega⟩ a.succ rfl
          (congrArg Vertex.line (Fin.ext (by simp))) rfl rfl (Fin.ext (by simp)) (Fin.ext (by simp))
      exact hgen (posToWord (.singleton a) y) hw0
    have htr : ∀ {u₁ u₂ w₁ w₂ : Vertex} (hu : u₁ = u₂) (hw : w₁ = w₂)
        (p₁ : CPath m₀ u₁ w₁) (p₂ : CPath m₀ u₂ w₂), HEq p₁ p₂ →
        (hu ▸ hw ▸ PathPoly.ofPath (k := k) p₁) = PathPoly.ofPath p₂ := by
      rintro u₁ _ w₁ _ rfl rfl p₁ p₂ h; cases eq_of_heq h; rfl
    exact htr h1.symm h2.symm _ _ hheq
  · exact absurd ⟨hx0, hoff⟩ h3
  · exact absurd htgt.symm h2
  · exact absurd rfl h1

lemma opStep_singleton_slotOnlyPosVec (a : Fin 12) (t : Tag m₀) :
    opStep k (.singleton a) (.line a.castSucc) (.line a.succ) (posZero m₀_pos) (slotOnlyPosVec a t) =
      PathPoly.ofArrow (CArrow.step a t rfl rfl) := by
  have h1 := opStep_singleton_apply k a (posZero m₀_pos) (slotOnlyPosVec a t)
    (fun _ _ ↦ rfl) (fun p hp ↦ slotOnlyPosVec_apply_off a t hp)
  have hne : slotPos1 a ≠ slotPos2 a := by simp [slotPos1, slotPos2, Fin.ext_iff]
  have htag : (slotOnlyPosVec a t (slotPos1 a), slotOnlyPosVec a t (slotPos2 a)) = t := by
    simp [slotOnlyPosVec, Function.update_of_ne hne]
  simpa only [htag] using h1

lemma opStep_singleton_eq_zero_of_not_cond (a : Fin 12) (x y : PosVec m₀)
    (h : ¬ ((∀ p ∈ (StepInterval.singleton a).activePos, x p = ⟨0, m₀_pos⟩) ∧
            (∀ p ∉ (StepInterval.singleton a).activePos, y p = x p))) :
    opStep k (.singleton a) (.line a.castSucc) (.line a.succ) x y = 0 := by
  unfold opStep
  by_cases h1 : Vertex.line a.castSucc = (StepInterval.singleton a).src
  · by_cases h2 : Vertex.line a.succ = (StepInterval.singleton a).tgt
    · simp only [h1, h2, ↓reduceDIte, h, ↓reduceIte]
    · simp only [h1, h2, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]

/-- If the right factor lands in a single coordinate, the matrix product
there is just composition. -/
lemma CommonOp.mul_single_right (S T : CommonOp k) (i j u : Vertex)
    (x z y : PosVec m₀)
    (h₁ : ∀ v, v ≠ u → ∀ t, T i v x t = 0)
    (h₂ : ∀ t, t ≠ y → T i u x t = 0) :
    (S * T) i j x z = PathPoly.comp (S u j y z) (T i u x y) := by
  rw [CommonOp.mul_apply, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · exact Finset.sum_eq_single_of_mem y (Finset.mem_univ _) fun t _ h ↦ by simp [h₂ t h]
  · intro v _ h; simp [h₁ v h]

lemma CommonOp.mul_opRow (T : CommonOp k) (f : InFamIdx) (i j : Vertex) (x y : PosVec m₀) :
    (T * opRow k f) i j x y = PathPoly.comp (T (.line f.a) j (posZero m₀_pos) y)
      (opRow k f i (.line f.a) x (posZero m₀_pos)) :=
  CommonOp.mul_single_right k _ _ _ _ _ _ _ _
    (fun _ h _ ↦ by simp [opRow, h]) (fun _ h ↦ by simp [opRow, h])

lemma CommonOp.posUnit_mul (T : CommonOp k) (p : Fin 26) (a b : Fin m₀)
    (i j : Vertex) (x y : PosVec m₀) :
    (CommonOp.ofUniformPosMat (k := k) (posUnit p a b) * T) i j x y =
      if y p = a then T i j x (Function.update y p b) else 0 := by
  rw [CommonOp.ofUniformPosMat_mul_left]
  exact sum_posUnit p a b y (T i j x)

/-- The word that selects an arrow from a step followed by its incoming
matrix row. Only the zero output position survives the two projections. -/
lemma step_row_entry (a : Fin 12) (base : InFamBase) (κ : Tag m₀)
    (i j : Vertex) (x y : PosVec m₀) :
    (CommonOp.ofUniformPosMat (k := k) (posF m₀_pos (slotPos1 a) κ.1) *
      CommonOp.ofUniformPosMat (k := k) (posF m₀_pos (slotPos2 a) κ.2) *
      opStep k (.singleton a) * opRow k ⟨base, a.castSucc⟩) i j x y =
      if hi : i = base.v.1 then
        if hj : j = .line a.succ then
          if y = posZero m₀_pos then
            hi.symm ▸ hj.symm ▸
              PathPoly.comp (PathPoly.ofArrow (CArrow.step a κ rfl rfl))
                (PathPoly.ofArrow (CArrow.kUnit (base.v.level_lt_line a.castSucc)
                  (InFamIdx.toKUnit m₀ ⟨base, a.castSucc⟩ ((hIdxEquivPos m₀).symm x))))
          else 0
        else 0
      else 0 := by
  simp only [mul_assoc, posF, CommonOp.posUnit_mul, CommonOp.mul_opRow,
    Function.update_of_ne (slotPos1_ne_slotPos2 a a).symm]
  by_cases hi : i = base.v.1
  swap
  · simp [opRow, hi]
  subst i
  by_cases hj : j = .line a.succ
  swap
  · have hn : j ≠ (StepInterval.singleton a).tgt := hj
    simp [opStep, hn, hj]
  subst j
  by_cases hy : y = posZero m₀_pos
  · subst y
    simp only [↓reduceDIte, ↓reduceIte]
    erw [opStep_singleton_slotOnlyPosVec k a κ]
    simp [opRow, posZero]
  · simp only [hy, ↓reduceIte, ↓reduceDIte]
    split_ifs with h₁ h₂
    · rw [opStep_singleton_eq_zero_of_not_cond, PathPoly.zero_comp]
      intro h
      apply hy
      funext p
      by_cases hp : p = slotPos1 a
      · subst p; exact h₁
      by_cases hq : p = slotPos2 a
      · subst p; exact h₂
      have hoff : p ∉ (StepInterval.singleton a).activePos := by
        rw [singleton_activePos_eq_support]
        simp [ProjTag.support, hp, hq]
      simpa [hp, hq] using h.2 p hoff
    all_goals rfl

lemma F'_kUnit (X : CRep k m₀) {v w : Vertex} (h : level v < level w) (e : KUnit m₀ v w) :
    (F'_obj k X).arrowMap (.kUnit h e) = matrixUnitMap (k := k) e :=
  X.evalMat_kUnitPathMat e

lemma matrixDiagMap_single {L M : Vertex → Type u}
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    (f : ∀ i, L i →ₗ[k] M i) (v i : Vertex) (c : CoordIdx m₀ v i) (x : L i) :
    (matrixDiagMap (m := m₀) f).toFun v (MatrixSpace.single (k := k) v i c x) =
      MatrixSpace.single (k := k) v i c (f i x) := by
  funext j β
  by_cases h : i = j
  · subst j
    by_cases hc : c = β <;> simp [matrixDiagMap, MatrixSpace.single, hc]
  · simp [matrixDiagMap, MatrixSpace.single, h]

/-- Every original arrow occurs as a coefficient in the very first step.
The same coordinates work on all representations, including extensions. -/
lemma exists_arrow_entry {u w : Vertex} (α : CArrow m₀ u w) :
    ∃ y h₁ h₂, substTagOp k y u w (hIdxEquivPos m₀ h₁) (hIdxEquivPos m₀ h₂) =
      PathPoly.ofArrow α := by
  have hz : hIdxEquivPos m₀ (hZero m₀_pos) = posZero m₀_pos := by
    funext p; simp [hIdxEquivPos, hZero, posZero]; split_ifs <;> rfl
  cases α with
  | kUnit huw e =>
    have heq := KUnitClass.ofKUnit_toKUnit huw e
    generalize hcls : KUnitClass.ofKUnit huw e = cls
    rw [hcls] at heq
    have hu_eq : cls.src = u := hcls ▸ KUnitClass.ofKUnit_src huw e
    have hw_eq : cls.tgt = w := hcls ▸ KUnitClass.ofKUnit_tgt huw e
    subst hu_eq; subst hw_eq
    have heq' : cls.toKUnit = e := eq_of_heq heq
    subst heq'
    cases cls with
    | scalar s =>
      dsimp only [KUnitClass.src, KUnitClass.tgt] at huw ⊢
      refine ⟨tagScalar s, hZero m₀_pos, hZero m₀_pos, ?_⟩
      rw [substTagOp_tagScalar]
      simp [opScalar, KUnitClass.toKUnit]
    | inFam g h =>
      dsimp only [KUnitClass.src, KUnitClass.tgt] at huw ⊢
      refine ⟨tagRow g, h, hZero m₀_pos, ?_⟩
      rw [substTagOp_tagRow]
      simp [opRow, hz, KUnitClass.toKUnit]
    | outFam g h =>
      dsimp only [KUnitClass.src, KUnitClass.tgt] at huw ⊢
      refine ⟨tagCol g, hZero m₀_pos, h, ?_⟩
      rw [substTagOp_tagCol]
      simp [opCol, hz, KUnitClass.toKUnit]
  | step a t hv hw =>
    cases hv; cases hw
    refine ⟨tagStep (.singleton a), hZero m₀_pos, (hIdxEquivPos m₀).symm (slotOnlyPosVec a t), ?_⟩
    rw [substTagOp_tagStep, hz, Equiv.apply_symm_apply]
    exact opStep_singleton_slotOnlyPosVec k a t

lemma F'_obj_step0_single (R : CRep k m₀) (y : Tag m₀) (u w : Vertex)
    (h₁ h₂ : HIdx m₀) (a : R.X u) :
    (F'_obj k R).arrowMap (CArrow.step ⟨0, by decide⟩ y rfl rfl)
        (MatrixSpace.single (k := k) (.line ⟨0, by decide⟩) u
          (CoordIdx.common h₁ : CoordIdx m₀ (.line ⟨0, by decide⟩) u) a) w
          (CoordIdx.common h₂ : CoordIdx m₀ (.line ⟨1, by decide⟩) w) =
      R.evalPoly (substTagOp k y u w (hIdxEquivPos m₀ h₁) (hIdxEquivPos m₀ h₂)) a := by
  have hgen : ∀ (O : CommonOp k),
      R.evalMat (embedLineOp k ⟨0, by decide⟩ ⟨1, by decide⟩ O)
        (MatrixSpace.single (k := k) (.line ⟨0, by decide⟩) u
          (CoordIdx.common h₁ : CoordIdx m₀ (.line ⟨0, by decide⟩) u) a) w
          (CoordIdx.common h₂ : CoordIdx m₀ (.line ⟨1, by decide⟩) w) =
      R.evalPoly (O u w (hIdxEquivPos m₀ h₁) (hIdxEquivPos m₀ h₂)) a := fun O ↦
    R.evalMat_single (embedLineOp k ⟨0, by decide⟩ ⟨1, by decide⟩ O) u (.common h₁) a w (.common h₂)
  exact hgen (substTagOp k y)

/-- Restriction of a morphism to the matrix diagram. -/
def F'_restrict {X Y : CRep k m₀} (φ : A'RepHom (F'_obj k X) (F'_obj k Y)) :
    KRepHom (matrixDiag k m₀ X.X) (matrixDiag k m₀ Y.X) where
  toFun := φ.toFun
  comm h e := by
    have H := φ.comm (.kUnit h e)
    rw [F'_kUnit, F'_kUnit] at H
    exact H

/-- **Full faithfulness of `F'` (in arbitrary dimensions):**
`CRepHom X Y ≃ₗ[k] A'RepHom (F'_obj k X) (F'_obj k Y)`. -/
noncomputable def F'_fullFaithful (X Y : CRep k m₀) :
    CRepHom X Y ≃ₗ[k] A'RepHom (F'_obj k X) (F'_obj k Y) := by
  let E := matrixDiag_fullFaithful k m₀ X.X Y.X
  let invFun : A'RepHom (F'_obj k X) (F'_obj k Y) → CRepHom X Y := fun φ ↦
    let f := E (F'_restrict k φ)
    have hf : ∀ v, φ.toFun v = (matrixDiagMap (m := m₀) f).toFun v := fun v ↦
      congrArg (fun ψ : KRepHom _ _ ↦ ψ.toFun v) (E.symm_apply_apply (F'_restrict k φ)).symm
    { toFun := f
      comm := fun {u w} α ↦ by
        obtain ⟨y, h₁, h₂, he⟩ := exists_arrow_entry k α
        apply LinearMap.ext
        intro x
        have h := LinearMap.congr_fun (φ.comm (.step ⟨0, by decide⟩ y rfl rfl))
          (MatrixSpace.single (k := k) (.line ⟨0, by decide⟩) u (.common h₁) x)
        rw [hf, hf] at h
        change (matrixDiagMap (m := m₀) f).toFun _ _ = (F'_obj k Y).arrowMap _
          ((matrixDiagMap (m := m₀) f).toFun _ (MatrixSpace.single (m := m₀) (k := k) (.line ⟨0, by decide⟩) u (.common h₁) x)) at h
        rw [matrixDiagMap_single] at h
        have h' := congrFun (congrFun h w) (CoordIdx.common h₂ : CoordIdx m₀ (.line ⟨1, by decide⟩) w)
        simp only [matrixDiagMap, LinearMap.coe_mk, AddHom.coe_mk,
          F'_obj_step0_single, he, CRep.evalPoly_ofArrow] at h'
        apply h'.trans
        simpa only [he, CRep.evalPoly_ofArrow, LinearMap.comp_apply] using
          F'_obj_step0_single k Y y u w h₁ h₂ (f u x) }
  refine
    { toFun := F'_map k
      map_add' := fun _ _ ↦ CRepHom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ CRepHom.ext fun _ ↦ rfl
      invFun := invFun
      left_inv := fun f ↦ CRepHom.ext fun v ↦ congrFun (E.apply_symm_apply f.toFun) v
      right_inv := fun φ ↦ CRepHom.ext fun v ↦
        congrArg (fun ψ : KRepHom _ _ ↦ ψ.toFun v) (E.symm_apply_apply (F'_restrict k φ)) }

theorem F'_fullFaithful_apply_vertex {X Y : CRep k m₀} (f : CRepHom X Y) (v : Vertex) :
    (F'_fullFaithful k X Y f).toFun v = (matrixDiagMap (m := m₀) f.toFun).toFun v := rfl

end FunctorF'
end GorensteinSymmetry.Part1
