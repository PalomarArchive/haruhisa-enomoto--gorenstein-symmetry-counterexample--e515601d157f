module

public import GorensteinSymmetry.Part4.RankOne
public import GorensteinSymmetry.Part4.ExteriorTensor

/-! # Left induced bimodules

For a right dg `C`-module `N`, the `(A, C)`-bimodule `Ind N = A ⊠ N` has underlying module
`Aᵒᵖ ⊗ N`, with `A` acting on the left factor and `C` on the right factor. A degree-preserving
linear map `N → N'`, for any right algebras, induces a graded left-linear map `Ind N → Ind N'`,
which is a chain map when the original map is. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGradedAlgebra GorensteinSymmetry.Part4
open scoped TensorProduct

namespace DifferentialGraded.Bimodule

universe u

variable {k : Type u} [Field k] (A : DifferentialGradedAlgebra.{u, u} k)
  {C C' : DifferentialGradedAlgebra.{u, u} k}

/-- **The left induced bimodule** `A ⊠ N`. -/
abbrev Ind (N : DifferentialGradedModule.{u, u, u} C) : Bimodule A C :=
  ofTensorModule A C (ExtTensor.extTensor (regularModule (oppAlgebra A)) N)

variable {A}

/-- A pure tensor in `Ind N`. -/
def itm (N : DifferentialGradedModule.{u, u, u} C) (m : (oppAlgebra A).A) (n : N.M) :
    (Ind A N).rightModule.M := m ⊗ₜ[k] n

theorem ind_tmul_mem (N : DifferentialGradedModule.{u, u, u} C) {i q : ℤ} {m : (oppAlgebra A).A}
    (hm : m ∈ (oppAlgebra A).grading i) {n : N.M} (hn : n ∈ N.grading q) :
    itm N m n ∈ (Ind A N).rightModule.grading (i + q) :=
  absModTmul_mem (regularModule (oppAlgebra A)) N i q m n hm hn

/-- The left action on a pure tensor. -/
theorem lact_ind_tmul (N : DifferentialGradedModule.{u, u, u} C) {i j q : ℤ} {a : A.A}
    (ha : a ∈ A.grading j) {m : (oppAlgebra A).A} (hm : m ∈ (oppAlgebra A).grading i) {n : N.M}
    (hn : n ∈ N.grading q) :
    lact (Ind A N) a (itm N m n) = (j * i).negOnePow • itm N (m * (opposite k A).equiv.symm a) n := by
  have ha' : (opposite k A).equiv.symm a ∈ (oppAlgebra A).grading j := by
    rw [(opposite k A).mem_grading_iff, LinearEquiv.apply_symm_apply]; exact ha
  have h := ofTensorModule_leftActionTotal_apply A C
    (ExtTensor.extTensor (regularModule (oppAlgebra A)) N) (⟨a, ha⟩ : A.grading j)
    ⟨_, ind_tmul_mem N hm hn⟩
  refine h.trans ?_
  have e := ExtTensor.smul_tmul_tmul (M := regularModule (oppAlgebra A)) (N := N) ha' 1 m hn
  refine (congrArg (fun y => (j * (i + q)).negOnePow • y) e).trans ?_
  change (j * (i + q)).negOnePow • (((j * q).negOnePow : ℤ) •
    (itm N (m * (opposite k A).equiv.symm a) (MulOpposite.op (1 : C.A) • n))) = _
  rw [MulOpposite.op_one, one_smul, ← Units.smul_def, smul_smul, ← Int.negOnePow_add]
  exact negOnePow_smul_congr ⟨j * q, by ring⟩ _

/-! ### Induced maps -/

variable {N : DifferentialGradedModule.{u, u, u} C} {N' : DifferentialGradedModule.{u, u, u} C'}

/-- The map `1 ⊗ g`. -/
def indF (g : N.M →ₗ[k] N'.M) : (Ind A N).rightModule.M →ₗ[k] (Ind A N').rightModule.M :=
  TensorProduct.map LinearMap.id g

theorem indF_tmul (g : N.M →ₗ[k] N'.M) (m : (oppAlgebra A).A) (n : N.M) :
    indF (A := A) g (itm N m n) = itm N' m (g n) := rfl

theorem indF_comp {C'' : DifferentialGradedAlgebra.{u, u} k}
    {N'' : DifferentialGradedModule.{u, u, u} C''} (g : N.M →ₗ[k] N'.M) (g' : N'.M →ₗ[k] N''.M)
    (x : (Ind A N).rightModule.M) : indF (A := A) g' (indF g x) = indF (g' ∘ₗ g) x := by
  change (TensorProduct.map LinearMap.id g' ∘ₗ TensorProduct.map LinearMap.id g) x = _
  rw [← TensorProduct.map_comp, LinearMap.id_comp]; rfl

theorem indF_id (x : (Ind A N).rightModule.M) : indF (A := A) (N' := N) LinearMap.id x = x := by
  change TensorProduct.map LinearMap.id LinearMap.id x = x
  rw [TensorProduct.map_id]; rfl

theorem indF_add (g g' : N.M →ₗ[k] N'.M) (x : (Ind A N).rightModule.M) :
    indF (A := A) (g + g') x = indF g x + indF g' x := by
  change TensorProduct.map LinearMap.id (g + g') x = _
  rw [TensorProduct.map_add_right]; rfl

theorem indF_zero (x : (Ind A N).rightModule.M) : indF (A := A) (N' := N') 0 x = 0 := by
  change TensorProduct.map LinearMap.id (0 : N.M →ₗ[k] N'.M) x = 0
  rw [TensorProduct.map_zero_right]; rfl

variable (g : N.M →ₗ[k] N'.M) (hg : ∀ q n, n ∈ N.grading q → g n ∈ N'.grading q)

include hg in
theorem indF_mem {p : ℤ} {x : (Ind A N).rightModule.M} (hx : x ∈ (Ind A N).rightModule.grading p) :
    indF (A := A) g x ∈ (Ind A N').rightModule.grading p := by
  change x ∈ absModGrading _ _ p at hx
  change _ ∈ absModGrading _ _ p
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, q, b, a, hb, ha, hpq, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, q, b, g a, hb, hg q a ha, hpq, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

include hg in
theorem indF_lact (a : A.A) (x : (Ind A N).rightModule.M) :
    indF (A := A) g (lact (Ind A N) a x) = lact (Ind A N') a (indF g x) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a b ha hb =>
    rw [show lact (Ind A N) (a + b) = lact (Ind A N) a + lact (Ind A N) b from map_add _ a b,
      show lact (Ind A N') (a + b) = lact (Ind A N') a + lact (Ind A N') b from map_add _ a b,
      LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | @homogeneous j a =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul m n =>
      induction m using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
      | zero => simp
      | add m m' hm hm' => rw [TensorProduct.add_tmul, map_add, map_add, hm, hm', map_add,
          map_add]
      | @homogeneous i m =>
        induction n using DirectSum.Decomposition.inductionOn N.grading with
        | zero => simp
        | add n n' hn hn' => rw [TensorProduct.tmul_add, map_add, map_add, hn, hn', map_add,
            map_add]
        | @homogeneous q n =>
          change indF g (lact (Ind A N) a (itm N (m : (oppAlgebra A).A) (n : N.M))) =
            lact (Ind A N') a (indF g (itm N (m : (oppAlgebra A).A) (n : N.M)))
          rw [lact_ind_tmul N a.2 m.2 n.2, indF_tmul, lact_ind_tmul N' a.2 m.2 (hg q n n.2),
            map_zsmul_unit, indF_tmul]

/-- **The graded left-linear map induced by `g`.** -/
def indG : LGMap (Ind A N) (Ind A N') where
  toFun := indF g
  map_grading _ _ hx := indF_mem g hg hx
  map_lact a x := indF_lact g hg a x

variable (hd : ∀ n, g (N.d n) = N'.d (g n))

include hd in
theorem indF_d (x : (Ind A N).rightModule.M) :
    indF (A := A) g ((Ind A N).rightModule.d x) = (Ind A N').rightModule.d (indF g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul m n =>
    induction m using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
    | zero => simp
    | add m m' hm hm' => rw [TensorProduct.add_tmul, map_add, map_add, hm, hm', map_add,
        map_add]
    | @homogeneous i m =>
      have e1 := absModDifferential_tmul (regularModule (oppAlgebra A)) N i m n
      have e2 := absModDifferential_tmul (regularModule (oppAlgebra A)) N' i m (g n)
      change indF g (absModDifferential _ _ ((m : (oppAlgebra A).A) ⊗ₜ[k] n)) =
        absModDifferential _ _ ((m : (oppAlgebra A).A) ⊗ₜ[k] g n)
      rw [e1, e2, map_add, map_zsmul, ← hd]
      rfl

/-- **The left-linear chain map induced by a chain map `g`.** -/
def indL : LMap (Ind A N) (Ind A N') where
  toLGMap := indG g hg
  map_d x := indF_d g hd x

end DifferentialGraded.Bimodule
