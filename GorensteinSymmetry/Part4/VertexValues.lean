module

public import GorensteinSymmetry.Part4.VertexTensor
public import GorensteinSymmetry.Part4.WindowModules
public import GorensteinSymmetry.Part4.WindowPath
public import GorensteinSymmetry.Part23.MatrixSubstitution

/-! # Values of the localization functors on vertex projectives

For vertex data on `L` and the window `B`, the column bimodule sends the vertex projective
`e_{(r, v)} B` to `e_v L`. For a matrix substitution `S`, the left dual `P_T^∨` sends `e_v L`
to `⨁_{α} e_{α.1} L`, the sum over the copy indices at `v`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 DirectedStructure

universe u

variable {k : Type u} [Field k] {L : DifferentialGradedAlgebra.{u, u} k}

/-- The vertex idempotents of vertex data, as a family of idempotents. -/
abbrev VertexData.toIdems (T : VertexData L) : Idems L :=
  ⟨T.V, T.e, T.e_mem, T.d_e, T.e_mul_self⟩

namespace VertexData

variable (T : VertexData L)

/-! ### The column bimodule on vertex projectives -/

/-- The inclusion of `e_v L` as row `r` of the columns. -/
def colsIncl (r : Fin 3) (v : T.V) : T.toIdems.proj v ⟶ (colsB L).rightModule :=
  (𝟙 _ - T.toIdems.leftMul v).kernelι ≫ piIncl (fun _ : Fin 3 ↦ regularModule L) r

/-- The retraction of the columns onto `e_v L` in row `r`. -/
def colsRetr (r : Fin 3) (v : T.V) : (colsB L).rightModule ⟶ T.toIdems.proj v :=
  piProj (fun _ : Fin 3 ↦ regularModule L) r ≫ fixRetr (T.toIdems.leftMul_idem v)

lemma colsIncl_colsRetr (r : Fin 3) (v : T.V) : T.colsIncl r v ≫ T.colsRetr r v = 𝟙 _ := by
  refine Hom.ext (LinearMap.ext fun p ↦ Subtype.ext ?_)
  change T.e v * (Pi.single r p.1 : Fin 3 → L.A) r = p.1
  rw [Pi.single_eq_same]
  exact (mem_fix_iff (T.toIdems.leftMul v) p.1).1 p.2

lemma colsRetr_colsIncl (r : Fin 3) (v : T.V) :
    T.colsRetr r v ≫ T.colsIncl r v = T.windowDirected.toIdems.act (colsB L) (r, v) := by
  refine Hom.ext (LinearMap.ext fun (u : Fin 3 → L.A) ↦ ?_)
  erw [Idems.act_apply, leftActionTotal_mkBimoduleOfLeftModule]
  change (Pi.single r (T.e v * u r) : Fin 3 → L.A) = fun i ↦ ∑ j, Window.mat (T.we (r, v)) i j * u j
  funext i
  simp only [Window.mat, we_val, Matrix.single_apply]
  by_cases h : i = r
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **`π(e_{(r, v)} B) ≅ e_v L`.** -/
def colsProjIso (r : Fin 3) (v : T.V) :
    (derivedTensorFunctor (colsB L)).obj
        ((toDerivedCategory' (Window.dga L)).obj (T.windowDirected.toIdems.proj (r, v))) ≅
      (toDerivedCategory' L).obj (T.toIdems.proj v) :=
  Idems.derivedTensorProjIso (E := T.windowDirected.toIdems) (N := colsB L)
    ((r, v) : Fin 3 × T.V) (T.colsIncl r v) (T.colsRetr r v) (T.colsIncl_colsRetr r v)
    (T.colsRetr_colsIncl r v)

end VertexData

/-! ### The left dual of a matrix substitution on vertex projectives -/

end GorensteinSymmetry.Part4

namespace GorensteinSymmetry.Part23.DGMatrixSubst

open Part4 DirectedStructure

universe u

variable {k : Type u} [Field k] {T : FreeGradedQuiverDGA k} (S : DGMatrixSubst T)

/-- The vertex idempotents of a free graded quiver dg algebra. -/
abbrev vtx (T : FreeGradedQuiverDGA k) : Idems T.toDGA :=
  (FreeGradedQuiverPathData.vertexData T).toIdems

/-- The free module `⨁_{α} e_{α.1} T` over the copy indices at `v`. -/
abbrev dualFree (v : T.V) : DifferentialGradedModule.{u, u, u} T.toDGA :=
  finitePiDGModule (fun α : CopyIdx T S.mult v ↦ (vtx T).proj α.1)

/-- The inclusion of `⨁_{α} e_{α.1} T` as `e_v P_T^∨`, through the basis elements. -/
def dualIncl (v : T.V) : S.dualFree v ⟶ S.P_T_dual.rightModule :=
  ∑ α, piProj _ α ≫ (vtx T).projHom α.1 (S.basisElemDual v α) (S.basisElemDual_mem_zero v α)
    (S.basisElemDual_d v α)

/-- The retraction of `P_T^∨` onto the coordinates at `v`. -/
def dualRetr (v : T.V) : S.P_T_dual.rightModule ⟶ S.dualFree v where
  toFun :=
    { toFun := fun y ↦ (fun α ↦ ⟨((show DualCarrier S from y) v α).1, by
          rw [mem_fix_iff]; exact ((show DualCarrier S from y) v α).2⟩ :
        Π α : CopyIdx T S.mult v, ((vtx T).proj α.1).M)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_smul _ _ := rfl
  map_grading _ _ hy α := hy v α
  map_d := rfl

lemma dualIncl_apply (v : T.V) (y : (S.dualFree v).M) (w : T.V) (γ : CopyIdx T S.mult w) :
    (((show DualCarrier S from (S.dualIncl v).toFun y) w γ) : T.toDGA.A) =
      ∑ α, (S.basisElemDual v α w γ).1 * ((show Π α : CopyIdx T S.mult v, ((vtx T).proj α.1).M
        from y) α).1 := by
  rw [dualIncl, sum_toFun_apply]
  change ((∑ α, (show DualCarrier S from ((vtx T).projHom (X := S.P_T_dual.rightModule) α.1
    (S.basisElemDual v α) (S.basisElemDual_mem_zero v α) (S.basisElemDual_d v α)).toFun
    ((show Π α : CopyIdx T S.mult v, ((vtx T).proj α.1).M from y) α))) w γ).1 = _
  rw [Finset.sum_apply, Finset.sum_apply, Submodule.coe_sum]
  rfl

lemma dualIncl_dualRetr (v : T.V) : S.dualIncl v ≫ S.dualRetr v = 𝟙 _ := by
  refine Hom.ext (LinearMap.ext fun y ↦ ?_)
  funext α
  apply Subtype.ext
  change (((show DualCarrier S from (S.dualIncl v).toFun y) v α) : T.toDGA.A) = _
  rw [dualIncl_apply, Finset.sum_eq_single α, basisElemDual_apply_self]
  · exact (mem_fix_iff ((vtx T).leftMul α.1) _).1
      ((show Π α : CopyIdx T S.mult v, ((vtx T).proj α.1).M from y) α).2
  · intro β _ hβ
    have hne : (⟨v, α⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, β⟩ := fun h ↦ hβ (by cases h; rfl)
    rw [S.basisElemDual_apply_ne hne]; exact zero_mul _
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dualRetr_dualIncl (v : T.V) :
    S.dualRetr v ≫ S.dualIncl v = (vtx T).act S.P_T_dual v := by
  refine Hom.ext (LinearMap.ext fun y ↦ ?_)
  erw [Idems.act_apply, leftActionTotal_mkBimoduleOfLeftModule]
  funext w γ
  apply Subtype.ext
  change (((show DualCarrier S from (S.dualIncl v).toFun ((S.dualRetr v).toFun y)) w γ) :
    T.toDGA.A) = ∑ u : T.V, ∑ β : CopyIdx T S.mult u,
      S.toMatrixRep.evalEntry w u γ β (PathAlg.e v) * ((show DualCarrier S from y) u β).1
  rw [dualIncl_apply]
  by_cases hw : v = w
  · subst hw
    rw [Finset.sum_eq_single γ, basisElemDual_apply_self, Finset.sum_eq_single v,
      Finset.sum_eq_single γ]
    · rw [MatrixRep.evalEntry_e]; simp; rfl
    · intro β _ hβ
      rw [MatrixRep.evalEntry_e]; simp [Ne.symm hβ]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [MatrixRep.evalEntry_e]; simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro β _ hβ
      have hne : (⟨v, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, β⟩ := fun h ↦ hβ (by cases h; rfl)
      rw [S.basisElemDual_apply_ne hne]; exact zero_mul _
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro u _
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [MatrixRep.evalEntry_e]; simp [hw]
    · intro α _
      have hne : (⟨w, γ⟩ : Σ u, CopyIdx T S.mult u) ≠ ⟨v, α⟩ :=
        fun h ↦ hw (congrArg Sigma.fst h).symm
      rw [S.basisElemDual_apply_ne hne]; exact zero_mul _

/-- **`g(e_v T) ≅ ⨁_{α} e_{α.1} T`.** -/
def dualProjIso (v : T.V) :
    (derivedTensorFunctor S.P_T_dual).obj ((toDerivedCategory' T.toDGA).obj ((vtx T).proj v)) ≅
      ⨁ fun α : CopyIdx T S.mult v ↦ (toDerivedCategory' T.toDGA).obj ((vtx T).proj α.1) :=
  Idems.derivedTensorProjIso (E := vtx T) (N := S.P_T_dual) (v : T.V) (S.dualIncl v)
      (S.dualRetr v) (S.dualIncl_dualRetr v) (S.dualRetr_dualIncl v) ≪≫
    (toDerivedFinitePiIso _).symm

end GorensteinSymmetry.Part23.DGMatrixSubst
