module

public import GorensteinSymmetry.Part4.CoRoof
public import GorensteinSymmetry.Part4.VertexValues
public import GorensteinSymmetry.Part4.WindowSecondAssembly

/-! # Vertex modules come from compact window modules

For the final algebra `L` and its window `B`, every vertex module `e_i L` is `g π(K)` for a
compact `K ∈ D(B)`. The free values `g π(e_{(0, v)} B) ≅ ⨁_{α} e_{α.1} L` have multiplicity one
at `p` and `z_v + δ_{v i}` elsewhere, and the essential image of `g π` on compact objects is
closed under cones. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

open Part23 Part1 DirectedStructure

universe u

variable {k : Type u} [Field k] (D : RelationBlockData k)

attribute [local instance] Part5.hasFiniteBiproducts_derivedCategory'

/-- The composite left adjoint `g π : D(B) ⥤ D(L)`. -/
abbrev gpi : derivedCategory' (Window.dga D.L.toDGA) ⥤ derivedCategory' D.L.toDGA :=
  derivedTensorFunctor (colsB D.L.toDGA) ⋙ substG D

/-- The composite right adjoint `j f : D(L) ⥤ D(B)`. -/
abbrev jf : derivedCategory' D.L.toDGA ⥤ derivedCategory' (Window.dga D.L.toDGA) :=
  substF D ⋙ jFun D.L.toDGA

/-- The composite adjunction `g π ⊣ j f`. -/
def adjGpi : gpi D ⊣ jf D := (adjπ D.L.toDGA).comp D.S_L.derivedAdj

/-- `j f` is fully faithful. -/
def ffJf : (jf D).FullyFaithful :=
  have := isIso_adjπ_counit D.L_deg_ge
  D.fullyFaithful_L.comp (adjπ D.L.toDGA).fullyFaithfulROfIsIsoCounit

/-- The vertex module `e_v L`. -/
abbrev vtxL (v : Vertex) : derivedCategory' D.L.toDGA :=
  (toDerivedCategory' D.L.toDGA).obj ((DGMatrixSubst.vtx D.L).proj v)

lemma mult_p (i : Vertex) : D.S_L.mult .p i = 1 := by
  change multMatrix m₀ .p i = 1
  rw [multMatrix_eq]
  simp [zCount]

lemma mult_ne (v : Vertex) (hv : v ≠ .p) (i : Vertex) :
    D.S_L.mult v i = zCount m₀ v + if v = i then 1 else 0 := by
  change multMatrix m₀ v i = _
  rw [multMatrix_eq]
  simp [hv]

/-- **Every vertex module is `g π` of a compact window module.** -/
theorem inEssImCompact_vtxL (i : Vertex) : InEssImCompact (gpi D) (vtxL D i) := by
  refine InEssImCompact.vertex (adjGpi D) (ffJf D) (testFamily D) (isCompactObject_testFamily D)
    (isZero_testFamily D) (exists_testFamily_iso D) .p (vtxL D) D.S_L.mult (zCount m₀) (mult_p D)
    (mult_ne D) (fun v ↦ ?_) i
  let T := FreeGradedQuiverPathData.vertexData D.L
  exact ⟨_, IsCell.isCompactObject_proj (E := T.windowDirected.toIdems) ((0, v) : Fin 3 × Vertex),
    ⟨(substG D).mapIso (T.colsProjIso 0 v) ≪≫ D.S_L.dualProjIso v⟩⟩

end GorensteinSymmetry.Part4
