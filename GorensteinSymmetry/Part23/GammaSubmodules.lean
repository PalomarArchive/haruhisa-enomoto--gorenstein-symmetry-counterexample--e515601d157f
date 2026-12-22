module

public import GorensteinSymmetry.Part23.ProjectiveSubstitution
public import Mathlib.RingTheory.Finiteness.Defs

/-! # Substituted images of submodules of projective bimodules -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {E : VertexIdempotents k A} {m : ℕ}

/-- Every finite bimodule is the quotient of a finite sum of elementary projectives. -/
theorem ProjBimod.exists_surjective (E : VertexIdempotents k A) (M : Type u)
    [AddCommGroup M] [Module (EnvAlg k A) M] [Module.Finite (EnvAlg k A) M] :
    ∃ S : ProjSpec, ∃ p : ProjBimod E S →ₗ[EnvAlg k A] M, Function.Surjective p := by
  obtain ⟨n, z, hz⟩ := Module.Finite.exists_fin (R := EnvAlg k A) (M := M)
  let S : ProjSpec := { Idx := Fin n × Vertex × Vertex, src := fun s ↦ s.2.1, tgt := fun s ↦ s.2.2 }
  let p : ProjBimod E S →ₗ[EnvAlg k A] M := {
    toFun x := ∑ s : Fin n × Vertex × Vertex, (x s).1 • z s.1
    map_add' x y := by simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
    map_smul' a x := by simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, mul_smul,
      RingHom.id_apply, Finset.smul_sum] }
  refine ⟨S, p, LinearMap.range_eq_top.mp ?_⟩
  apply top_unique
  rw [← hz]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let x : ProjBimod E S := fun s ↦ if s.1 = i then E.elemProjGen s.2.1 s.2.2 else 0
  refine ⟨x, ?_⟩
  change (∑ s : Fin n × Vertex × Vertex, (x s).1 • z s.1) = z i
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [x, ite_eq_left rfl, VertexIdempotents.elemProjGen]
    rw [Fintype.sum_prod_type]
    calc
      _ = (∑ a : Vertex, ∑ b : Vertex, E.ePair a b) • z i := by simp_rw [Finset.sum_smul]
      _ = _ := by rw [E.sum_ePair, one_smul]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro s _
    change (x (j, s)).1 • z j = 0
    have h : x (j, s) = 0 := ite_eq_right hj
    rw [h]
    exact zero_smul (EnvAlg k A) (z j)
  · simp

namespace MatrixSubst

variable (F : MatrixSubst E m) {T : ProjSpec}

theorem gammaMap_zero (S T : ProjSpec) :
    F.gammaMap (0 : ProjBimod E S →ₗ[EnvAlg k A] ProjBimod E T) = 0 := by
  have h : ProjMat.ofLinearMap (0 : ProjBimod E S →ₗ[EnvAlg k A] ProjBimod E T) = 0 := by
    ext s t
    rfl
  have h' : F.gammaMat (0 : ProjMat E S T) = 0 := by
    ext s t
    change F.gammaEnv 0 (gammaCoord s) (gammaCoord t) = 0
    rw [map_zero]
    rfl
  rw [gammaMap, h, h', ProjMat.toLinearMap_zero]

/-- The image of a submodule after substitution, computed inside the
substituted ambient projective bimodule. -/
def gammaSubmodule (J : Submodule (EnvAlg k A) (ProjBimod E T)) :
    Submodule (EnvAlg k A) (ProjBimod E (T.gamma m)) :=
  ⨆ (S : ProjSpec) (f : ProjBimod E S →ₗ[EnvAlg k A] J), LinearMap.range (F.gammaMap (J.subtype.comp f))

/-- The image can be computed using any projective presentation of the submodule. -/
theorem gammaSubmodule_eq_range {J : Submodule (EnvAlg k A) (ProjBimod E T)}
    {S : ProjSpec} (p : ProjBimod E S →ₗ[EnvAlg k A] J) (hp : Function.Surjective p) :
    F.gammaSubmodule J = LinearMap.range (F.gammaMap (J.subtype.comp p)) := by
  unfold gammaSubmodule
  refine le_antisymm (iSup_le fun L ↦ iSup_le fun f ↦ ?_)
    (le_iSup_of_le S (le_iSup (fun f ↦ LinearMap.range (F.gammaMap (J.subtype.comp f))) p))
  obtain ⟨g, hg⟩ := ProjBimod.lift_surj p hp f
  rw [← hg, ← LinearMap.comp_assoc, F.gammaMap_comp]
  exact LinearMap.range_comp_le_range _ _

/-- Substituted images are monotone under inclusion of submodules. -/
def gammaSubmoduleOrderHom : Submodule (EnvAlg k A) (ProjBimod E T) →o
    Submodule (EnvAlg k A) (ProjBimod E (T.gamma m)) where
  toFun := F.gammaSubmodule
  monotone' := by
    intro J L h
    unfold gammaSubmodule
    refine iSup_le fun S ↦ iSup_le fun f ↦ ?_
    have he : L.subtype.comp ((Submodule.inclusion h).comp f) = J.subtype.comp f := rfl
    rw [← he]
    exact le_iSup_of_le S (le_iSup (fun g ↦ LinearMap.range (F.gammaMap (L.subtype.comp g))) _)

/-- A substituted image lies in the kernel of a substituted differential
when the original submodule lies in the kernel of the differential. -/
theorem gammaSubmodule_le_ker {U : ProjSpec}
    (d : ProjBimod E T →ₗ[EnvAlg k A] ProjBimod E U)
    {J : Submodule (EnvAlg k A) (ProjBimod E T)} (hJ : J ≤ LinearMap.ker d) :
    F.gammaSubmodule J ≤ LinearMap.ker (F.gammaMap d) := by
  unfold gammaSubmodule
  refine iSup_le fun S ↦ iSup_le fun f ↦ ?_
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  have hcomp : d.comp (J.subtype.comp f) = 0 := LinearMap.ext fun x ↦ LinearMap.mem_ker.mp (hJ (f x).2)
  change ((F.gammaMap d).comp (F.gammaMap (J.subtype.comp f))) x = 0
  rw [← F.gammaMap_comp, hcomp, F.gammaMap_zero, LinearMap.zero_apply]

end MatrixSubst

end GorensteinSymmetry.Part23
