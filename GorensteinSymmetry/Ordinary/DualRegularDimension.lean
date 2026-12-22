module

public import GorensteinSymmetry.Statement
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Field duality and regular injective dimensions

For a finite-dimensional `k`-algebra `R` and a finite-dimensional left `R`-module `M`,
the `k`-linear dual `DualMod k R M` is a left `Rᵐᵒᵖ`-module satisfying

  `HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (DualMod k R M)) n ↔`
  `  HasProjectiveDimensionLE (ModuleCat.of R M) n`.

Specializing to the regular bimodule and its dual yields both regular-dimension
identifications:
* `id(_R R) ≤ n ↔ pd(DR_R) ≤ n`,
* `id(R_R) ≤ n ↔ pd(_R DR) ≤ n`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped MulOpposite

namespace GorensteinSymmetry.Ordinary

universe u

/-- The `k`-linear dual of a left `R`-module `M`, equipped with its canonical left
`Rᵐᵒᵖ`-module structure `(op r • φ) m = φ (r • m)`. Wrapped as a one-field structure
to avoid typeclass diamonds on `M →ₗ[k] k`. -/
structure DualMod (k : Type u) [Field k] (R : Type u) [Ring R] [Algebra k R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] : Type u where
  toLinearMap : M →ₗ[k] k

namespace DualMod

variable {k : Type u} [Field k] {R : Type u} [Ring R] [Algebra k R]
variable {M N P : Type u}
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
  [AddCommGroup P] [Module R P] [Module k P] [IsScalarTower k R P]

@[ext] lemma ext {φ ψ : DualMod k R M} (h : φ.toLinearMap = ψ.toLinearMap) : φ = ψ := by
  cases φ; cases ψ; exact congrArg mk h

instance : AddCommGroup (DualMod k R M) :=
  Equiv.addCommGroup
    { toFun := DualMod.toLinearMap
      invFun := DualMod.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] lemma toLinearMap_zero : (0 : DualMod k R M).toLinearMap = 0 := rfl
@[simp] lemma toLinearMap_add (φ ψ : DualMod k R M) :
    (φ + ψ).toLinearMap = φ.toLinearMap + ψ.toLinearMap := rfl
@[simp] lemma toLinearMap_neg (φ : DualMod k R M) : (-φ).toLinearMap = -φ.toLinearMap := rfl
@[simp] lemma toLinearMap_sub (φ ψ : DualMod k R M) :
    (φ - ψ).toLinearMap = φ.toLinearMap - ψ.toLinearMap := rfl

instance : Module k (DualMod k R M) where
  smul c φ := ⟨c • φ.toLinearMap⟩
  one_smul φ := ext (one_smul k φ.toLinearMap)
  mul_smul c₁ c₂ φ := ext (mul_smul c₁ c₂ φ.toLinearMap)
  smul_zero c := ext (smul_zero c)
  smul_add c φ ψ := ext (smul_add c φ.toLinearMap ψ.toLinearMap)
  add_smul c₁ c₂ φ := ext (add_smul c₁ c₂ φ.toLinearMap)
  zero_smul φ := ext (zero_smul k φ.toLinearMap)

/-- The `k`-linear equivalence identifying `DualMod k R M` with `Module.Dual k M`. -/
def toDualEquiv : DualMod k R M ≃ₗ[k] Module.Dual k M where
  toFun := DualMod.toLinearMap
  invFun := DualMod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [FiniteDimensional k M] : FiniteDimensional k (DualMod k R M) :=
  LinearEquiv.finiteDimensional toDualEquiv.symm

instance : Module Rᵐᵒᵖ (DualMod k R M) where
  smul r φ := ⟨{
    toFun := fun m ↦ φ.toLinearMap (r.unop • m)
    map_add' := fun m₁ m₂ ↦ by rw [smul_add, map_add]
    map_smul' := fun c m ↦ by
      change φ.toLinearMap (r.unop • (c • m)) = c • φ.toLinearMap (r.unop • m)
      have hcomm : r.unop • (c • m) = c • (r.unop • m) := by
        rw [← algebraMap_smul R c m, ← algebraMap_smul R c (r.unop • m),
          smul_smul, smul_smul, Algebra.commutes]
      rw [hcomm, map_smul]
  }⟩
  one_smul φ := ext <| LinearMap.ext fun m ↦ by change φ.toLinearMap ((1 : R) • m) = _; rw [one_smul]
  mul_smul r s φ := ext <| LinearMap.ext fun m ↦ by
    change φ.toLinearMap ((s.unop * r.unop) • m) = φ.toLinearMap (s.unop • (r.unop • m))
    rw [mul_smul]
  smul_zero r := ext <| LinearMap.ext fun _ ↦ rfl
  smul_add r φ ψ := ext <| LinearMap.ext fun _ ↦ rfl
  add_smul r s φ := ext <| LinearMap.ext fun m ↦ by
    change φ.toLinearMap ((r.unop + s.unop) • m) = _
    rw [add_smul, map_add]; rfl
  zero_smul φ := ext <| LinearMap.ext fun m ↦ by
    change φ.toLinearMap ((0 : R) • m) = 0
    rw [zero_smul, map_zero]

@[simp] lemma smul_apply (r : Rᵐᵒᵖ) (φ : DualMod k R M) (m : M) :
    (r • φ).toLinearMap m = φ.toLinearMap (r.unop • m) := rfl

instance : IsScalarTower k Rᵐᵒᵖ (DualMod k R M) where
  smul_assoc c r φ := ext <| LinearMap.ext fun m ↦ by
    change φ.toLinearMap ((c • r.unop) • m) = c • φ.toLinearMap (r.unop • m)
    rw [smul_assoc, map_smul]

/-- Contravariant action of `DualMod k R` on `R`-linear maps. -/
def map (k : Type u) [Field k] [Algebra k R]
    [Module k M] [IsScalarTower k R M] [Module k N] [IsScalarTower k R N]
    (f : M →ₗ[R] N) : DualMod k R N →ₗ[Rᵐᵒᵖ] DualMod k R M where
  toFun ψ := ⟨ψ.toLinearMap.comp (f.restrictScalars k)⟩
  map_add' _ _ := ext <| LinearMap.ext fun _ ↦ rfl
  map_smul' r ψ := ext <| LinearMap.ext fun m ↦ by
    change ψ.toLinearMap (r.unop • f m) = ψ.toLinearMap (f (r.unop • m))
    rw [f.map_smul]

@[simp] lemma map_apply (f : M →ₗ[R] N) (ψ : DualMod k R N) (m : M) :
    (map k f ψ).toLinearMap m = ψ.toLinearMap (f m) := rfl

lemma map_injective_of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Injective (map k f) := by
  intro ψ₁ ψ₂ h
  ext n
  obtain ⟨m, rfl⟩ := hf n
  exact congrArg (fun ξ : DualMod k R M ↦ ξ.toLinearMap m) h

lemma map_surjective_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Surjective (map k f) := by
  intro φ
  let fK : M →ₗ[k] N := f.restrictScalars k
  have hfK : Function.Injective fK := hf
  let rng : Submodule k N := LinearMap.range fK
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl rng
  let e : M ≃ₗ[k] rng := LinearEquiv.ofInjective fK hfK
  let ψK : N →ₗ[k] k := (φ.toLinearMap.comp e.symm.toLinearMap).comp (rng.projectionOnto W hW)
  refine ⟨⟨ψK⟩, ext <| LinearMap.ext fun m ↦ ?_⟩
  change φ.toLinearMap (e.symm (rng.projectionOnto W hW (fK m))) = φ.toLinearMap m
  have hmem : fK m ∈ rng := ⟨m, rfl⟩
  have hproj : rng.projectionOnto W hW (fK m) = ⟨fK m, hmem⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨fK m, hmem⟩
  rw [hproj]
  have he : e.symm ⟨fK m, hmem⟩ = m := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [he]

/-- Exactness of `k`-dualization on a short exact sequence of `R`-modules. -/
lemma shortExact_dual {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ y : N, g y = 0 ↔ ∃ x : M, f x = y) :
    (ShortComplex.mk
      (ModuleCat.ofHom (map k g))
      (ModuleCat.ofHom (map k f))
      (by
        ext ψ m
        change ψ.toLinearMap (g (f m)) = 0
        have h0 : g (f m) = 0 := (hex (f m)).mpr ⟨m, rfl⟩
        rw [h0, map_zero])).ShortExact := by
  refine
    { exact := ?_
      mono_f := (ModuleCat.mono_iff_injective _).mpr (map_injective_of_surjective hg)
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (map_surjective_of_injective hf) }
  rw [ShortComplex.moduleCat_exact_iff]
  intro ψ hψ
  have hker : LinearMap.ker (g.restrictScalars k) ≤ LinearMap.ker ψ.toLinearMap := by
    intro y hy
    obtain ⟨x, rfl⟩ := (hex y).mp hy
    exact congrArg (fun ξ : DualMod k R M ↦ ξ.toLinearMap x) hψ
  let gK : N →ₗ[k] P := g.restrictScalars k
  have hgK : Function.Surjective gK := hg
  let ξK : P →ₗ[k] k :=
    (Submodule.liftQ (LinearMap.ker gK) ψ.toLinearMap hker).comp
      (gK.quotKerEquivOfSurjective hgK).symm.toLinearMap
  refine ⟨⟨ξK⟩, ext <| LinearMap.ext fun y ↦ ?_⟩
  change Submodule.liftQ (LinearMap.ker gK) ψ.toLinearMap hker
    ((gK.quotKerEquivOfSurjective hgK).symm (gK y)) = ψ.toLinearMap y
  have hq : (gK.quotKerEquivOfSurjective hgK).symm (gK y) = Submodule.Quotient.mk y := by
    apply (gK.quotKerEquivOfSurjective hgK).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [hq, Submodule.liftQ_apply]

/-- The dual of the regular left `R`-module `R` is an injective left `Rᵐᵒᵖ`-module. -/
lemma injective_dualMod_regular :
    Injective (ModuleCat.of Rᵐᵒᵖ (DualMod k R R)) := by
  refine ⟨fun {A B} f g hmono ↦ ?_⟩
  have hginj : Function.Injective g.hom := (ModuleCat.mono_iff_injective g).mp hmono
  let _ : Module k A := Module.compHom A (algebraMap k Rᵐᵒᵖ)
  let _ : Module k B := Module.compHom B (algebraMap k Rᵐᵒᵖ)
  have : IsScalarTower k Rᵐᵒᵖ A :=
    { smul_assoc := fun c r a ↦ by
        rw [Algebra.smul_def, mul_smul]; rfl }
  have : IsScalarTower k Rᵐᵒᵖ B :=
    { smul_assoc := fun c r b ↦ by
        rw [Algebra.smul_def, mul_smul]; rfl }
  let gK : A →ₗ[k] B := g.hom.restrictScalars k
  let f1 : A →ₗ[k] k :=
    { toFun := fun a ↦ (f.hom a).toLinearMap (1 : R)
      map_add' := fun a₁ a₂ ↦ by simp
      map_smul' := fun c a ↦ by
        change (f.hom (algebraMap k Rᵐᵒᵖ c • a)).toLinearMap 1 = c • (f.hom a).toLinearMap 1
        rw [map_smul]
        change (f.hom a).toLinearMap (algebraMap k R c • (1 : R)) = c • (f.hom a).toLinearMap 1
        rw [algebraMap_smul, map_smul] }
  let rng : Submodule k B := LinearMap.range gK
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl rng
  let e : A ≃ₗ[k] rng := LinearEquiv.ofInjective gK hginj
  let h1 : B →ₗ[k] k := (f1.comp e.symm.toLinearMap).comp (rng.projectionOnto W hW)
  have hh1 : ∀ a : A, h1 (g.hom a) = f1 a := fun a ↦ by
    change f1 (e.symm (rng.projectionOnto W hW (gK a))) = f1 a
    have hmem : gK a ∈ rng := ⟨a, rfl⟩
    rw [Submodule.projectionOnto_apply_left hW ⟨gK a, hmem⟩]
    have he : e.symm ⟨gK a, hmem⟩ = a := by
      apply e.injective; rw [LinearEquiv.apply_symm_apply]; rfl
    rw [he]
  let liftHom : B →ₗ[Rᵐᵒᵖ] DualMod k R R :=
    { toFun := fun b ↦ ⟨{
        toFun := fun r ↦ h1 (MulOpposite.op r • b)
        map_add' := fun r₁ r₂ ↦ by
          change h1 (MulOpposite.op (r₁ + r₂) • b) = _
          rw [MulOpposite.op_add, add_smul, map_add]
        map_smul' := fun c r ↦ by
          change h1 (MulOpposite.op (c • r) • b) = c • h1 (MulOpposite.op r • b)
          have hsm : MulOpposite.op (c • r) = algebraMap k Rᵐᵒᵖ c * MulOpposite.op r := by
            apply MulOpposite.unop_injective
            simp [Algebra.smul_def, Algebra.commutes]
          rw [hsm, mul_smul]
          exact h1.map_smul c (MulOpposite.op r • b) }⟩
      map_add' := fun b₁ b₂ ↦ ext <| LinearMap.ext fun r ↦ by
        change h1 (MulOpposite.op r • (b₁ + b₂)) = _
        rw [smul_add, map_add]; rfl
      map_smul' := fun s b ↦ ext <| LinearMap.ext fun r ↦ by
        change h1 (MulOpposite.op r • (s • b)) = h1 (MulOpposite.op (s.unop * r) • b)
        rw [← mul_smul]
        have hmul : MulOpposite.op r * s = MulOpposite.op (s.unop * r) := by
          apply MulOpposite.unop_injective; rfl
        rw [hmul] }
  refine ⟨ModuleCat.ofHom liftHom, ?_⟩
  ext a r
  change h1 (MulOpposite.op r • g.hom a) = (f.hom a).toLinearMap r
  rw [← map_smul, hh1]
  change (f.hom (MulOpposite.op r • a)).toLinearMap 1 = (f.hom a).toLinearMap r
  rw [map_smul]
  change (f.hom a).toLinearMap (r • (1 : R)) = (f.hom a).toLinearMap r
  rw [smul_eq_mul, mul_one]

/-- The dual of a finite free `R`-module `Fin r → R` is isomorphic to `Fin r → DualMod k R R`. -/
def dualFinFreeEquiv (r : ℕ) :
    DualMod k R (Fin r → R) ≃ₗ[Rᵐᵒᵖ] (Fin r → DualMod k R R) where
  toFun φ i := map k (LinearMap.single R (fun _ : Fin r ↦ R) i) φ
  invFun v := ∑ i : Fin r, map k (LinearMap.proj i) (v i)
  left_inv φ := ext <| LinearMap.ext fun f ↦ by
    have hf : f = ∑ i : Fin r, LinearMap.single R (fun _ : Fin r ↦ R) i (f i) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hf]
    rw [map_sum]
    change (∑ i : Fin r, map k (LinearMap.proj i)
      (map k (LinearMap.single R (fun _ : Fin r ↦ R) i) φ)).toLinearMap f = _
    have hsum : ∀ (t : Finset (Fin r)) (g : Fin r → DualMod k R (Fin r → R)),
        (∑ i ∈ t, g i).toLinearMap f = ∑ i ∈ t, (g i).toLinearMap f := fun t g ↦ by
      rw [show (∑ i ∈ t, g i).toLinearMap = ∑ i ∈ t, (g i).toLinearMap from
        map_sum (toDualEquiv (k := k) (R := R) (M := Fin r → R)) g t, LinearMap.sum_apply]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  right_inv v := funext fun j ↦ ext <| LinearMap.ext fun x ↦ by
    have hsum : ∀ (t : Finset (Fin r)) (g : Fin r → DualMod k R (Fin r → R)),
        (∑ i ∈ t, g i).toLinearMap (LinearMap.single R (fun _ : Fin r ↦ R) j x) =
          ∑ i ∈ t, (g i).toLinearMap (LinearMap.single R (fun _ : Fin r ↦ R) j x) := fun t g ↦ by
      rw [show (∑ i ∈ t, g i).toLinearMap = ∑ i ∈ t, (g i).toLinearMap from
        map_sum (toDualEquiv (k := k) (R := R) (M := Fin r → R)) g t, LinearMap.sum_apply]
    change (∑ i : Fin r, map k (LinearMap.proj i) (v i)).toLinearMap
        (LinearMap.single R (fun _ : Fin r ↦ R) j x) = (v j).toLinearMap x
    rw [hsum, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  map_add' φ₁ φ₂ := funext fun i ↦ map_add _ φ₁ φ₂
  map_smul' s φ := funext fun i ↦ map_smul _ s φ

/-- A finite product of injective `Rᵐᵒᵖ`-modules is injective. -/
lemma injective_pi_dualMod_regular (r : ℕ) :
    Injective (ModuleCat.of Rᵐᵒᵖ (Fin r → DualMod k R R)) := by
  have : Injective (ModuleCat.of Rᵐᵒᵖ (DualMod k R R)) := injective_dualMod_regular
  refine ⟨fun {A B} f g hmono ↦ ?_⟩
  have hcoord : ∀ i : Fin r, ∃ h : B ⟶ ModuleCat.of Rᵐᵒᵖ (DualMod k R R),
      g ≫ h = f ≫ ModuleCat.ofHom
        (LinearMap.proj (R := Rᵐᵒᵖ) (φ := fun _ : Fin r ↦ DualMod k R R) i) :=
    fun i ↦ Injective.factors (f ≫ ModuleCat.ofHom (LinearMap.proj i)) g
  choose hi hhi using hcoord
  let liftHom : B →ₗ[Rᵐᵒᵖ] (Fin r → DualMod k R R) :=
    LinearMap.pi fun i ↦ (hi i).hom
  refine ⟨ModuleCat.ofHom liftHom, ?_⟩
  ext a i x
  have h1 := congrArg
    (fun ψ : A ⟶ ModuleCat.of Rᵐᵒᵖ (DualMod k R R) ↦ (ψ.hom a).toLinearMap x) (hhi i)
  exact h1

/-- The dual of a finite free `R`-module is an injective `Rᵐᵒᵖ`-module. -/
lemma injective_dualMod_finFree (r : ℕ) :
    Injective (ModuleCat.of Rᵐᵒᵖ (DualMod k R (Fin r → R))) :=
  Injective.of_iso (dualFinFreeEquiv (k := k) (R := R) r).symm.toModuleIso
    (injective_pi_dualMod_regular r)

/-- Every finite-dimensional left `R`-module has a surjection from a finite free `R`-module. -/
lemma exists_finFree_surjection [FiniteDimensional k M] :
    ∃ (r : ℕ) (π : (Fin r → R) →ₗ[R] M), Function.Surjective π := by
  let b := Module.finBasis k M
  let r := Module.finrank k M
  let π : (Fin r → R) →ₗ[R] M :=
    { toFun := fun f ↦ ∑ i : Fin r, f i • b i
      map_add' := fun f g ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a f ↦ by simp [Finset.smul_sum, mul_smul] }
  refine ⟨r, π, fun m ↦ ?_⟩
  refine ⟨fun i ↦ algebraMap k R (b.repr m i), ?_⟩
  change ∑ i : Fin r, algebraMap k R (b.repr m i) • b i = m
  simp_rw [algebraMap_smul]
  exact b.sum_repr m

/-- The dual of a finite-dimensional projective `R`-module is an injective `Rᵐᵒᵖ`-module. -/
lemma injective_dualMod_of_projective [FiniteDimensional k M]
    [Projective (ModuleCat.of R M)] :
    Injective (ModuleCat.of Rᵐᵒᵖ (DualMod k R M)) := by
  obtain ⟨r, π, hπ⟩ := exists_finFree_surjection (k := k) (R := R) (M := M)
  have : Epi (ModuleCat.ofHom π) := (ModuleCat.epi_iff_surjective _).mpr hπ
  let sec := Projective.factorThru (𝟙 (ModuleCat.of R M)) (ModuleCat.ofHom π)
  have hsec : sec ≫ ModuleCat.ofHom π = 𝟙 (ModuleCat.of R M) :=
    Projective.factorThru_comp (𝟙 (ModuleCat.of R M)) (ModuleCat.ofHom π)
  have hcomp : π.comp sec.hom = LinearMap.id := by
    ext x; exact congrArg (fun ψ : ModuleCat.of R M ⟶ ModuleCat.of R M ↦ ψ.hom x) hsec
  have hret : Retract (ModuleCat.of Rᵐᵒᵖ (DualMod k R M))
      (ModuleCat.of Rᵐᵒᵖ (DualMod k R (Fin r → R))) :=
    { i := ModuleCat.ofHom (map k π)
      r := ModuleCat.ofHom (map k sec.hom)
      retract := by
        ext φ m
        change φ.toLinearMap (π (sec.hom m)) = φ.toLinearMap m
        have h1 : π (sec.hom m) = m :=
          congrArg (fun ψ : M →ₗ[R] M ↦ ψ m) hcomp
        rw [h1] }
  have : Injective (ModuleCat.of Rᵐᵒᵖ (DualMod k R (Fin r → R))) := injective_dualMod_finFree r
  exact injective_iff_hasInjectiveDimensionLT_one.mpr (hret.hasInjectiveDimensionLT 1)

/-- If `DualMod k R M` is injective and `M` is finite-dimensional, then `M` is projective. -/
lemma projective_of_injective_dualMod [FiniteDimensional k M] [FiniteDimensional k R]
    [Injective (ModuleCat.of Rᵐᵒᵖ (DualMod k R M))] :
    Projective (ModuleCat.of R M) := by
  obtain ⟨r, π, hπ⟩ := exists_finFree_surjection (k := k) (R := R) (M := M)
  have : Mono (ModuleCat.ofHom (map k π)) :=
    (ModuleCat.mono_iff_injective _).mpr (map_injective_of_surjective hπ)
  obtain ⟨ret, hret⟩ := Injective.factors (𝟙 (ModuleCat.of Rᵐᵒᵖ (DualMod k R M)))
    (ModuleCat.ofHom (map k π))
  have hret_lin : ret.hom.comp (map k π) = LinearMap.id := by
    ext φ m
    exact congrArg
      (fun ψ : ModuleCat.of Rᵐᵒᵖ (DualMod k R M) ⟶ ModuleCat.of Rᵐᵒᵖ (DualMod k R M) ↦
        (ψ.hom φ).toLinearMap m) hret
  let evM : M ≃ₗ[k] Module.Dual k (Module.Dual k M) := Module.evalEquiv k M
  let evF : (Fin r → R) ≃ₗ[k] Module.Dual k (Module.Dual k (Fin r → R)) :=
    Module.evalEquiv k (Fin r → R)
  let retDualK : Module.Dual k (Fin r → R) →ₗ[k] Module.Dual k M :=
    (toDualEquiv.toLinearMap.comp (ret.hom.restrictScalars k)).comp toDualEquiv.symm.toLinearMap
  let secK : M →ₗ[k] (Fin r → R) :=
    evF.symm.toLinearMap.comp (retDualK.dualMap.comp evM.toLinearMap)
  have hsec_eval : ∀ (m : M) (ψ : DualMod k R (Fin r → R)),
      ψ.toLinearMap (secK m) = (ret.hom ψ).toLinearMap m := fun m ψ ↦ by
    have h1 : evF (secK m) ψ.toLinearMap = (retDualK.dualMap (evM m)) ψ.toLinearMap := by
      change evF (evF.symm (retDualK.dualMap (evM m))) ψ.toLinearMap =
        (retDualK.dualMap (evM m)) ψ.toLinearMap
      rw [LinearEquiv.apply_symm_apply]
    exact h1
  let sec : M →ₗ[R] (Fin r → R) :=
    { toFun := secK
      map_add' := secK.map_add
      map_smul' := fun a m ↦ by
        apply evF.injective
        ext ψK
        let ψ : DualMod k R (Fin r → R) := ⟨ψK⟩
        change ψ.toLinearMap (secK (a • m)) = ψ.toLinearMap (a • secK m)
        rw [hsec_eval (a • m) ψ]
        have h2 : ψ.toLinearMap (a • secK m) = (MulOpposite.op a • ψ).toLinearMap (secK m) := rfl
        rw [h2, hsec_eval m (MulOpposite.op a • ψ), ret.hom.map_smul]
        rfl }
  have hsec_comp : π.comp sec = LinearMap.id := by
    ext m
    apply evM.injective
    ext φK
    let φ : DualMod k R M := ⟨φK⟩
    change (map k π φ).toLinearMap (secK m) = φ.toLinearMap m
    rw [hsec_eval m (map k π φ)]
    have h1 := congrArg (fun ξ : DualMod k R M →ₗ[Rᵐᵒᵖ] DualMod k R M ↦ (ξ φ).toLinearMap m)
      hret_lin
    exact h1
  have hretM : Retract (ModuleCat.of R M) (ModuleCat.of R (Fin r → R)) :=
    { i := ModuleCat.ofHom sec
      r := ModuleCat.ofHom π
      retract := by
        ext m; exact congrArg (fun ψ : M →ₗ[R] M ↦ ψ m) hsec_comp }
  have : Projective (ModuleCat.of R (Fin r → R)) :=
    ModuleCat.projective_of_free (Pi.basisFun R (Fin r))
  exact projective_iff_hasProjectiveDimensionLT_one.mpr (hretM.hasProjectiveDimensionLT 1)

/-- **Main duality equivalence for homological dimension.**
For any finite-dimensional `k`-algebra `R` and any finite-dimensional left `R`-module `M`,
the injective dimension of `DualMod k R M` over `Rᵐᵒᵖ` equals the projective dimension of `M`
over `R`. -/
theorem hasInjectiveDimensionLE_dualMod_iff [FiniteDimensional k R] :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
      [FiniteDimensional k M],
      HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (DualMod k R M)) n ↔
        HasProjectiveDimensionLE (ModuleCat.of R M) n
  | 0, M, _, _, _, _, _ => by
    rw [← injective_iff_hasInjectiveDimensionLE_zero, ← projective_iff_hasProjectiveDimensionLE_zero]
    exact ⟨fun _ ↦ projective_of_injective_dualMod (k := k) (R := R) (M := M),
           fun _ ↦ injective_dualMod_of_projective (k := k) (R := R) (M := M)⟩
  | n + 1, M, _, _, _, _, _ => by
    obtain ⟨r, π, hπ⟩ := exists_finFree_surjection (k := k) (R := R) (M := M)
    let K := LinearMap.ker π
    have hKfin : FiniteDimensional k ↥K :=
      Submodule.finiteDimensional_of_le (le_top : (K.restrictScalars k) ≤ ⊤)
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom π) (by
        ext x; exact x.property)
    have hS : S.ShortExact :=
      { exact := by
          rw [ShortComplex.moduleCat_exact_iff]
          intro x hx; exact ⟨⟨x, hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr hπ }
    have hProjF : Projective S.X₂ :=
      ModuleCat.projective_of_free (Pi.basisFun R (Fin r))
    have hSD : (ShortComplex.mk
        (ModuleCat.ofHom (map k π))
        (ModuleCat.ofHom (map k K.subtype))
        (by
          ext ψ x
          change ψ.toLinearMap (π x.val) = 0
          rw [x.property, map_zero])).ShortExact :=
      shortExact_dual (k := k) (R := R) Subtype.val_injective hπ (fun y ↦
        ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩)
    have hInjDF : Injective (ModuleCat.of Rᵐᵒᵖ (DualMod k R (Fin r → R))) :=
      injective_dualMod_finFree r
    have h1 : HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (DualMod k R M)) (n + 1) ↔
        HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (DualMod k R ↥K)) n :=
      (hSD.hasInjectiveDimensionLT_X₃_iff n hInjDF).symm
    have h2 : HasProjectiveDimensionLE (ModuleCat.of R M) (n + 1) ↔
        HasProjectiveDimensionLE (ModuleCat.of R ↥K) n :=
      hS.hasProjectiveDimensionLT_X₃_iff n hProjF
    rw [h1, h2]
    exact hasInjectiveDimensionLE_dualMod_iff n ↥K

end DualMod

section RegularSides

variable (k : Type u) [Field k] (R : Type u) [Ring R] [Algebra k R]

/-- The `k`-linear dual `DR` as a right `R`-module (i.e. left `Rᵐᵒᵖ`-module) with
`(op r • φ) x = φ (r * x)`. This is literally `DualMod k R R`. -/
abbrev DualRegRight : Type u := DualMod k R R

/-- The `k`-linear dual `DR` as a left `R`-module with `(r • φ) x = φ (x * r)`. -/
structure DualRegLeft : Type u where
  toLinearMap : R →ₗ[k] k

namespace DualRegLeft

variable {k R}

@[ext] lemma ext {φ ψ : DualRegLeft k R} (h : φ.toLinearMap = ψ.toLinearMap) : φ = ψ := by
  cases φ; cases ψ; exact congrArg mk h

instance : AddCommGroup (DualRegLeft k R) :=
  Equiv.addCommGroup
    { toFun := DualRegLeft.toLinearMap
      invFun := DualRegLeft.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance : Module k (DualRegLeft k R) where
  smul c φ := ⟨c • φ.toLinearMap⟩
  one_smul φ := ext (one_smul k φ.toLinearMap)
  mul_smul c₁ c₂ φ := ext (mul_smul c₁ c₂ φ.toLinearMap)
  smul_zero c := ext (smul_zero c)
  smul_add c φ ψ := ext (smul_add c φ.toLinearMap ψ.toLinearMap)
  add_smul c₁ c₂ φ := ext (add_smul c₁ c₂ φ.toLinearMap)
  zero_smul φ := ext (zero_smul k φ.toLinearMap)

/-- `k`-linear equivalence between `DualRegLeft k R` and `Module.Dual k R`. -/
def toDualEquiv : DualRegLeft k R ≃ₗ[k] Module.Dual k R where
  toFun := DualRegLeft.toLinearMap
  invFun := DualRegLeft.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [FiniteDimensional k R] : FiniteDimensional k (DualRegLeft k R) :=
  LinearEquiv.finiteDimensional toDualEquiv.symm

instance : Module R (DualRegLeft k R) where
  smul r φ := ⟨{
    toFun := fun x ↦ φ.toLinearMap (x * r)
    map_add' := fun x y ↦ by rw [add_mul, map_add]
    map_smul' := fun c x ↦ by
      change φ.toLinearMap ((c • x) * r) = c • φ.toLinearMap (x * r)
      rw [smul_mul_assoc, map_smul]
  }⟩
  one_smul φ := ext <| LinearMap.ext fun x ↦ by change φ.toLinearMap (x * 1) = _; rw [mul_one]
  mul_smul r s φ := ext <| LinearMap.ext fun x ↦ by
    change φ.toLinearMap (x * (r * s)) = φ.toLinearMap ((x * r) * s)
    rw [mul_assoc]
  smul_zero r := ext <| LinearMap.ext fun _ ↦ rfl
  smul_add r φ ψ := ext <| LinearMap.ext fun _ ↦ rfl
  add_smul r s φ := ext <| LinearMap.ext fun x ↦ by
    change φ.toLinearMap (x * (r + s)) = _; rw [mul_add, map_add]; rfl
  zero_smul φ := ext <| LinearMap.ext fun x ↦ by
    change φ.toLinearMap (x * 0) = 0; rw [mul_zero, map_zero]

instance : IsScalarTower k R (DualRegLeft k R) where
  smul_assoc c r φ := ext <| LinearMap.ext fun x ↦ by
    change φ.toLinearMap (x * (c • r)) = c • φ.toLinearMap (x * r)
    rw [mul_smul_comm, map_smul]

/-- Evaluation identifies `DualMod k R (DualRegLeft k R)` with the right regular module `Rᵐᵒᵖ`. -/
def doubleDualIso [FiniteDimensional k R] :
    ModuleCat.of Rᵐᵒᵖ (DualMod k R (DualRegLeft k R)) ≅ ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ := by
  let ev : R ≃ₗ[k] Module.Dual k (Module.Dual k R) := Module.evalEquiv k R
  let fwdK : Rᵐᵒᵖ ≃ₗ[k] DualMod k R (DualRegLeft k R) :=
    { toFun := fun x ↦ ⟨{
        toFun := fun φ ↦ φ.toLinearMap x.unop
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }⟩
      invFun := fun ξ ↦ MulOpposite.op (ev.symm (ξ.toLinearMap.comp toDualEquiv.symm.toLinearMap))
      left_inv := fun x ↦ by
        apply MulOpposite.unop_injective
        apply ev.injective
        have h := LinearEquiv.apply_symm_apply ev
          (({ toFun := fun φ : DualRegLeft k R ↦ φ.toLinearMap x.unop
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl } : DualRegLeft k R →ₗ[k] k).comp
            toDualEquiv.symm.toLinearMap)
        exact h
      right_inv := fun ξ ↦ DualMod.ext <| LinearMap.ext fun φ ↦ by
        change φ.toLinearMap (ev.symm (ξ.toLinearMap.comp toDualEquiv.symm.toLinearMap)) =
          ξ.toLinearMap φ
        have h := LinearEquiv.apply_symm_apply ev
          (ξ.toLinearMap.comp toDualEquiv.symm.toLinearMap)
        exact congrArg (fun f : Module.Dual k (Module.Dual k R) ↦ f φ.toLinearMap) h
      map_add' := fun x y ↦ DualMod.ext <| LinearMap.ext fun φ ↦ map_add φ.toLinearMap x.unop y.unop
      map_smul' := fun c x ↦ DualMod.ext <| LinearMap.ext fun φ ↦ map_smul φ.toLinearMap c x.unop }
  let fwd : Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] DualMod k R (DualRegLeft k R) :=
    { fwdK with
      map_smul' := fun s x ↦ DualMod.ext <| LinearMap.ext fun φ ↦ by
        change φ.toLinearMap (x.unop * s.unop) = φ.toLinearMap (x.unop * s.unop)
        rfl }
  exact fwd.symm.toModuleIso

end DualRegLeft

/-- Right regular injective dimension equals left dual-regular projective dimension. -/
lemma hasInjectiveDimensionLE_rightRegular_iff {k : Type u} [Field k]
    {R : Type u} [Ring R] [Algebra k R] [FiniteDimensional k R] (n : ℕ) :
    HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) n ↔
      HasProjectiveDimensionLE (ModuleCat.of R (DualRegLeft k R)) n := by
  have h1 := DualMod.hasInjectiveDimensionLE_dualMod_iff (k := k) (R := R) n (DualRegLeft k R)
  have h2 : HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) n ↔
      HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (DualMod k R (DualRegLeft k R))) n :=
    ⟨fun _ ↦ hasInjectiveDimensionLT_of_iso (DualRegLeft.doubleDualIso (k := k) (R := R)).symm (n + 1),
     fun _ ↦ hasInjectiveDimensionLT_of_iso (DualRegLeft.doubleDualIso (k := k) (R := R)) (n + 1)⟩
  exact h2.trans h1

/-- Ring isomorphism `R ≃+* (Rᵐᵒᵖ)ᵐᵒᵖ`. -/
def opOpRingEquiv (R : Type u) [Ring R] : R ≃+* (Rᵐᵒᵖ)ᵐᵒᵖ where
  toFun r := MulOpposite.op (MulOpposite.op r)
  invFun r := r.unop.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- An equivalence of abelian categories with enough injectives preserves `HasInjectiveDimensionLE`. -/
lemma hasInjectiveDimensionLE_equiv_iff {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    (E : C ≌ D) [E.functor.Additive] :
    ∀ (n : ℕ) (X : C),
      HasInjectiveDimensionLE (E.functor.obj X) n ↔ HasInjectiveDimensionLE X n
  | 0, X => by
    rw [← injective_iff_hasInjectiveDimensionLE_zero, ← injective_iff_hasInjectiveDimensionLE_zero]
    constructor
    · intro h
      refine ⟨fun {A B} f g _ ↦ ?_⟩
      obtain ⟨h', hh'⟩ := Injective.factors (E.functor.map f) (E.functor.map g)
      refine ⟨E.functor.preimage h', E.functor.map_injective ?_⟩
      simpa using hh'
    · intro h
      refine ⟨fun {A B} f g _ ↦ ?_⟩
      obtain ⟨h', hh'⟩ := @Injective.factors C _ X h _ _
        (E.inverse.map f ≫ E.unitInv.app X) (E.inverse.map g) inferInstance
      refine ⟨E.counitInv.app B ≫ E.functor.map h', ?_⟩
      have hnat : g ≫ E.counitInv.app B = E.counitInv.app A ≫ E.functor.map (E.inverse.map g) :=
        E.counitInv.naturality g
      have hnatf : f ≫ E.counitInv.app (E.functor.obj X) =
          E.counitInv.app A ≫ E.functor.map (E.inverse.map f) :=
        E.counitInv.naturality f
      rw [← Category.assoc, hnat, Category.assoc, ← E.functor.map_comp, hh',
        E.functor.map_comp, ← Category.assoc, ← hnatf, Category.assoc]
      simp
  | n + 1, X => by
    obtain ⟨p⟩ := EnoughInjectives.presentation X
    let S : ShortComplex C := ShortComplex.mk p.f (cokernel.π p.f) (cokernel.condition p.f)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel p.f
        mono_f := p.mono
        epi_g := inferInstance }
    have hES : (S.map E.functor).ShortExact := hS.map_of_exact E.functor
    have hInjI : Injective p.J := p.injective
    have hInjEI : Injective (E.functor.obj p.J) :=
      (injective_iff_hasInjectiveDimensionLE_zero _).mpr
        ((hasInjectiveDimensionLE_equiv_iff E 0 p.J).mpr
          ((injective_iff_hasInjectiveDimensionLE_zero _).mp hInjI))
    have h1 : HasInjectiveDimensionLE (E.functor.obj X) (n + 1) ↔
        HasInjectiveDimensionLE (E.functor.obj S.X₃) n :=
      (hES.hasInjectiveDimensionLT_X₃_iff n hInjEI).symm
    have h2 : HasInjectiveDimensionLE X (n + 1) ↔ HasInjectiveDimensionLE S.X₃ n :=
      (hS.hasInjectiveDimensionLT_X₃_iff n hInjI).symm
    rw [h1, h2]
    exact hasInjectiveDimensionLE_equiv_iff E n S.X₃

/-- Equivalence `ModuleCat R ≌ ModuleCat (Rᵐᵒᵖ)ᵐᵒᵖ` via `opOpRingEquiv R`. -/
def opOpEquivModuleCat (R : Type u) [Ring R] :
    ModuleCat.{u} R ≌ ModuleCat.{u} (Rᵐᵒᵖ)ᵐᵒᵖ where
  functor := ModuleCat.restrictScalars (opOpRingEquiv R).symm.toRingHom
  inverse := ModuleCat.restrictScalars (opOpRingEquiv R).toRingHom
  unitIso := NatIso.ofComponents (fun _M ↦ LinearEquiv.toModuleIso
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun _M ↦ LinearEquiv.toModuleIso
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }) (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

/-- Left regular injective dimension equals right dual-regular projective dimension. -/
lemma hasInjectiveDimensionLE_leftRegular_iff {k : Type u} [Field k]
    {R : Type u} [Ring R] [Algebra k R] [FiniteDimensional k R] (n : ℕ) :
    HasInjectiveDimensionLE (ModuleCat.of R R) n ↔
      HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (DualRegRight k R)) n := by
  have hopp := hasInjectiveDimensionLE_rightRegular_iff (k := k) (R := Rᵐᵒᵖ) n
  let eDual : DualRegLeft k Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] DualRegRight k R :=
    { toFun := fun φ ↦ ⟨{
        toFun := fun r ↦ φ.toLinearMap (MulOpposite.op r)
        map_add' := fun r₁ r₂ ↦ map_add φ.toLinearMap _ _
        map_smul' := fun c r ↦ map_smul φ.toLinearMap c _ }⟩
      invFun := fun ψ ↦ ⟨{
        toFun := fun r ↦ ψ.toLinearMap r.unop
        map_add' := fun r₁ r₂ ↦ map_add ψ.toLinearMap _ _
        map_smul' := fun c r ↦ map_smul ψ.toLinearMap c _ }⟩
      left_inv := fun φ ↦ DualRegLeft.ext <| LinearMap.ext fun _ ↦ rfl
      right_inv := fun ψ ↦ DualMod.ext <| LinearMap.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ DualMod.ext <| LinearMap.ext fun _ ↦ rfl
      map_smul' := fun s φ ↦ DualMod.ext <| LinearMap.ext fun r ↦ by
        change φ.toLinearMap (MulOpposite.op r * s) = φ.toLinearMap (MulOpposite.op (s.unop * r))
        rfl }
  have hProj : HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (DualRegLeft k Rᵐᵒᵖ)) n ↔
      HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (DualRegRight k R)) n :=
    ⟨fun _ ↦ hasProjectiveDimensionLT_of_iso eDual.toModuleIso (n + 1),
     fun _ ↦ hasProjectiveDimensionLT_of_iso eDual.symm.toModuleIso (n + 1)⟩
  have hInj : HasInjectiveDimensionLE (ModuleCat.of R R) n ↔
      HasInjectiveDimensionLE (ModuleCat.of (Rᵐᵒᵖ)ᵐᵒᵖ (Rᵐᵒᵖ)ᵐᵒᵖ) n := by
    let E := opOpEquivModuleCat R
    let eRegLin : (E.functor.obj (ModuleCat.of R R)) ≃ₗ[(Rᵐᵒᵖ)ᵐᵒᵖ] (Rᵐᵒᵖ)ᵐᵒᵖ :=
      { toFun := fun r ↦ MulOpposite.op (MulOpposite.op r)
        invFun := fun r ↦ r.unop.unop
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eReg : E.functor.obj (ModuleCat.of R R) ≅ ModuleCat.of (Rᵐᵒᵖ)ᵐᵒᵖ (Rᵐᵒᵖ)ᵐᵒᵖ :=
      eRegLin.toModuleIso
    have : E.functor.Additive := {}
    have hE : HasInjectiveDimensionLE (E.functor.obj (ModuleCat.of R R)) n ↔
        HasInjectiveDimensionLE (ModuleCat.of R R) n :=
      hasInjectiveDimensionLE_equiv_iff E n (ModuleCat.of R R)
    have hIso : HasInjectiveDimensionLE (E.functor.obj (ModuleCat.of R R)) n ↔
        HasInjectiveDimensionLE (ModuleCat.of (Rᵐᵒᵖ)ᵐᵒᵖ (Rᵐᵒᵖ)ᵐᵒᵖ) n :=
      ⟨fun _ ↦ hasInjectiveDimensionLT_of_iso eReg (n + 1),
       fun _ ↦ hasInjectiveDimensionLT_of_iso eReg.symm (n + 1)⟩
    exact hE.symm.trans hIso
  exact hInj.trans (hopp.trans hProj)

/-- **Ordinary reduction for GSC.**
To produce `HasCounterexample k`, it suffices to construct a finite-dimensional `k`-algebra `R`
whose right dual regular module `DR_R` has finite projective dimension and whose left dual
regular module `_R DR` has infinite projective dimension. -/
theorem hasCounterexample_of_dualRegular_projDim {k : Type u} [Field k]
    (R : Type u) [Ring R] [Algebra k R] [FiniteDimensional k R]
    (hfin : ∃ n : ℕ, HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (DualRegRight k R)) n)
    (hinf : ∀ n : ℕ, ¬ HasProjectiveDimensionLE (ModuleCat.of R (DualRegLeft k R)) n) :
    HasCounterexample k := by
  refine ⟨R, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rcases hfin with ⟨n, hn⟩
    exact ⟨n, (hasInjectiveDimensionLE_leftRegular_iff n).mpr hn⟩
  · intro n hn
    exact hinf n ((hasInjectiveDimensionLE_rightRegular_iff n).mp hn)

end RegularSides

end GorensteinSymmetry.Ordinary
