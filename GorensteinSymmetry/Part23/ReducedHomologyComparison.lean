module

public import GorensteinSymmetry.Part23.ReducedKernelComparison

/-! # Duality for a comparison of three consecutive terms -/

public noncomputable section

namespace GorensteinSymmetry.Part23

universe u

variable {k A B C A' B' C' : Type u} [Field k]
variable [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup A'] [Module k A']
variable [AddCommGroup B'] [Module k B'] [AddCommGroup C'] [Module k C']

variable (b : A →ₗ[k] B) (d : B →ₗ[k] C) (hb : ∀ x, d (b x) = 0)
variable (b' : A' →ₗ[k] B') (d' : B' →ₗ[k] C') (hb' : ∀ x, d' (b' x) = 0)
variable (c : B' →ₗ[k] B)
variable (hc : ∀ x ∈ LinearMap.ker d', c x ∈ LinearMap.ker d)
variable (hcb : ∀ x, c (b' x) ∈ LinearMap.range b)

/-- The boundaries as a subspace of the space of cycles. -/
def boundariesInCycles : Submodule k (LinearMap.ker d) :=
  LinearMap.range (b.codRestrict (LinearMap.ker d) (fun x ↦ LinearMap.mem_ker.mpr (hb x)))

/-- The induced map on cycles modulo boundaries. -/
def quotientCycleComparison :
    (LinearMap.ker d' ⧸ boundariesInCycles b' d' hb') →ₗ[k]
      (LinearMap.ker d ⧸ boundariesInCycles b d hb) :=
  (boundariesInCycles b' d' hb').mapQ (boundariesInCycles b d hb)
    (restrictComparisonToKernels d' d c hc) (by
      rintro x ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hcb y
      exact ⟨z, Subtype.ext hz⟩)

/-- Surjectivity on homology lifts a cycle up to an explicit boundary. -/
theorem quotientCycleComparison_lift
    (h : Function.Surjective (quotientCycleComparison b d hb b' d' hb' c hc hcb))
    (y : B) (hy : d y = 0) : ∃ x, d' x = 0 ∧ ∃ z, b z + c x = y := by
  let y' : LinearMap.ker d := ⟨y, LinearMap.mem_ker.mpr hy⟩
  obtain ⟨q, hq⟩ := h (Submodule.Quotient.mk y')
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change Submodule.Quotient.mk (restrictComparisonToKernels d' d c hc x) = Submodule.Quotient.mk y' at hq
  have hq' := hq.symm
  rw [Submodule.Quotient.eq] at hq'
  obtain ⟨z, hz⟩ := hq'
  have hz' : b z = y - c x.1 := congrArg Subtype.val hz
  exact ⟨x.1, LinearMap.mem_ker.mp x.2, z, eq_sub_iff_add_eq.mp hz'⟩

/-- Injectivity on homology reflects a boundary on a source cycle. -/
theorem quotientCycleComparison_reflects_boundary
    (h : Function.Injective (quotientCycleComparison b d hb b' d' hb' c hc hcb))
    (x : B') (hx : d' x = 0) (hcx : c x ∈ LinearMap.range b) : x ∈ LinearMap.range b' := by
  let x' : LinearMap.ker d' := ⟨x, LinearMap.mem_ker.mpr hx⟩
  obtain ⟨y, hy⟩ := hcx
  have hz : quotientCycleComparison b d hb b' d' hb' c hc hcb (Submodule.Quotient.mk x') = 0 := by
    change Submodule.Quotient.mk (restrictComparisonToKernels d' d c hc x') = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Subtype.ext hy⟩
  have hq : Submodule.Quotient.mk x' = 0 := h (hz.trans (map_zero _).symm)
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
  exact ⟨z, congrArg Subtype.val hz⟩

/-- A functional on the homology quotient extends to the ambient term and
annihilates its boundaries. -/
private theorem extendHomologyFunctional
    (f : Module.Dual k (LinearMap.ker d ⧸ boundariesInCycles b d hb)) :
    ∃ F : Module.Dual k B, (∀ y, F (b y) = 0) ∧
      ∀ x : LinearMap.ker d, F x.1 = f (Submodule.Quotient.mk x) := by
  let F := Subspace.dualLift (LinearMap.ker d) (f.comp (boundariesInCycles b d hb).mkQ)
  have hF (x : LinearMap.ker d) : F x.1 = f (Submodule.Quotient.mk x) :=
    Subspace.dualLift_of_subtype x
  refine ⟨F, fun y ↦ ?_, hF⟩
  let z : LinearMap.ker d := ⟨b y, LinearMap.mem_ker.mpr (hb y)⟩
  have hz : z ∈ boundariesInCycles b d hb := ⟨y, rfl⟩
  exact (hF z).trans (by rw [(Submodule.Quotient.mk_eq_zero _).mpr hz, map_zero])

/-- If the transpose reflects coboundaries on cocycles, the comparison is
surjective on homology. -/
theorem quotientCycleComparison_surjective
    (h : ∀ f : Module.Dual k B, (∀ y, f (b y) = 0) →
      (∃ g : Module.Dual k C', ∀ x, f (c x) = g (d' x)) →
      ∃ g : Module.Dual k C, ∀ x, f x = g (d x)) :
    Function.Surjective (quotientCycleComparison b d hb b' d' hb' c hc hcb) := by
  let Q := quotientCycleComparison b d hb b' d' hb' c hc hcb
  apply LinearMap.dualMap_injective_iff.mp
  apply (injective_iff_map_eq_zero Q.dualMap).mpr
  intro f hf
  obtain ⟨F, hF, hrestrict⟩ := extendHomologyFunctional b d hb f
  have hvanish : c.dualMap F ∈ LinearMap.range d'.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    refine (hrestrict (restrictComparisonToKernels d' d c hc ⟨x, hx⟩)).trans ?_
    exact (LinearMap.congr_fun hf (Submodule.Quotient.mk ⟨x, hx⟩)).trans (LinearMap.zero_apply _)
  obtain ⟨g, hg⟩ := hvanish
  obtain ⟨G, hG⟩ := h F hF ⟨g, fun x ↦ (LinearMap.congr_fun hg x).symm⟩
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (hrestrict x).symm.trans ((hG x.1).trans (by
    rw [LinearMap.mem_ker.mp x.2, map_zero, LinearMap.zero_apply]))

/-- If the transposed comparison is surjective on cocycles modulo
coboundaries, the comparison is injective on homology. -/
theorem quotientCycleComparison_injective
    (h : ∀ f' : Module.Dual k B', (∀ y, f' (b' y) = 0) →
      ∃ (f : Module.Dual k B) (g : Module.Dual k C'),
        (∀ y, f (b y) = 0) ∧ (∀ x, f (c x) = g (d' x) + f' x)) :
    Function.Injective (quotientCycleComparison b d hb b' d' hb' c hc hcb) := by
  let Q := quotientCycleComparison b d hb b' d' hb' c hc hcb
  apply (injective_iff_map_eq_zero Q).mpr
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
  have hxy : b y = c x.1 := congrArg Subtype.val hy
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro F
  obtain ⟨f', hf', hrestrict⟩ := extendHomologyFunctional b' d' hb' F
  obtain ⟨f, g, hf, hfg⟩ := h f' hf'
  have hz := hfg x.1
  rw [← hxy, hf, LinearMap.mem_ker.mp x.2, map_zero, zero_add] at hz
  exact (hrestrict x).symm.trans hz.symm

/-- A functional vanishes on boundaries iff the corresponding dual
differential vanishes, including the sign in the cell differential. -/
theorem vanishes_on_boundaries_iff {W : Type u} [AddCommGroup W] [Module k W]
    (e : Module.Dual k A ≃ₗ[k] W) (f : Module.Dual k B) {z : W}
    (h : e (Module.Dual.transpose b f) = -z) : (∀ x, f (b x) = 0) ↔ z = 0 := by
  rw [← neg_eq_zero, ← h, ← map_zero e, e.injective.eq_iff]
  exact ⟨fun hz ↦ LinearMap.ext hz, fun hz x ↦ LinearMap.congr_fun hz x⟩

variable {V V' W W' : Type u} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
variable [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- Read a comparison on duals in coordinates. Coboundaries have a minus
sign, so a correction by a vertex map lifts using its negative. -/
theorem quotientCycleComparison_bijective_of_dual_coordinates
    {b : A →ₗ[k] B} {d : B →ₗ[k] C} {hb : ∀ x, d (b x) = 0}
    {b' : A' →ₗ[k] B'} {d' : B' →ₗ[k] C'} {hb' : ∀ x, d' (b' x) = 0}
    {c : B' →ₗ[k] B} {hc : ∀ x ∈ LinearMap.ker d', c x ∈ LinearMap.ker d}
    {hcb : ∀ x, c (b' x) ∈ LinearMap.range b}
    (v : Module.Dual k C ≃ₗ[k] V) (v' : Module.Dual k C' ≃ₗ[k] V')
    (w : Module.Dual k B ≃ₗ[k] W) (w' : Module.Dual k B' ≃ₗ[k] W')
    (δ : V →ₗ[k] W) (δ' : V' →ₗ[k] W') (P : W →ₗ[k] W') (Z : W → Prop) (Z' : W' → Prop)
    (hd : ∀ g, w (Module.Dual.transpose d g) = -δ (v g))
    (hd' : ∀ g, w' (Module.Dual.transpose d' g) = -δ' (v' g))
    (hP : ∀ f, w' (Module.Dual.transpose c f) = P (w f))
    (hz : ∀ f, (∀ x, f (b x) = 0) ↔ Z (w f)) (hz' : ∀ f, (∀ x, f (b' x) = 0) ↔ Z' (w' f))
    (hlift : ∀ ξ, Z' ξ → ∃ η, Z η ∧ ∃ φ, P η = δ' φ + ξ)
    (hreflect : ∀ η φ, P η = δ' φ → ∃ ψ, δ ψ = η) :
    Function.Bijective (quotientCycleComparison b d hb b' d' hb' c hc hcb) := by
  constructor
  · apply quotientCycleComparison_injective
    intro f' hf'
    obtain ⟨η, hη, φ, hφ⟩ := hlift _ ((hz' f').mp hf')
    refine ⟨w.symm η, v'.symm (-φ), (hz _).mpr (by simpa using hη), ?_⟩
    have he : Module.Dual.transpose c (w.symm η) =
        Module.Dual.transpose d' (v'.symm (-φ)) + f' := by
      apply w'.injective
      rw [hP, map_add, hd', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        map_neg, neg_neg, hφ]
    exact fun x ↦ LinearMap.congr_fun he x
  · apply quotientCycleComparison_surjective
    intro f _ ⟨g, hg⟩
    have he : Module.Dual.transpose c f = Module.Dual.transpose d' g := LinearMap.ext hg
    obtain ⟨ψ, hψ⟩ := hreflect (w f) (-(v' g)) (by rw [← hP, he, hd', map_neg])
    have h : f = Module.Dual.transpose d (v.symm (-ψ)) := by
      apply w.injective
      rw [hd, LinearEquiv.apply_symm_apply, map_neg, neg_neg, hψ]
    exact ⟨_, fun x ↦ LinearMap.congr_fun h x⟩

end GorensteinSymmetry.Part23
