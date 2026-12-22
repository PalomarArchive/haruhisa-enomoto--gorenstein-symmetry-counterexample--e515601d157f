module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Pi

/-! # Homogeneous maps, summands and finite products

A homogeneous map into a graded module detects independence one component
at a time. To obtain the full decomposition we only need to prove spanning.
-/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Grading

universe u v

variable {k : Type u} [Field k] {M N : Type*}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A relation among pieces of different degrees vanishes under each
homogeneous map into a graded module. -/
lemma map_eq_zero (V : ℤ → Submodule k M) (W : ℤ → Submodule k N)
    (hw : iSupIndep W) (f : M →ₗ[k] N) (hf : ∀ i, Set.MapsTo f (V i) (W i))
    (n : ℤ) (x : M) (hx : x ∈ V n) (hx' : x ∈ ⨆ m, ⨆ (_ : m ≠ n), V m) :
    f x = 0 := by
  rw [iSupIndep_def] at hw
  apply Submodule.disjoint_def.mp (hw n) _ (hf _ hx)
  have h : Submodule.map f (⨆ m, ⨆ (_ : m ≠ n), V m) ≤ ⨆ m, ⨆ (_ : m ≠ n), W m := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun m ↦ ?_
    rw [Submodule.map_iSup]
    exact iSup_mono fun _ ↦ Submodule.map_le_iff_le_comap.mpr (fun _ h ↦ hf m h)
  exact h ⟨x, hx', rfl⟩

/-- Independent pieces of the ambient grading induce a decomposition on
any submodule spanned by their intersections with that submodule. -/
@[instance_reducible]
def induced (V : ℤ → Submodule k M) [DirectSum.Decomposition V]
    (U : ℤ → Submodule k M) (h : U ≤ V) (S : Submodule k M) (hs : S ≤ ⨆ i, S ⊓ U i) :
    DirectSum.Decomposition (fun n ↦ (U n).comap S.subtype) := by
  apply DirectSum.IsInternal.chooseDecomposition
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro x hx hx'
    apply Subtype.ext
    exact map_eq_zero _ U ((DirectSum.Decomposition.isInternal V).submodule_iSupIndep.mono h)
      S.subtype (fun _ _ h ↦ h) n x hx hx'
  · apply Submodule.map_injective_of_injective S.subtype_injective
    simp only [Submodule.map_iSup, Submodule.map_top, Submodule.map_comap_eq, Submodule.range_subtype]
    exact le_antisymm (iSup_le fun _ ↦ inf_le_left) hs

/-- The image of a graded projection, with the induced grading. -/
@[instance_reducible]
def summand (V : ℤ → Submodule k M) [DirectSum.Decomposition V]
    (S : Submodule k M) (p : M →ₗ[k] M) (hp : ∀ x, p x ∈ S)
    (hr : ∀ x ∈ S, p x = x) (hg : ∀ n, Set.MapsTo p (V n) (V n)) :
    DirectSum.Decomposition (fun n ↦ (V n).comap S.subtype) := by
  apply induced V V le_rfl
  intro x hx
  rw [← hr x hx]
  clear hx
  induction x using DirectSum.Decomposition.inductionOn V with
  | zero => simp
  | add _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | @homogeneous n z => exact Submodule.mem_iSup_of_mem n ⟨hp _, hg n z.2⟩

variable {ι : Type v} [Fintype ι] {P : ι → Type u}
  [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]

/-- Degree by degree product, with membership stated without a restriction set. -/
def pointwise (V : ∀ i, ℤ → Submodule k (P i)) (n : ℤ) : Submodule k (∀ i, P i) where
  carrier := {x | ∀ i, x i ∈ V i n}
  add_mem' hx hy i := Submodule.add_mem _ (hx i) (hy i)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hx i := Submodule.smul_mem _ c (hx i)

/-- For finite products the homogeneous pieces span by the single-coordinate inclusions. -/
@[instance_reducible]
def finitePi (V : ∀ i, ℤ → Submodule k (P i)) (h : ∀ i, DirectSum.Decomposition (V i)) :
    DirectSum.Decomposition (pointwise V) := by
  classical
  letI := h
  apply DirectSum.IsInternal.chooseDecomposition
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro x hx hx'
    funext i
    exact map_eq_zero (pointwise V) (V i) (DirectSum.Decomposition.isInternal (V i)).submodule_iSupIndep
      (LinearMap.proj (φ := P) (R := k) i) (by intro _ _ h; exact h i) n x hx hx'
  · apply top_unique
    intro x _
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    generalize x i = y
    induction y using DirectSum.Decomposition.inductionOn (V i) with
    | zero => simp
    | add _ _ ha hb => rw [Pi.single_add]; exact Submodule.add_mem _ ha hb
    | @homogeneous n z =>
      apply Submodule.mem_iSup_of_mem n
      intro j
      by_cases hji : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hji]

end GorensteinSymmetry.Grading

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R]
variable {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {𝒱 : ℤ → Submodule R V} {𝒲 : ℤ → Submodule R W} [DirectSum.Decomposition 𝒱]
  [DirectSum.Decomposition 𝒲]

/-- A map of degree m sends the component in degree j to that in degree j + m. -/
theorem decompose_map {m : ℤ} (f : V →ₗ[R] W) (hf : ∀ i x, x ∈ 𝒱 i → f x ∈ 𝒲 (i + m))
    (x : V) (j : ℤ) :
    (DirectSum.decompose 𝒲 (f x) (j + m) : W) = f (DirectSum.decompose 𝒱 x j) := by
  classical
  induction x using DirectSum.Decomposition.inductionOn 𝒱 with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
      DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, hx, hy, map_add]
  | @homogeneous i x =>
    by_cases h : i = j
    · subst h
      rw [DirectSum.decompose_of_mem_same _ (hf i x x.2), DirectSum.decompose_of_mem_same _ x.2]
    · rw [DirectSum.decompose_of_mem_ne _ (hf i x x.2) (by omega),
        DirectSum.decompose_of_mem_ne _ x.2 h, map_zero]

end DifferentialGraded.Bimodule
