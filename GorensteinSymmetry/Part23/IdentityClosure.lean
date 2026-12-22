module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Logic.Function.Iterate
public import Mathlib.RingTheory.Noetherian.Defs

/-! # Closing the relation identities

Part 2 uses the surjective comparison on degree-two cycles to enlarge the
initial identities to a submodule whose inverse image is exactly the image of
its substitution. The pullback of allowed assignments supplies the initial
inclusion by duality. The iteration uses the ascending chain condition. -/

@[expose] public section

namespace GorensteinSymmetry.Part23

/-- If every functional vanishing on the substituted identities pulls back
from a functional vanishing on the original identities, the substituted
identities contain the entire inverse image of the original ones. -/
theorem comap_le_of_dual_pullback
    {k V' V : Type*} [Field k] [AddCommGroup V'] [Module k V']
    [AddCommGroup V] [Module k V]
    (m : V' →ₗ[k] V) (J₀ : Submodule k V) (K₀ : Submodule k V')
    (hp : ∀ φ ∈ K₀.dualAnnihilator,
      ∃ ψ ∈ J₀.dualAnnihilator, φ = ψ.comp m) :
    J₀.comap m ≤ K₀ := by
  intro x hx
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := K₀),
    Submodule.mem_dualCoannihilator]
  intro φ hφ
  obtain ⟨ψ, hψ, rfl⟩ := hp φ hφ
  exact (Submodule.mem_dualAnnihilator ψ).mp hψ (m x) hx

/-- The iteration starting at `J₀` and sending `J` to `m(K(J))` stabilizes
at the least submodule above `J₀` whose inverse image equals `K(J)`. -/
theorem exists_least_identity_closure
    {R V' V : Type*} [Ring R] [AddCommGroup V'] [Module R V']
    [AddCommGroup V] [Module R V] [IsNoetherian R V]
    (m : V' →ₗ[R] V) (hm : Function.Surjective m)
    (K : Submodule R V →o Submodule R V') (J₀ : Submodule R V)
    (h₀ : J₀.comap m ≤ K J₀) :
    ∃ J : Submodule R V, J₀ ≤ J ∧ J.comap m = K J ∧
      ∀ I : Submodule R V, J₀ ≤ I → I.comap m = K I → J ≤ I := by
  let next (I : Submodule R V) : Submodule R V := (K I).map m
  have hnext : Monotone next := fun _ _ h ↦ Submodule.map_mono (K.monotone h)
  have hstart : J₀ ≤ next J₀ := by
    exact (Submodule.map_comap_eq_of_surjective hm J₀).ge.trans (Submodule.map_mono h₀)
  let chain (n : ℕ) : Submodule R V := next^[n] J₀
  have hstep (n : ℕ) : chain (n + 1) = next (chain n) :=
    Function.iterate_succ_apply' next n J₀
  have hchain : Monotone chain := monotone_nat_of_le_succ fun n ↦ by
    rw [hstep]
    induction n with
    | zero => exact hstart
    | succ n ih => simpa only [hstep n] using hnext ih
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance
    (⟨chain, hchain⟩ : ℕ →o Submodule R V)
  have hbase : J₀ ≤ chain n := hchain (Nat.zero_le n)
  have hfixed : chain n = next (chain n) :=
    (hn (n + 1) n.le_succ).trans (hstep n)
  refine ⟨chain n, hbase, ?_, ?_⟩
  · conv_lhs => rw [hfixed]
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy, hey⟩ := Submodule.mem_map.mp hx
      have hdiff : x - y ∈ J₀.comap m := by
        change m (x - y) ∈ J₀
        rw [map_sub, hey, sub_self]
        exact J₀.zero_mem
      simpa using (K (chain n)).add_mem (K.monotone hbase (h₀ hdiff)) hy
    · exact Submodule.le_comap_map _ _
  · intro I hI hcompat
    have hIfixed : next I = I := by
      dsimp only [next]
      rw [← hcompat, Submodule.map_comap_eq_of_surjective hm]
    suffices hle : ∀ j, chain j ≤ I from hle n
    intro j
    induction j with
    | zero => exact hI
    | succ j ih => simpa only [hstep j, hIfixed] using hnext ih

end GorensteinSymmetry.Part23
