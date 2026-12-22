module

public import GorensteinSymmetry.Part23.CellElementwise
public import GorensteinSymmetry.Part23.SchurElimination

/-! # Elementwise comparison in the two top degrees

Suppose the top two terms of two cell complexes are described by the two
differentials of a two-term quasi-isomorphism, with the middle terms
described only up to cycles. If the cell comparison is the given
quasi-isomorphism on these descriptions, it is elementwise a homology
isomorphism in both degrees. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra

universe u

variable {k : Type u} [Field k]
variable {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
variable {R_L D_L : MatrixRep T B_L} {R_R D_R : MatrixRep T B_R}

theorem cellElementwise_top (f : CellCarrier T R_L R_R →ₗ[k] CellCarrier T D_L D_R)
    {R : Type u} [Ring R] {A B C D : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    {d₁ : A →ₗ[R] B} {d₂ : C →ₗ[R] D} (qi : TwoTermQuasiIso d₁ d₂)
    (βA : A →+ CellCarrier T R_L R_R) (βB : B →+ CellCarrier T R_L R_R)
    (αC : C →+ CellCarrier T D_L D_R) (αD : D →+ CellCarrier T D_L D_R) (n : ℤ)
    (hβA_mem : ∀ a, βA a ∈ (cellRightModule T R_L R_R).grading (n - 1))
    (hβA_surj : ∀ x ∈ (cellRightModule T R_L R_R).grading (n - 1), ∃ a, βA a = x)
    (hβB_inj : Function.Injective βB)
    (hβB_mem : ∀ b, βB b ∈ (cellRightModule T R_L R_R).grading n)
    (hβB_cyc : ∀ b, cellTotalD R_L R_R (βB b) = 0)
    (hβB_surj : ∀ x ∈ (cellRightModule T R_L R_R).grading n, cellTotalD R_L R_R x = 0 → ∃ b, βB b = x)
    (hαC_inj : Function.Injective αC)
    (hαC_mem : ∀ c, αC c ∈ (cellRightModule T D_L D_R).grading (n - 1))
    (hαC_surj : ∀ y ∈ (cellRightModule T D_L D_R).grading (n - 1), ∃ c, αC c = y)
    (hαD_inj : Function.Injective αD)
    (hαD_surj : ∀ y ∈ (cellRightModule T D_L D_R).grading n, cellTotalD D_L D_R y = 0 → ∃ d, αD d = y)
    (hdA : ∀ a, cellTotalD R_L R_R (βA a) = βB (d₁ a))
    (hdC : ∀ c, cellTotalD D_L D_R (αC c) = αD (d₂ c))
    (hfA : ∀ a, f (βA a) = αC (qi.projX a))
    (hfB : ∀ b, f (βB b) = αD (qi.projY b))
    (hD0 : ∀ y ∈ (cellRightModule T D_L D_R).grading (n - 1 - 1), y = 0) :
    CellElementwise f n ∧ CellElementwise f (n - 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro y hy hyd
    obtain ⟨d', rfl⟩ := hαD_surj y hy hyd
    obtain ⟨b, hb⟩ := qi.cokerEquiv.surjective (Submodule.Quotient.mk d')
    induction b using Submodule.Quotient.induction_on with
    | H b =>
    rw [qi.cokerEquiv_apply, Submodule.Quotient.eq] at hb
    obtain ⟨c, hc⟩ := hb
    refine ⟨βB b, hβB_mem b, hβB_cyc b, αC c, hαC_mem c, ?_⟩
    rw [hdC, hc, map_sub, hfB]
  · intro x hx hxd w hw hwd
    obtain ⟨b, rfl⟩ := hβB_surj x hx hxd
    obtain ⟨c, rfl⟩ := hαC_surj w hw
    rw [hdC, hfB] at hwd
    have h₁ := hαD_inj hwd
    have h₂ : qi.cokerEquiv (Submodule.Quotient.mk b) = 0 := by
      rw [qi.cokerEquiv_apply, ← h₁, Submodule.Quotient.mk_eq_zero]
      exact ⟨c, rfl⟩
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at h₂
    obtain ⟨a, rfl⟩ := h₂
    exact ⟨βA a, hβA_mem a, hdA a⟩
  · intro y hy hyd
    obtain ⟨c, rfl⟩ := hαC_surj y hy
    rw [hdC] at hyd
    have hc : d₂ c = 0 := hαD_inj (hyd.trans (map_zero αD).symm)
    let a' := qi.kerEquiv.symm ⟨c, hc⟩
    have ha' : qi.projX a'.1 = c := by
      rw [← qi.kerEquiv_apply, LinearEquiv.apply_symm_apply]
    refine ⟨βA a'.1, hβA_mem a'.1, ?_, 0, Submodule.zero_mem _, ?_⟩
    · rw [hdA, LinearMap.mem_ker.mp a'.2, map_zero]
    · rw [(cellTotalD D_L D_R).map_zero, hfA, ha', sub_self]
  · intro x hx hxd w hw hwd
    obtain ⟨a, rfl⟩ := hβA_surj x hx
    have hfx : αC (qi.projX a) = 0 := (hfA a).symm.trans
      (hwd.symm.trans (by rw [hD0 w hw]; exact (cellTotalD D_L D_R).map_zero))
    rw [hdA] at hxd
    have ha : d₁ a = 0 := hβB_inj (hxd.trans (map_zero βB).symm)
    have hpa : qi.projX a = 0 := hαC_inj (hfx.trans (map_zero αC).symm)
    have hk : qi.kerEquiv ⟨a, ha⟩ = 0 := Subtype.ext ((qi.kerEquiv_apply ⟨a, ha⟩).trans hpa)
    have ha0 : a = 0 := congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).mp hk)
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [(cellTotalD R_L R_R).map_zero, ha0, map_zero]

end GorensteinSymmetry.Part23
