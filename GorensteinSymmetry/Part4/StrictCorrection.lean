module

public import StacksFrontier.Algebra.DifferentialGraded.Module.ConeOfIdentity
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign

/-! # Making a homotopy-commutative triangle commute

Let `w : W → K`, `b : K → J` and `u₀ : W → J` be maps of dg modules with `u₀ ≃ w ≫ b`. Adding to
`K` the contractible module `P = cone(1_{W[-1]})` gives `K' = K ⊕ P`, with `w' = (w, ι)` and
`b' = (b, g, -H)` (`g = u₀ - w ≫ b`, `H` the homotopy) such that `w' ≫ b' = u₀` holds strictly,
`K → K'` is a homotopy equivalence and `b'` restricts to `b` on `K` (`exists_strict_correction`).
The sum `K ⊕ P` is realized as the cone of `0 : P → K`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] {A : DifferentialGradedAlgebra.{u, u} k}

namespace StrictCorrection

variable (W : DifferentialGradedModule.{u, u, u} A)

/-- The contractible module `cone(1_{W[-1]})`. -/
abbrev Pc : DifferentialGradedModule.{u, u, u} A := coneModule (𝟙 (shift W (-1)))

variable (K : DifferentialGradedModule.{u, u, u} A)

/-- `K ⊕ P`, as the cone of `0 : P → K`. -/
abbrev sumK : DifferentialGradedModule.{u, u, u} A := coneModule (0 : Pc W ⟶ K)

variable {W K}

lemma mem_sumK {n : ℤ} {x : K.M} {a c : W.M} (hx : x ∈ K.grading n) (ha : a ∈ W.grading n)
    (hc : c ∈ W.grading (n + 1)) :
    ((x, (a, c)) : K.M × (W.M × W.M)) ∈ (sumK W K).grading n := by
  refine (coneGrading_mem (K := Pc W) (L := K) n (x, (a, c))).2 ⟨hx, ?_⟩
  refine (coneGrading_mem (K := shift W (-1)) (L := shift W (-1)) (n + 1) (a, c)).2 ⟨?_, ?_⟩
  · change a ∈ W.grading (n + 1 + -1)
    rwa [show n + 1 + -1 = n by omega]
  · change c ∈ W.grading (n + 1 + 1 + -1)
    rwa [show n + 1 + 1 + -1 = n + 1 by omega]

lemma of_mem_sumK {n : ℤ} {y : K.M × (W.M × W.M)} (hy : y ∈ (sumK W K).grading n) :
    y.1 ∈ K.grading n ∧ y.2.1 ∈ W.grading n ∧ y.2.2 ∈ W.grading (n + 1) := by
  obtain ⟨h1, h2⟩ := (coneGrading_mem (K := Pc W) (L := K) n y).1 hy
  obtain ⟨h2, h3⟩ := (coneGrading_mem (K := shift W (-1)) (L := shift W (-1)) (n + 1) y.2).1 h2
  change y.2.1 ∈ W.grading (n + 1 + -1) at h2
  change y.2.2 ∈ W.grading (n + 1 + 1 + -1) at h3
  rw [show n + 1 + -1 = n by omega] at h2
  rw [show n + 1 + 1 + -1 = n + 1 by omega] at h3
  exact ⟨h1, h2, h3⟩

lemma d_sumK (y : K.M × (W.M × W.M)) :
    ((sumK W K).d y : K.M × (W.M × W.M)) = (K.d y.1, (W.d y.2.1 - y.2.2, -W.d y.2.2)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change K.d y.1 + 0 = K.d y.1
    exact add_zero _
  · change -(((-1 : ℤ).negOnePow • W.d y.2.1 + y.2.2)) = W.d y.2.1 - y.2.2
    rw [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
    abel
  · change -(-(((-1 : ℤ).negOnePow • W.d y.2.2))) = -W.d y.2.2
    rw [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]

/-- `w' = (w, ι) : W → K ⊕ P`. -/
def wLift (w : W ⟶ K) : W ⟶ sumK W K where
  toFun := LinearMap.prod w.toFun (LinearMap.prod LinearMap.id 0)
  map_smul x a := by
    change (w.toFun (MulOpposite.op a • x), (MulOpposite.op a • x, (0 : W.M))) =
      (MulOpposite.op a • w.toFun x, (MulOpposite.op a • x, MulOpposite.op a • (0 : W.M)))
    rw [w.map_smul, smul_zero]
  map_grading n x hx := mem_sumK (w.map_grading n x hx) hx (W.grading (n + 1)).zero_mem
  map_d := LinearMap.ext fun x ↦ by
    change ((w.toFun (W.d x), (W.d x, (0 : W.M))) : K.M × (W.M × W.M)) =
      (sumK W K).d ((w.toFun x, (x, 0)) : K.M × (W.M × W.M))
    refine Eq.trans ?_ (d_sumK _).symm
    dsimp only
    rw [map_zero, sub_zero, neg_zero]
    exact Prod.ext (LinearMap.congr_fun w.map_d x) rfl

variable {J : DifferentialGradedModule.{u, u, u} A}

/-- `b' = (b, g, -H) : K ⊕ P → J`. -/
def bDesc {w : W ⟶ K} {b : K ⟶ J} {u₀ : W ⟶ J} (H : Homotopy u₀ (w ≫ b)) : sumK W K ⟶ J where
  toFun := b.toFun ∘ₗ LinearMap.fst k K.M (W.M × W.M) +
    ((u₀ - w ≫ b).toFun ∘ₗ LinearMap.fst k W.M W.M -
      (H.toLinearMap.restrictScalars k) ∘ₗ LinearMap.snd k W.M W.M) ∘ₗ
      LinearMap.snd k K.M (W.M × W.M)
  map_smul y a := by
    change b.toFun (MulOpposite.op a • y.1) + ((u₀ - w ≫ b).toFun (MulOpposite.op a • y.2.1) -
      H.toLinearMap (MulOpposite.op a • y.2.2)) = MulOpposite.op a • (b.toFun y.1 +
        ((u₀ - w ≫ b).toFun y.2.1 - H.toLinearMap y.2.2))
    rw [b.map_smul, (u₀ - w ≫ b).map_smul, H.toLinearMap.map_smul, smul_add, smul_sub]
  map_grading n y hy := by
    obtain ⟨h1, h2, h3⟩ := of_mem_sumK hy
    have h4 := H.map_grading (n + 1) _ h3
    rw [add_sub_cancel_right] at h4
    exact (J.grading n).add_mem (b.map_grading n _ h1)
      ((J.grading n).sub_mem ((u₀ - w ≫ b).map_grading n _ h2) h4)
  map_d := LinearMap.ext fun y ↦ by
    obtain ⟨x, a, c⟩ := y
    change b.toFun ((sumK W K).d ((x, (a, c)) : K.M × (W.M × W.M)) : K.M × (W.M × W.M)).1 +
      ((u₀ - w ≫ b).toFun ((sumK W K).d ((x, (a, c)) : K.M × (W.M × W.M)) :
        K.M × (W.M × W.M)).2.1 - H.toLinearMap ((sumK W K).d ((x, (a, c)) :
        K.M × (W.M × W.M)) : K.M × (W.M × W.M)).2.2) =
      J.d (b.toFun x + ((u₀ - w ≫ b).toFun a - H.toLinearMap c))
    rw [d_sumK]
    dsimp only
    have hb := LinearMap.congr_fun b.map_d x
    have hg := LinearMap.congr_fun (u₀ - w ≫ b).map_d a
    have hH := H.homotopy_eq c
    simp only [LinearMap.comp_apply] at hb hg
    simp only [map_add, map_sub, map_neg, hb, hg]
    have e : (u₀ - w ≫ b).toFun c = u₀.toFun c - (w ≫ b).toFun c := by
      rw [Hom.hom_sub_toFun, LinearMap.sub_apply]
    rw [e, hH]
    abel

lemma wLift_bDesc {w : W ⟶ K} {b : K ⟶ J} {u₀ : W ⟶ J} (H : Homotopy u₀ (w ≫ b)) :
    wLift w ≫ bDesc H = u₀ := by
  refine Hom.ext (LinearMap.ext fun x ↦ ?_)
  change b.toFun (w.toFun x) + ((u₀ - w ≫ b).toFun x - H.toLinearMap 0) = u₀.toFun x
  rw [map_zero, sub_zero, Hom.hom_sub_toFun, LinearMap.sub_apply]
  change b.toFun (w.toFun x) + (u₀.toFun x - b.toFun (w.toFun x)) = u₀.toFun x
  abel

lemma incl_bDesc {w : W ⟶ K} {b : K ⟶ J} {u₀ : W ⟶ J} (H : Homotopy u₀ (w ≫ b)) :
    coneInclusion (0 : Pc W ⟶ K) ≫ bDesc H = b := by
  refine Hom.ext (LinearMap.ext fun x ↦ ?_)
  change b.toFun x + ((u₀ - w ≫ b).toFun 0 - H.toLinearMap 0) = b.toFun x
  rw [map_zero, map_zero, sub_zero, add_zero]

lemma isIso_incl :
    IsIso ((toHomotopyCategory A).map (coneInclusion (0 : Pc W ⟶ K))) :=
  (Triangle.isZero₁_iff_isIso₂ _ (mappingConeTriangle_mem_distTriang (0 : Pc W ⟶ K))).1
    (isZero_toHomotopyCategory_mappingCone_id A (shift W (-1)))

end StrictCorrection

open StrictCorrection in
/-- **Strict correction.** A triangle commuting up to homotopy commutes strictly after replacing
`K` by a homotopy equivalent `K'`. -/
theorem exists_strict_correction {W K J : DifferentialGradedModule.{u, u, u} A} (w : W ⟶ K)
    (b : K ⟶ J) (u₀ : W ⟶ J) (h : Homotopic u₀ (w ≫ b)) :
    ∃ (K' : DifferentialGradedModule.{u, u, u} A) (i : K ⟶ K') (w' : W ⟶ K') (b' : K' ⟶ J),
      IsIso ((toHomotopyCategory A).map i) ∧ i ≫ b' = b ∧ w' ≫ b' = u₀ := by
  obtain ⟨H⟩ := h
  exact ⟨sumK W K, coneInclusion _, wLift w, bDesc H, isIso_incl, incl_bDesc H, wLift_bDesc H⟩

end GorensteinSymmetry.Part4
