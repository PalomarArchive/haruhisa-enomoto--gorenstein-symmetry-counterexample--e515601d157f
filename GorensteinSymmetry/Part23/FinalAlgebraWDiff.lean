module

public import GorensteinSymmetry.Part23.FinalAlgebraGamma
public import GorensteinSymmetry.Part23.GenExtFox
public import GorensteinSymmetry.Part23.GammaPathCoefficients

/-! # The substituted derivative of the differentials of `W`

The substituted reduced derivative of the differential chosen for a generator
of `W` is minus the image of its substituted summand under the first
differential of the block elimination. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1 DifferentialGradedAlgebra FoxReduction
open scoped TensorProduct

universe u

variable {k : Type u} [Field k]

theorem MatrixSubst.gammaMap_basisGen_val {A : Type u} [Ring A] [Algebra k A] {E : VertexIdempotents k A}
    {m : ℕ} (F : MatrixSubst E m) {S₁ S₂ : ProjSpec} (f : ProjBimod E S₁ →ₗ[EnvAlg k A] ProjBimod E S₂)
    (x₀ : (S₁.gamma m).Idx) (y : (S₂.gamma m).Idx) :
    (F.gammaMap f (ProjBimod.basisGen _ x₀) y).1 =
      F.gammaEnv (f (ProjBimod.basisGen S₁ x₀.1) y.1).1 (MatrixSubst.gammaCoord x₀) (MatrixSubst.gammaCoord y) := by
  classical
  change ∑ s₁ : (S₁.gamma m).Idx, (ProjBimod.basisGen (E := E) (S₁.gamma m) x₀ s₁).1 *
    (F.gammaMat (ProjMat.ofLinearMap f)).entry s₁ y = _
  rw [Finset.sum_eq_single x₀ (fun s _ hs ↦ by rw [ProjBimod.basisGen_ne_val _ hs, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), ProjBimod.basisGen_self_val, ProjMat.corner_left]
  rfl

theorem MatrixRep.evalPath_congr {T : FreeGradedQuiverDGA k} {B : DifferentialGradedAlgebra.{u, u} k}
    {R R' : MatrixRep T B} (h : R = R') {u v : T.V} (q : GPath T.toFreeGradedQuiver u v)
    (α : R.Idx u) (β : R.Idx v) :
    R.evalPath q α β = R'.evalPath q (cast (by rw [h]) α) (cast (by rw [h]) β) := by
  subst h
  rfl

theorem ProjBimod.neg_apply_val {A : Type u} [Ring A] [Algebra k A] {E : VertexIdempotents k A} {S : ProjSpec}
    (x : ProjBimod E S) (s : S.Idx) : ((-x) s).1 = -(x s).1 := rfl

namespace RelationBlockData

variable (D : RelationBlockData k)

/-! ### Typed maps of the block elimination -/

def θ' : ProjBimod (relationVertexIdempotents k) D.W →ₗ[relationEnv k] D.J := D.result.θ

def D₀' : ProjBimod (relationVertexIdempotents k) D.W →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) D.H := D.result.D₀

/-- The first differential of the block elimination. -/
def d₁ : ProjBimod (relationVertexIdempotents k) (D.W.gamma m₀) →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) (D.H.gamma m₀) ×
      (ProjBimod (relationVertexIdempotents k) D.U × relationProjectiveCycles k) :=
  LinearMap.prod ((relationOrdinarySubst k).gammaMap D.D₀')
    (D.eqv.toLinearMap.comp (relationGammaCycleLift k (D.J.subtype.comp D.θ')))

/-- The second differential of the block elimination. -/
def d₂ : ProjBimod (relationVertexIdempotents k) D.W →ₗ[relationEnv k]
    ProjBimod (relationVertexIdempotents k) D.H × relationProjectiveCycles k :=
  LinearMap.prod D.D₀' (D.J.subtype.comp D.θ')

theorem projY_d₁ (a) : D.projY (D.d₁ a) = D.d₂ (D.projX a) :=
  LinearMap.congr_fun D.result.qi.comm a

/-! ### Coefficients of the attached cells -/

theorem coeff_cellOf₁_rel (Q) (g : RelationGenerator) (h : (relationDGA k).deg g - 1 = -2) :
    cellEnvelopeCoefficient k D.rep₁ D.rep₁ (Sum.inr ⟨Sum.inl g, PUnit.unit, PUnit.unit⟩) (D.cellOf₁ Q) =
      (Q.1 ⟨Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩, h⟩).1 := by
  have h₁ : ((D.ρ₁ (D.ρ₁.symm Q)).1 ⟨Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩, h⟩).1 =
      (Q.1 ⟨Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩, h⟩).1 := by rw [LinearEquiv.apply_symm_apply]
  rw [← h₁, ρ₁_apply_fst, ← D.lab₁_equiv_cellOf₁ Q, cellEnvelopeCoefficient_equiv]
  rfl

theorem coeff_cellOf₁_H (Q) (h : D.H.Idx) :
    cellEnvelopeCoefficient k D.rep₁ D.rep₁ (Sum.inr ⟨Sum.inr h, PUnit.unit, PUnit.unit⟩) (D.cellOf₁ Q) =
      (Q.2 h).1 := by
  have h₁ : ((D.ρ₁ (D.ρ₁.symm Q)).2 h).1 = (Q.2 h).1 := by rw [LinearEquiv.apply_symm_apply]
  rw [← h₁, ρ₁_apply_snd, ← D.lab₁_equiv_cellOf₁ Q, cellEnvelopeCoefficient_equiv]
  rfl

/-- Degree-zero paths of `L₁` transform by the ordinary substitution. -/
theorem hF₁ {u v : D.L₁.V} (q : GPath D.L₁.toFreeGradedQuiver u v) (hq : q.deg = 0)
    (α : D.repΓ₁.Idx u) (β : D.repΓ₁.Idx v) :
    (relationOrdinarySubst k).F (D.rep₁.evalPath q PUnit.unit PUnit.unit)
      (relationFullCoordOfCopy u α) (relationFullCoordOfCopy v β) = D.repΓ₁.evalPath q α β := by
  obtain ⟨q', rfl, hq'⟩ := D.E₁.exists_liftPath_of_deg_zero q hq
  rw [← D.E₁.restrictRep_evalPath, ← D.E₁.restrictRep_evalPath,
    MatrixRep.evalPath_congr D.restrict_rep₁, MatrixRep.evalPath_congr D.restrict_repΓ₁]
  exact relationOrdinarySubst_evalPath k q' hq' α β

/-- The distinguished generator of the substituted `W` term at a pair of copies. -/
abbrev wGammaIdx (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    (D.W.gamma m₀).Idx :=
  ⟨w, α.1, β.1, relationCoord _ α, relationCoord _ β⟩

theorem relationGammaCycleLift_apply_val {S : ProjSpec}
    (f : ProjBimod (relationVertexIdempotents k) S →ₗ[relationEnv k] relationProjectiveCycles k)
    (x : ProjBimod (relationVertexIdempotents k) (S.gamma m₀)) (t : ((relationGammaLabels k).spec (-2)).Idx) :
    ((relationGammaCycleLift k f x).1 t).1 =
      ((relationOrdinarySubst k).gammaMap ((relationProjectiveCycles k).subtype.comp f) x
        (relationGammaSpecEquiv k (-2) t)).1 := by
  unfold relationGammaCycleLift
  rfl

/-- The substituted reduced derivative of the differential of a generator of `W`. -/
theorem cellDeriv_wDiff (w : D.W.Idx) (α : RelationCopyIdx (D.W.src w)) (β : RelationCopyIdx (D.W.tgt w)) :
    cellDeriv D.repΓ₁ D.repΓ₁ (D.W.src w) (D.W.tgt w) α β (D.wDiff w) =
      D.cellOfΓ₁ (-((relationGammaCycleLift k (D.J.subtype.comp D.θ'))
          (ProjBimod.basisGen _ (D.wGammaIdx w α β))).1,
        -(relationOrdinarySubst k).gammaMap D.D₀' (ProjBimod.basisGen _ (D.wGammaIdx w α β))) := by
  have hx : cellDeriv D.repΓ₁ D.repΓ₁ (D.W.src w) (D.W.tgt w) α β (D.wDiff w) ∈
      (cellRightModule D.L₁ D.repΓ₁ D.repΓ₁).grading (-2) :=
    (cellDeriv_mem D.repΓ₁ D.repΓ₁ _ _ α β (D.wDiff_spec w).2.1).1
  have hP : D.cellOfΓ₁ (D.ρΓ₁ (D.labΓ₁.equiv (-2) ⟨_, hx⟩)) =
      cellDeriv D.repΓ₁ D.repΓ₁ (D.W.src w) (D.W.tgt w) α β (D.wDiff w) := by
    unfold cellOfΓ₁
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rw [← hP]
  congr 1
  have hD : cellDeriv D.rep₁ D.rep₁ (D.W.src w) (D.W.tgt w) PUnit.unit PUnit.unit (D.wDiff w) =
      D.cellOf₁ (D.wTarget w) := by
    rw [← foxDelta_of_mem_corner D.π₁ (D.wDiff_spec w).1]
    exact (D.wDiff_spec w).2.2.2
  have hchain := gammaDeriv_coeff k (relationOrdinarySubst k) D.rep₁ D.repΓ₁ (fun _ ↦ PUnit.unit)
    (fun {v} α ↦ relationFullCoordOfCopy v α) (fun q hq α β ↦ D.hF₁ q hq α β) (D.W.src w) (D.W.tgt w) α β
  have hneg : ∀ (y : relationEnv k) (p q : FullCoord m₀ × FullCoord m₀),
      -((relationOrdinarySubst k).gammaEnv y p q) = (relationOrdinarySubst k).gammaEnv (-y) p q :=
    fun y p q ↦ by rw [map_neg]; rfl
  refine Prod.ext (ProjBimod.ext_val fun t ↦ ?_) (ProjBimod.ext_val fun s ↦ ?_)
  · rw [ρΓ₁_apply_fst, cellEnvelopeCoefficient_equiv]
    rcases t with ⟨⟨v, γ, δ⟩ | ⟨g, γ, δ⟩, ht⟩
    · exact absurd (show (0 : ℤ) = -2 from ht) (by norm_num)
    · have ht' : (relationDGA k).deg g - 1 = -2 := ht
      have hc := D.coeff_cellOf₁_rel (D.wTarget w) g ht'
      refine (hchain (Sum.inl g) γ δ (D.wDiff w)).trans ?_
      rw [hD, hc]
      rw [ProjBimod.neg_apply_val, relationGammaCycleLift_apply_val]
      refine Eq.trans ?_ (congrArg Neg.neg (MatrixSubst.gammaMap_basisGen_val _ _ _ _)).symm
      rw [hneg]
      rfl
  · rw [ρΓ₁_apply_snd, cellEnvelopeCoefficient_equiv]
    obtain ⟨⟨⟨h, γ, δ⟩, hh⟩, rfl⟩ := D.newIdxΓ.surjective s
    rw [Equiv.symm_apply_apply]
    refine (hchain (Sum.inr h) γ δ (D.wDiff w)).trans ?_
    rw [hD]
    refine (congrArg (fun z ↦ (relationOrdinarySubst k).gammaEnv z
      (relationFullCoordOfCopy (D.W.src w) α, relationFullCoordOfCopy (D.W.tgt w) β)
      (relationFullCoordOfCopy (D.H.src h) γ, relationFullCoordOfCopy (D.H.tgt h) δ))
      (D.coeff_cellOf₁_H (D.wTarget w) h)).trans ?_
    rw [ProjBimod.neg_apply_val]
    refine Eq.trans ?_ (congrArg Neg.neg (MatrixSubst.gammaMap_basisGen_val _ _ _ _)).symm
    rw [hneg]
    rfl

end RelationBlockData

end GorensteinSymmetry.Part23
