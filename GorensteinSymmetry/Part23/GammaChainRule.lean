module

public import GorensteinSymmetry.Part23.GammaPathCoefficients

/-! # Substituted derivative coefficients in all degrees

Over degree-zero coefficients the reduced derivative of any path is the sum of
its cuts, since the outside paths of a cut at a nonzero-degree position vanish.
If an ordinary matrix substitution transforms the degree-zero paths of one
representation into those of another, it transforms all derivative coefficients
in the same way. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra
open scoped TensorProduct

universe u

variable (k : Type u) [Field k]
variable {T : FreeGradedQuiverDGA k} {A : Type u} [Ring A] [Algebra k A]

theorem matGen_eq_zero_of_deg_ne (R : MatrixRep T (degreeZero k A))
    (g : T.G) (hg : T.deg g ≠ 0) (α : R.Idx (T.src g)) (β : R.Idx (T.tgt g)) :
    R.matGen g α β = 0 := by
  have h := R.matGen_mem g α β
  simpa [degreeZero, degreeZeroGrading, hg] using h

theorem evalPath_eq_zero_of_deg_ne (R : MatrixRep T (degreeZero k A)) {u v : T.V}
    (p : GPath T.toFreeGradedQuiver u v) (hp : p.deg ≠ 0) (α : R.Idx u) (β : R.Idx v) :
    R.evalPath p α β = 0 := by
  have h := R.evalPath_mem p α β
  simpa [degreeZero, degreeZeroGrading, hp] using h

private theorem cellLeftSMul_listSum' {B₂ : DifferentialGradedAlgebra.{u, u} k}
    {R₁ : MatrixRep T (degreeZero k A)} {R₂ : MatrixRep T B₂} {ι : Type*}
    (a : (degreeZero k A).A) (l : List ι) (f : ι → CellCarrier T R₁ R₂) :
    cellLeftSMul a (l.map f).sum = (l.map (fun i ↦ cellLeftSMul a (f i))).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [cellLeftSMul_add, ih]

private theorem listSum_sum' {ι X M : Type*} [Fintype ι] [AddCommMonoid M]
    (l : List X) (f : ι → X → M) :
    (∑ i, (l.map (f i)).sum) = (l.map (fun x ↦ ∑ i, f i x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finset.sum_add_distrib, ih]

/-- Over degree-zero left coefficients, the derivative of every path is the
sum of its cuts. -/
theorem cellDerivPath_eq_cuts' {B₂ : DifferentialGradedAlgebra.{u, u} k}
    (R₁ : MatrixRep T (degreeZero k A)) (R₂ : MatrixRep T B₂)
    {u w : T.V} (p : GPath T.toFreeGradedQuiver u w) (α : R₁.Idx u) (β : R₂.Idx w) :
    cellDerivPath R₁ R₂ p α β = ((CellPathCut.ofPath p).map (evalCellPathCut k R₁ R₂ α β)).sum := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    simp only [cellDerivPath, CellPathCut.ofPath, List.map_cons, List.sum_cons, List.map_map,
      evalCellPathCut_first k R₁ R₂]
    apply congrArg₂ (· + ·) rfl
    let C := CellPathCut.ofPath p
    let F (γ : R₁.Idx (T.tgt g)) (c : CellPathCut T.toFreeGradedQuiver (T.tgt g) _) :=
      cellLeftSMul (R₁.matGen g α γ) (evalCellPathCut k R₁ R₂ γ β c)
    have hprep : (C.map (evalCellPathCut k R₁ R₂ α β ∘ CellPathCut.prepend g)).sum =
        ∑ γ, (C.map (F γ)).sum :=
      (congrArg (fun f ↦ (C.map f).sum)
        (funext fun c ↦ evalCellPathCut_prepend k R₁ R₂ g c α β)).trans (listSum_sum' C F).symm
    rw [hprep]
    by_cases hg : T.deg g = 0
    · rw [hg, Int.negOnePow_zero, Units.val_one, one_zsmul]
      refine Finset.sum_congr rfl (fun γ _ ↦ ?_)
      rw [ih γ β]
      exact cellLeftSMul_listSum' k _ _ _
    · have h0 : ∀ γ, R₁.matGen g α γ = 0 := fun γ ↦ matGen_eq_zero_of_deg_ne k R₁ g hg α γ
      have hz : ∀ γ, (C.map (F γ)).sum = 0 := fun γ ↦ by
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        change cellLeftSMul (R₁.matGen g α γ) _ = 0
        rw [h0 γ]
        exact cellLeftSMul_zero_left _
      have hz' : ∀ γ, cellLeftSMul (R₁.matGen g α γ) (cellDerivPath R₁ R₂ p γ β) = 0 := fun γ ↦ by
        rw [h0 γ]
        exact cellLeftSMul_zero_left _
      simp only [hz, hz', Finset.sum_const_zero, smul_zero]

section Gamma

variable {E : VertexIdempotents k A} {m : ℕ} (F : MatrixSubst E m)
variable (D Γ : MatrixRep T (degreeZero k A)) (ι : ∀ v, D.Idx v) (c : ∀ {v : T.V}, Γ.Idx v → FullCoord m)

/-- The coefficient of one cut transforms by the substitution. -/
theorem gammaCut_coeff
    (hF : ∀ {u v : T.V} (q : GPath T.toFreeGradedQuiver u v), q.deg = 0 → ∀ (α : Γ.Idx u) (β : Γ.Idx v),
      F.F (D.evalPath q (ι u) (ι v)) (c α) (c β) = Γ.evalPath q α β)
    {u w : T.V} (α : Γ.Idx u) (β : Γ.Idx w) (g : T.G) (γ : Γ.Idx (T.src g)) (δ : Γ.Idx (T.tgt g))
    (C : CellPathCut T.toFreeGradedQuiver u w) :
    cellEnvelopeCoefficient k Γ Γ (Sum.inr ⟨g, γ, δ⟩) (evalCellPathCut k Γ Γ α β C) =
      F.gammaEnv
        (cellEnvelopeCoefficient k D D (Sum.inr ⟨g, ι _, ι _⟩) (evalCellPathCut k D D (ι u) (ι w) C))
        (c α, c β) (c γ, c δ) := by
  by_cases h : C.g = g
  · subst g
    rw [cellEnvelopeCoefficient_cut k Γ Γ C α β γ δ, cellEnvelopeCoefficient_cut k D D C (ι u) (ι w),
      MatrixSubst.gammaEnv_tmul]
    by_cases hL : C.leftPath.deg = 0
    · by_cases hR : C.rightPath.deg = 0
      · exact congrArg₂ (fun x y : A ↦ x ⊗ₜ[k] MulOpposite.op y) (hF _ hL α γ).symm (hF _ hR δ β).symm
      · change _ = F.F _ _ _ ⊗ₜ[k] MulOpposite.op (F.F (D.evalPath C.rightPath _ _) _ _)
        rw [evalPath_eq_zero_of_deg_ne k Γ _ hR, evalPath_eq_zero_of_deg_ne k D _ hR, map_zero]
        simp
    · change _ = F.F (D.evalPath C.leftPath _ _) _ _ ⊗ₜ[k] _
      rw [evalPath_eq_zero_of_deg_ne k Γ _ hL, evalPath_eq_zero_of_deg_ne k D _ hL, map_zero]
      simp
  · rw [cellEnvelopeCoefficient_cut_other k Γ Γ C α β g γ δ h,
      cellEnvelopeCoefficient_cut_other k D D C (ι u) (ι w) g (ι _) (ι _) h, map_zero]
    rfl

/-- The coefficients of the derivative of a path transform by the substitution. -/
theorem gammaDerivPath_coeff
    (hF : ∀ {u v : T.V} (q : GPath T.toFreeGradedQuiver u v), q.deg = 0 → ∀ (α : Γ.Idx u) (β : Γ.Idx v),
      F.F (D.evalPath q (ι u) (ι v)) (c α) (c β) = Γ.evalPath q α β)
    {u w : T.V} (p : GPath T.toFreeGradedQuiver u w) (α : Γ.Idx u) (β : Γ.Idx w) (g : T.G)
    (γ : Γ.Idx (T.src g)) (δ : Γ.Idx (T.tgt g)) :
    cellEnvelopeCoefficient k Γ Γ (Sum.inr ⟨g, γ, δ⟩) (cellDerivPath Γ Γ p α β) =
      F.gammaEnv
        (cellEnvelopeCoefficient k D D (Sum.inr ⟨g, ι _, ι _⟩) (cellDerivPath D D p (ι u) (ι w)))
        (c α, c β) (c γ, c δ) := by
  rw [cellDerivPath_eq_cuts' k Γ Γ p α β, cellDerivPath_eq_cuts' k D D p (ι u) (ι w)]
  let G : EnvAlg k A →ₗ[k] EnvAlg k A :=
    (Matrix.entryLinearMap k (EnvAlg k A) (c α, c β) (c γ, c δ)).comp F.gammaEnv
  change _ = G _
  simp only [map_list_sum, List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left (fun C _ ↦ gammaCut_coeff k F D Γ ι c hF α β g γ δ C)

/-- The coefficients of the derivative of any element transform by the substitution. -/
theorem gammaDeriv_coeff
    (hF : ∀ {u v : T.V} (q : GPath T.toFreeGradedQuiver u v), q.deg = 0 → ∀ (α : Γ.Idx u) (β : Γ.Idx v),
      F.F (D.evalPath q (ι u) (ι v)) (c α) (c β) = Γ.evalPath q α β)
    (u w : T.V) (α : Γ.Idx u) (β : Γ.Idx w) (g : T.G)
    (γ : Γ.Idx (T.src g)) (δ : Γ.Idx (T.tgt g)) (x : PathAlg k T.toFreeGradedQuiver) :
    cellEnvelopeCoefficient k Γ Γ (Sum.inr ⟨g, γ, δ⟩) (cellDeriv Γ Γ u w α β x) =
      F.gammaEnv
        (cellEnvelopeCoefficient k D D (Sum.inr ⟨g, ι _, ι _⟩) (cellDeriv D D u w (ι u) (ι w) x))
        (c α, c β) (c γ, c δ) := by
  let G : EnvAlg k A →ₗ[k] EnvAlg k A :=
    (Matrix.entryLinearMap k (EnvAlg k A) (c α, c β) (c γ, c δ)).comp F.gammaEnv
  change _ = G _
  induction x using PathAlg.induction_word with
  | zero => simp only [map_zero]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul a x hx => simp only [map_smul, hx]
  | ofWord W =>
    rcases W with ⟨u', w', p⟩
    simp only [cellDeriv, PathAlg.liftWord_ofWord]
    by_cases hu : u' = u
    · subst hu
      by_cases hw : w' = w
      · subst hw
        simp only [↓reduceDIte]
        exact gammaDerivPath_coeff k F D Γ ι c hF p α β g γ δ
      · simp only [↓reduceDIte, hw, map_zero]
    · simp only [hu, ↓reduceDIte, map_zero]

end Gamma

end GorensteinSymmetry.Part23
