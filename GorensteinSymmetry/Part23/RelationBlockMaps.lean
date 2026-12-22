module

public import GorensteinSymmetry.Part23.RelationSubstitution

/-! # Matrix blocks indexed by the copies in the relation substitution -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable {k : Type u} [Field k]

/-- The copy index associated to a coordinate of the ordinary substitution. -/
def relationCopyOfCoord (v i : Vertex) (a : CoordIdx m₀ v i) : RelationCopyIdx v :=
  ⟨i, (@Fintype.equivFin (CoordIdx m₀ v i) (instFintypeCoordIdx m₀ v i)) a⟩

@[simp]
theorem relationCopyOfCoord_label (v i : Vertex) (a : CoordIdx m₀ v i) :
    (relationCopyOfCoord v i a).1 = i := rfl

@[simp]
theorem relationCoord_copyOfCoord (v i : Vertex) (a : CoordIdx m₀ v i) :
    relationCoord v (relationCopyOfCoord v i a) = a :=
  (@Fintype.equivFin (CoordIdx m₀ v i) (instFintypeCoordIdx m₀ v i)).symm_apply_apply a

@[simp]
theorem relationCopyOfCoord_coord (v : Vertex) (a : RelationCopyIdx v) :
    relationCopyOfCoord v a.1 (relationCoord v a) = a := by
  rcases a with ⟨i, a⟩
  exact congrArg (Sigma.mk i)
    ((@Fintype.equivFin (CoordIdx m₀ v i) (instFintypeCoordIdx m₀ v i)).apply_symm_apply a)

/-- A linear map of substituted spaces, viewed in its individual blocks. -/
def relationBlockEquiv (X Y : CRep k m₀) (v w : Vertex) :
    ((F'_obj k X).X v →ₗ[k] (F'_obj k Y).X w) ≃ₗ[k]
      (∀ (α : RelationCopyIdx v) (β : RelationCopyIdx w), X.X α.1 →ₗ[k] Y.X β.1) :=
  (matrixLinearEquiv v w).trans
    { toFun := fun f α β ↦ f α.1 β.1 (relationCoord v α) (relationCoord w β)
      invFun := fun f i j a b ↦ f (relationCopyOfCoord v i a) (relationCopyOfCoord w j b)
      left_inv := by
        intro f
        funext i j a b
        dsimp only [relationCopyOfCoord_label]
        rw [relationCoord_copyOfCoord, relationCoord_copyOfCoord]
      right_inv := by
        intro f
        funext α β
        rcases α with ⟨i, a⟩
        rcases β with ⟨j, b⟩
        let e : CoordIdx m₀ v i ≃ Fin (multMatrix m₀ v i) :=
          @Fintype.equivFin (CoordIdx m₀ v i) (instFintypeCoordIdx m₀ v i)
        let e' : CoordIdx m₀ w j ≃ Fin (multMatrix m₀ w j) :=
          @Fintype.equivFin (CoordIdx m₀ w j) (instFintypeCoordIdx m₀ w j)
        change f ⟨i, e (e.symm a)⟩ ⟨j, e' (e'.symm b)⟩ = f ⟨i, a⟩ ⟨j, b⟩
        rw [e.apply_symm_apply, e'.apply_symm_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The block is obtained by inserting the input and reading the output in
the specified matrix positions. -/
theorem relationBlockEquiv_apply (X Y : CRep k m₀) (v w : Vertex)
    (f : (F'_obj k X).X v →ₗ[k] (F'_obj k Y).X w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) (x : X.X α.1) :
    relationBlockEquiv X Y v w f α β x =
      f (MatrixSpace.single (k := k) v α.1 (relationCoord v α) x) β.1 (relationCoord w β) :=
  rfl

/-- Transforming the relation substitution to blocks selects the specified
entry of each substituted relation. -/
theorem relationBlockEquiv_substRelPullback (X Y : CRep k m₀)
    (f : ARelAssign k X Y) (r : ARel)
    (α : RelationCopyIdx r.src) (β : RelationCopyIdx r.tgt) :
    relationBlockEquiv X Y r.src r.tgt (substRelPullback k X Y f r) α β =
      evalRelPoly k f (substRel k r α.1 β.1 (relationCoord r.src α) (relationCoord r.tgt β)) := by
  apply LinearMap.ext
  intro x
  change matrixLinearEquiv r.src r.tgt (substRelPullback k X Y f r)
    α.1 β.1 (relationCoord r.src α) (relationCoord r.tgt β) x = _
  let M : ∀ i j : Vertex, CoordIdx m₀ r.src i → CoordIdx m₀ r.tgt j → (X.X i →ₗ[k] Y.X j) :=
    fun i j a b ↦ evalRelPoly k f (substRel k r i j a b)
  change matrixLinearEquiv r.src r.tgt ((matrixLinearEquiv r.src r.tgt).symm M)
    α.1 β.1 (relationCoord r.src α) (relationCoord r.tgt β) x =
      M α.1 β.1 (relationCoord r.src α) (relationCoord r.tgt β) x
  rw [LinearEquiv.apply_symm_apply]

/-- Block entries of a composite are the sums over intermediate copies. -/
theorem relationBlockEquiv_comp_apply (X Y Z : CRep k m₀) (u v w : Vertex)
    (f : (F'_obj k X).X u →ₗ[k] (F'_obj k Y).X v)
    (g : (F'_obj k Y).X v →ₗ[k] (F'_obj k Z).X w)
    (α : RelationCopyIdx u) (β : RelationCopyIdx w) (x : X.X α.1) :
    relationBlockEquiv X Z u w (g.comp f) α β x =
      ∑ γ : RelationCopyIdx v,
        relationBlockEquiv Y Z v w g γ β (relationBlockEquiv X Y u v f α γ x) := by
  let y : MatrixSpace m₀ Y.X v := f (MatrixSpace.single (k := k) u α.1 (relationCoord u α) x)
  let g' : MatrixSpace m₀ Y.X v →ₗ[k] MatrixSpace m₀ Z.X w := g
  let terms (δ : Σ i : Vertex, CoordIdx m₀ v i) :=
    g' (MatrixSpace.single (k := k) v δ.1 δ.2 (y δ.1 δ.2)) β.1 (relationCoord w β)
  simp only [relationBlockEquiv_apply]
  change g' y β.1 (relationCoord w β) = _
  have hy : ∑ i : Vertex, ∑ c : CoordIdx m₀ v i, MatrixSpace.single (k := k) v i c (y i c) = y :=
    MatrixSpace.sum_single v y
  conv_lhs => rw [← hy]
  simp only [map_sum, Finset.sum_apply]
  have hs : (∑ δ, terms δ) = ∑ i : Vertex, ∑ c : CoordIdx m₀ v i, terms ⟨i, c⟩ :=
    Fintype.sum_sigma terms
  change (∑ i : Vertex, ∑ c : CoordIdx m₀ v i, terms ⟨i, c⟩) =
    ∑ γ : RelationCopyIdx v, terms ⟨γ.1, relationCoord v γ⟩
  rw [← hs]
  symm
  exact Fintype.sum_equiv (relationCopyEquiv v) _ terms (fun _ ↦ rfl)

/-- The block of a substituted variation is the derivative of the arrow's
matrix entry. -/
theorem relationBlockEquiv_variationFun (X Y : CRep k m₀)
    (f : CVariation k X Y) {v w : Vertex} (g : CArrow m₀ v w)
    (α : RelationCopyIdx v) (β : RelationCopyIdx w) :
    relationBlockEquiv X Y v w (F'_variationFun k X Y f g) α β =
      evalPolyDeriv k X Y f (substArrow k g α.1 β.1 (relationCoord v α) (relationCoord w β)) := by
  apply LinearMap.ext
  intro x
  let M : ∀ i j : Vertex, CoordIdx m₀ v i → CoordIdx m₀ w j → (X.X i →ₗ[k] Y.X j) :=
    fun i j a b ↦ evalPolyDeriv k X Y f (substArrow k g i j a b)
  change matrixLinearEquiv v w ((matrixLinearEquiv v w).symm M)
    α.1 β.1 (relationCoord v α) (relationCoord w β) x =
      M α.1 β.1 (relationCoord v α) (relationCoord w β) x
  rw [LinearEquiv.apply_symm_apply]

end GorensteinSymmetry.Part23
