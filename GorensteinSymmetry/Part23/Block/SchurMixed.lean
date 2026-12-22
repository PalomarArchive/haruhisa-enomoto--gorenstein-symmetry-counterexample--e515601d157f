module

public import GorensteinSymmetry.Part23.Block.SchurBoundary

/-! # The three Schur identities involving the original summands

The maps A₁ and B₁ select rows and columns. Their products with the inverse
therefore read off the three prescribed blocks, with zeros beyond their ranges.
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- A₁ selects the row numbered by `aTarget`. -/
lemma A1_mul_entry {S : ProjSpec} (B : ℕ) (hB : I.nA ≤ B)
    (X : ProjMat I.idemp (CommonSpec I.m B) S) (x : (I.W₀.gamma I.m).Idx) (y : S.Idx) :
    ((I.A1CommonMat B hB).mul X).entry x y = X.entry (I.aTarget B hB x) y := by
  rw [ProjMat.mul_entry, Fintype.sum_eq_single (I.aTarget B hB x)]
  · simp only [A1CommonMat, ↓reduceIte]
    exact X.corner_left (I.aTarget B hB x) y
  · intro c hc
    simp [A1CommonMat, hc]

/-- B₁ selects the column numbered by `bSource`. -/
lemma mul_B1_entry {S : ProjSpec} (B : ℕ) (hB : I.nA + I.nB ≤ B)
    (X : ProjMat I.idemp S (CommonSpec I.m B)) (x : S.Idx) (y : (I.STarg.gamma I.m).Idx) :
    (X.mul (I.B1PreCommonMat B hB)).entry x y = X.entry x (I.bSource B hB y) := by
  rw [ProjMat.mul_entry, Fintype.sum_eq_single (I.bSource B hB y)]
  · simp only [B1PreCommonMat, ↓reduceIte]
    exact X.corner_right x (I.bSource B hB y)
  · intro c hc
    simp [B1PreCommonMat, hc]

private lemma aTarget_coord (B : ℕ) (hB : I.nA ≤ B) (x : (I.W₀.gamma I.m).Idx) :
    (I.aTarget B hB x).2.2.2 = SpecialCoords.tIdx ∨ (I.aTarget B hB x).2.2.2 = I.coords.exchIdx := by
  dsimp only [aTarget, tCoordToIndex]
  cases I.targetTCoord (I.W₀.src x.1) x.2.1 x.2.2.2.1 with
  | common _ => exact Or.inl rfl
  | extra _ _ => exact Or.inr rfl

lemma aTarget_isSourcePos (B : ℕ) (hB : I.nA ≤ B) (x : (I.W₀.gamma I.m).Idx) :
    I.isSourcePos (I.aTarget B hB x).1.val (I.aTarget B hB x).2.2.2 :=
  .inl ⟨(I.eA _).isLt, I.aTarget_coord B hB x⟩

private lemma bSource_coord (B : ℕ) (hB : I.nA + I.nB ≤ B) (y : (I.STarg.gamma I.m).Idx) :
    (I.bSource B hB y).2.2.2 = SpecialCoords.tIdx ∨ (I.bSource B hB y).2.2.2 = I.coords.exchIdx := by
  dsimp only [bSource, tCoordToIndex]
  cases I.targetTCoord (I.STarg.tgt y.1) y.2.2.1 y.2.2.2.2 with
  | common _ => exact Or.inl rfl
  | extra _ _ => exact Or.inr rfl

lemma bSource_isTargetPos (B : ℕ) (hB : I.nA + I.nB ≤ B) (y : (I.STarg.gamma I.m).Idx) :
    I.isTargetPos (I.bSource B hB y).1.val (I.bSource B hB y).2.2.2 := by
  left
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (I.eB _).isLt _, I.bSource_coord B hB y⟩

private lemma chain_of_coord {z : CoordIndex I.m} (h : z = SpecialCoords.tIdx ∨ z = I.coords.exchIdx) :
    I.chainCoord z :=
  h.imp_right Or.inl

private lemma side_ne_coord {z : CoordIndex I.m} (i : Fin 7) (hi : 2 ≤ i.val)
    (h : z = SpecialCoords.tIdx ∨ z = I.coords.exchIdx) : I.coords.setAside i ≠ z := by
  rcases h with rfl|rfl
  · exact I.coord_ne_of_setAside (j := 0) (by omega)
  · exact I.coord_ne_of_setAside (j := 1) (by omega)

/-- Schur identity 2: `A₁ * P⁻¹ * R` at `(x, y)` equals `-A₀` on `embedDiag W₀` and `0` on `compSpec W₀`. -/
lemma schur_A0 (x : (I.W₀.gamma I.m).Idx) (y : (HPlusSpec I.BFinal).Idx) :
    ((I.A1CommonMat I.BFinal I.hBFinal_ge_nA).mul (I.PInvMat.mul I.RMat)).entry x y =
      if x = I.embedDiag I.W₀ x.1 then -(I.A0Mat I.BFinal I.hBFinal_ge_nA).entry x.1 y else 0 := by
  let σ := I.aTarget I.BFinal I.hBFinal_ge_nA x
  have hσ : I.isSourcePos σ.1.val σ.2.2.2 := I.aTarget_isSourcePos I.BFinal I.hBFinal_ge_nA x
  let τ : (CommonSpec I.m I.BFinal).Idx := (y.1, y.2.1, Vertex.p, I.coords.sRIdx)
  have hc := I.chain_of_coord (I.aTarget_coord I.BFinal I.hBFinal_ge_nA x)
  rw [I.A1_mul_entry, I.PInv_R σ y hc]
  by_cases hy_lt : y.1.val < I.nA
  · have hτ : I.isTargetPos τ.1.val τ.2.2.2 := Or.inr ⟨hy_lt, rfl⟩
    rw [I.PInvMat_entry_src_to_tgt σ τ hσ hτ]
    let σ₀ : (CommonSpec I.m I.B₀).Idx := I.aTarget I.B₀ I.nA_le_B₀ x
    let τ₀ : (CommonSpec I.m I.B₀).Idx := (⟨τ.1.val, I.isTargetPos_lt _ _ hτ⟩, τ.2)
    change I.T11Mat.entry σ₀ τ₀ + I.T12Mat.entry σ₀ τ₀ + I.T21Mat.entry σ₀ τ₀ = _
    have hn := I.side_ne_coord (z := τ₀.2.2.2) 4 (by decide)
    have h11 : I.T11Mat.entry σ₀ τ₀ = 0 := by
      by_contra h
      exact hn (I.T11Mat_support _ _ h).2.2.2 rfl
    have h21 : I.T21Mat.entry σ₀ τ₀ = 0 := by
      by_contra h
      exact hn (I.T21Mat_support _ _ h).2.2.2 rfl
    rw [h11, h21, zero_add, add_zero, ← I.A1_mul_entry I.B₀ I.nA_le_B₀ I.T12Mat x τ₀]
    unfold T12Mat
    rw [← ProjMat.mul_assoc, I.A1CommonMat_mul_A1SplitMat, ProjMat.id_mul]
    simp only [A0ToSRMat, τ₀, τ, hy_lt, and_true]
    split
    · rw [dite_eq_left y.2.2]
      rfl
    · rfl
  · have hn : ¬I.isTargetPos τ.1.val τ.2.2.2 := by
      rintro (⟨_, _, h⟩|⟨hlt, _⟩)
      · exact I.side_ne_coord 4 (by decide) h rfl
      · exact hy_lt hlt
    have hne : τ ≠ I.invPerm σ := by
      rw [I.invPerm_eq_self_of_five σ hc]
      exact fun e ↦ I.side_ne_coord 4 (by decide) (I.aTarget_coord I.BFinal I.hBFinal_ge_nA x)
        (congrArg (fun c : (CommonSpec I.m I.BFinal).Idx ↦ c.2.2.2) e)
    rw [I.PInv_off_blocks σ τ hne (.inr ⟨hn, I.coord_ne_of_setAside (i := 4) (j := 2) (by decide)⟩)]
    simp [A0Mat, hy_lt]

/-- Schur identity 3: `A₁ * P⁻¹ * B₁_pre = M11PreMat` (so `-B₁ ∘ P⁻¹ ∘ A₁ = Φ_comp`). -/
lemma schur_phiComp :
    (I.A1CommonMat I.BFinal I.hBFinal_ge_nA).mul
      (I.PInvMat.mul (I.B1PreCommonMat I.BFinal I.hBFinal_ge_B₀)) = I.M11PreMat := by
  ext x y
  let σ := I.aTarget I.BFinal I.hBFinal_ge_nA x
  let τ := I.bSource I.BFinal I.hBFinal_ge_B₀ y
  have hσ : I.isSourcePos σ.1.val σ.2.2.2 := I.aTarget_isSourcePos I.BFinal I.hBFinal_ge_nA x
  have hτ : I.isTargetPos τ.1.val τ.2.2.2 := I.bSource_isTargetPos I.BFinal I.hBFinal_ge_B₀ y
  rw [I.A1_mul_entry, I.mul_B1_entry, I.PInvMat_entry_src_to_tgt σ τ hσ hτ]
  let σ₀ : (CommonSpec I.m I.B₀).Idx := I.aTarget I.B₀ I.nA_le_B₀ x
  let τ₀ : (CommonSpec I.m I.B₀).Idx := I.bSource I.B₀ I.nA_add_nB_le_B₀ y
  change I.T11Mat.entry σ₀ τ₀ + I.T12Mat.entry σ₀ τ₀ + I.T21Mat.entry σ₀ τ₀ = I.M11PreMat.entry x y
  have h12 : I.T12Mat.entry σ₀ τ₀ = 0 := by
    by_contra hne
    have hlt := (I.T12Mat_support σ₀ τ₀ hne).2.1
    have hge : I.nA ≤ τ₀.1.val := Nat.le_add_right _ _
    omega
  have h21 : I.T21Mat.entry σ₀ τ₀ = 0 := by
    by_contra hne
    have hge := (I.T21Mat_support σ₀ τ₀ hne).1.1
    have hlt : σ₀.1.val < I.nA := (I.eA _).isLt
    omega
  rw [h12, h21, add_zero, add_zero]
  rw [← I.mul_B1_entry I.B₀ I.nA_add_nB_le_B₀ I.T11Mat σ₀ y,
    ← I.A1_mul_entry I.B₀ I.nA_le_B₀ _ x, T11Mat, ProjMat.mul_assoc,
    ← ProjMat.mul_assoc (I.A1CommonMat I.B₀ I.nA_le_B₀), I.A1CommonMat_mul_A1SplitMat,
    ProjMat.id_mul, ProjMat.mul_assoc, I.B1PreSecMat_mul_B1PreCommonMat, ProjMat.mul_id]

/-- Schur identity 4: `L * P⁻¹ * B₁_pre` at `((u, b), y)` equals `M21PreMat` on `u < B₀` and `0` on `u ≥ B₀`. -/
lemma schur_B0 (x : (WPlusSpec I.BFinal).Idx) (y : (I.STarg.gamma I.m).Idx) :
    (I.LMat.mul (I.PInvMat.mul (I.B1PreCommonMat I.BFinal I.hBFinal_ge_B₀))).entry x y =
      if h : x.1.val < I.B₀ then I.M21PreMat.entry (⟨x.1.val, h⟩, x.2) y else 0 := by
  rcases x with ⟨u, b⟩
  let τ := I.bSource I.BFinal I.hBFinal_ge_B₀ y
  have hτ : I.isTargetPos τ.1.val τ.2.2.2 := I.bSource_isTargetPos I.BFinal I.hBFinal_ge_B₀ y
  let σ : (CommonSpec I.m I.BFinal).Idx := (u, Vertex.p, b.1, I.coords.sLIdx)
  have hc := I.chain_of_coord (I.bSource_coord I.BFinal I.hBFinal_ge_B₀ y)
  rw [← ProjMat.mul_assoc, I.mul_B1_entry, I.L_PInv _ τ hc]
  by_cases hu : I.nA ≤ u.val ∧ u.val < I.B₀
  · have hσ : I.isSourcePos σ.1.val σ.2.2.2 := Or.inr ⟨hu.1, hu.2, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hu.2), I.PInvMat_entry_src_to_tgt σ τ hσ hτ]
    let σ₀ : (CommonSpec I.m I.B₀).Idx := (⟨u.val, hu.2⟩, Vertex.p, b.1, I.coords.sLIdx)
    let τ₀ : (CommonSpec I.m I.B₀).Idx := I.bSource I.B₀ I.nA_add_nB_le_B₀ y
    change I.T11Mat.entry σ₀ τ₀ + I.T12Mat.entry σ₀ τ₀ + I.T21Mat.entry σ₀ τ₀ =
      I.M21PreMat.entry (⟨u.val, hu.2⟩, b) y
    have h11 : I.T11Mat.entry σ₀ τ₀ = 0 := by
      by_contra hne
      have hlt := (I.T11Mat_support σ₀ τ₀ hne).1.1
      dsimp only [σ₀] at hlt; omega
    have h12 : I.T12Mat.entry σ₀ τ₀ = 0 := by
      by_contra hne
      have hlt := (I.T12Mat_support σ₀ τ₀ hne).1.1
      dsimp only [σ₀] at hlt; omega
    rw [h11, h12, zero_add, zero_add]
    rw [← I.mul_B1_entry I.B₀ I.nA_add_nB_le_B₀ I.T21Mat σ₀ y,
      T21Mat, ProjMat.mul_assoc, ProjMat.mul_assoc,
      I.B1PreSecMat_mul_B1PreCommonMat, ProjMat.mul_id]
    simp only [ProjMat.mul, sLToWPlusMat]
    rw [Fintype.sum_eq_single (⟨u.val, hu.2⟩, b)]
    · simp only [σ₀, and_self, ↓reduceIte]
      exact I.M21PreMat.corner_left (⟨u.val, hu.2⟩, b) y
    · intro x' hx'
      simp only [σ₀, and_true, true_and]
      have hne : ¬((⟨u.val, hu.2⟩ : Fin I.B₀) = x'.1 ∧ b.1 = x'.2.1) := by
        rintro ⟨h1, h2⟩; exact hx' (Prod.ext h1.symm (Subtype.ext h2.symm))
      rw [ite_eq_right hne, zero_mul]
  · have hn : ¬I.isSourcePos σ.1.val σ.2.2.2 := by
      rintro (⟨_, h⟩ | ⟨h1, h2, _⟩)
      · exact I.side_ne_coord 3 (by decide) h rfl
      · exact hu ⟨h1, h2⟩
    have hne : τ ≠ I.invPerm σ := by
      rw [I.invPerm_eq_self_of_five σ (.inr (.inr (.inr (.inl rfl))))]
      exact fun e ↦ I.side_ne_coord 3 (by decide) (I.bSource_coord I.BFinal I.hBFinal_ge_B₀ y)
        (congrArg (fun c : (CommonSpec I.m I.BFinal).Idx ↦ c.2.2.2) e.symm)
    rw [I.PInv_off_blocks σ τ hne (.inl ⟨hn, I.coord_ne_of_setAside (i := 3) (j := 2) (by decide)⟩)]
    by_cases hlt : u.val < I.B₀
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hnot_ge : ¬I.nA ≤ u.val := fun hge ↦ hu ⟨hge, hlt⟩
      simp [M21PreMat, hnot_ge]
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]

end BlockElimInput

end GorensteinSymmetry.Part23
