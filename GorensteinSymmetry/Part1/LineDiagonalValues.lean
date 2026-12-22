module

public import GorensteinSymmetry.Part1.RelationIdentities

/-! # Diagonal masks acting on relation values -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

variable {k : Type u} [Field k]

/-- A mask that is unchanged by updates outside a set of positions depends
only on the entries at those positions. -/
theorem mask_eq_of_eq_on_positions (S : Finset (Fin 26)) (m : ℕ) (mask : PosVec m → Bool)
    (h : ∀ p ∉ S, ∀ (x : PosVec m) (a : Fin m), mask (Function.update x p a) = mask x)
    (x y : PosVec m) (hxy : ∀ p ∈ S, x p = y p) : mask x = mask y := by
  classical
  let z (A : Finset (Fin 26)) (p : Fin 26) := if p ∈ A then y p else x p
  have hz (A : Finset (Fin 26)) : Disjoint A S → mask (z A) = mask x := by
    induction A using Finset.induction_on with
    | empty =>
      intro _
      have he : z ∅ = x := by funext p; simp [z]
      rw [he]
    | insert p A hp ih =>
      intro hd
      rw [Finset.disjoint_insert_left] at hd
      have he : z (insert p A) = Function.update (z A) p (y p) := by
        funext q
        by_cases hq : q = p
        · subst q; simp [z]
        · simp [z, hq, Function.update_of_ne]
      rw [he, h p hd.1, ih hd.2]
  have he : z (Finset.univ \ S) = y := by
    funext p
    by_cases hp : p ∈ S
    · simp [z, hp, hxy p hp]
    · simp [z, hp]
  rw [← he, hz _ Finset.sdiff_disjoint]

theorem posD_eq_diagMask (p : Fin 26) (a : Fin m₀) :
    posD (k := k) p a = diagMask (fun x : PosVec m₀ ↦ decide (x p = a)) := by
  ext y x
  by_cases h : y = x
  · subst y
    by_cases hx : x p = a
    · have hu : Function.update x p a = x := by rw [← hx, Function.update_eq_self]
      simp [posD, posUnit, diagMask, hx, hu]
    · simp [posD, posUnit, diagMask, hx]
  · have hn : ¬(y = Function.update x p a ∧ x p = a) := by
      rintro ⟨hy, ha⟩
      exact h (by rw [hy, ← ha, Function.update_eq_self])
    rw [posD, posUnit, ite_eq_right hn, diagMask, Matrix.diagonal_apply_ne _ h]

theorem evalCommonOp_ofPosMat (X : CRep k m₀) (M : Vertex → PosMat k m₀) :
    X.evalCommonOp (CommonOp.ofPosMat M) = EndOp.ofPosMat M := by
  funext i j x z
  by_cases hij : i = j
  · subst j
    simp [EndOp.ofPosMat, CommonOp.ofPosMat, CRep.evalCommonOp, X.evalPoly_smul]
  · simp [EndOp.ofPosMat, CommonOp.ofPosMat, CRep.evalCommonOp, hij]

theorem evalCommonOp_ofUniformPosMat (X : CRep k m₀) (M : PosMat k m₀) :
    X.evalCommonOp (CommonOp.ofUniformPosMat M) = EndOp.ofUniformPosMat M :=
  evalCommonOp_ofPosMat X (fun _ ↦ M)

namespace HomOp

variable {L L' : Vertex → Type u}
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
  [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)]

theorem diagMask_lmul (mask : PosVec m₀ → Bool) (M : HomOp k L L') (i j : Vertex) (x z : PosVec m₀) :
    lmul (EndOp.ofUniformPosMat (diagMask mask)) M i j x z =
      (if mask z then (1 : k) else 0) • M i j x z := by
  unfold EndOp.ofUniformPosMat
  rw [ofPosMat_lmul, Finset.sum_eq_single z]
  · simp [diagMask]
  · intro y _ hy
    rw [diagMask, Matrix.diagonal_apply_ne _ hy.symm, zero_smul]
  · simp

theorem rmul_diagMask (mask : PosVec m₀ → Bool) (M : HomOp k L L') (i j : Vertex) (x z : PosVec m₀) :
    rmul M (EndOp.ofUniformPosMat (diagMask mask)) i j x z =
      (if mask x then (1 : k) else 0) • M i j x z := by
  unfold EndOp.ofUniformPosMat
  rw [rmul_ofPosMat, Finset.sum_eq_single x]
  · simp [diagMask]
  · intro y _ hy
    rw [diagMask, Matrix.diagonal_apply_ne _ hy, zero_smul]
  · simp

/-- The diagonal commutations force a value to preserve the selected
coordinates. On those blocks the idempotence equation of a Boolean mask
forces the value to vanish over any field. -/
theorem eq_zero_of_diagMask (M : HomOp k L L') (mask : PosVec m₀ → Bool) (S : Finset (Fin 26))
    (hmask : ∀ x y : PosVec m₀, (∀ p ∈ S, x p = y p) → mask x = mask y)
    (hD : ∀ p ∈ S, ∀ a : Fin m₀,
      lmul (EndOp.ofUniformPosMat (posD p a)) M = rmul M (EndOp.ofUniformPosMat (posD p a)))
    (hZ : M = lmul (EndOp.ofUniformPosMat (diagMask mask)) M + rmul M (EndOp.ofUniformPosMat (diagMask mask))) :
    M = 0 := by
  funext i j x z
  change M i j x z = 0
  by_contra hne
  have he : ∀ p ∈ S, x p = z p := by
    intro p hp
    by_contra h
    have hh := congrArg (fun N : HomOp k L L' ↦ N i j x z) (hD p hp (x p))
    rw [posD_eq_diagMask, diagMask_lmul, rmul_diagMask] at hh
    have h' : z p ≠ x p := Ne.symm h
    simp [h'] at hh
    exact hne hh.symm
  have hh := congrArg (fun N : HomOp k L L' ↦ N i j x z) hZ
  change M i j x z = _ + _ at hh
  rw [diagMask_lmul, rmul_diagMask, hmask x z he] at hh
  cases h : mask z with
  | false => apply hne; simpa [h] using hh
  | true =>
    apply hne
    have hz : M i j x z = M i j x z + M i j x z := by simpa [h] using hh
    exact (add_left_cancel ((add_zero (M i j x z)).trans hz)).symm

end HomOp

end GorensteinSymmetry.Part1
