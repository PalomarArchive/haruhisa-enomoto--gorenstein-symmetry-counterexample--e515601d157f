module

public import GorensteinSymmetry.Part1.RelationIdentities

/-! # Derivations on matrix units

The commutator values on the position algebra are removed by an inner
derivation. The argument uses the product and unit identities on matrix units.
-/

@[expose] public section

namespace GorensteinSymmetry.Part1.HomOp

universe u

variable {k : Type u} [Field k] {L L' : Vertex → Type u}
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
  [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)]

/-- Values satisfying the Leibniz identities on a full set of matrix units
are obtained by commuting with a single operator. This only uses products
in the target algebra and its diagonal sum, so the formula is valid over
every field. -/
theorem matrixUnitDerivation_inner_formula
    {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι)
    (E : ι → ι → EndOp k L) (F : ι → ι → EndOp k L')
    (d : ι → ι → HomOp k L L')
    (hF : ∀ i j a b, F i j * F a b = if j = a then F i b else 0)
    (hdiag : ∑ i, F i i = 1)
    (hd : ∀ i j a b, lmul (F i j) (d a b) + rmul (d i j) (E a b) =
      if j = a then d i b else 0) :
    ∀ a b, d a b = lmul (F a b) (∑ i, lmul (F i o) (d o i)) -
      rmul (∑ i, lmul (F i o) (d o i)) (E a b) := by
  let N := ∑ i, lmul (F i o) (d o i)
  intro a b
  change d a b = lmul (F a b) N - rmul N (E a b)
  have hleft : lmul (F a b) N = lmul (F a o) (d o b) := by
    rw [lmul_sum]
    simp only [← lmul_assoc, hF]
    rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hi
      rw [ite_eq_right (Ne.symm hi), zero_lmul]
    · simp
  have hsum := congrArg (fun f : ι → HomOp k L L' ↦ ∑ i, f i)
    (funext fun i ↦ congrArg (lmul (F i o)) (hd o i a b))
  have hsumL : (∑ i, lmul (F i o) (lmul (F o i) (d a b))) = d a b := by
    simp only [← lmul_assoc, hF, ite_true]
    rw [← sum_lmul, hdiag, one_lmul]
  have hsumR : (∑ i, lmul (F i o) (if i = a then d o b else 0)) =
      lmul (F a o) (d o b) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      rw [ite_eq_right hi, lmul_zero]
    · simp
  change (∑ i, lmul (F i o) (lmul (F o i) (d a b) + rmul (d o i) (E a b))) =
    (∑ i, lmul (F i o) (if i = a then d o b else 0)) at hsum
  simp only [lmul_add, Finset.sum_add_distrib, lmul_rmul_assoc] at hsum
  rw [hsumL, ← sum_rmul, hsumR, ← hleft] at hsum
  exact eq_sub_of_add_eq hsum

/-- An inner operator for a derivation of a position matrix algebra. -/
theorem exists_inner_of_matrixUnitDerivation
    {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι)
    (E : ι → ι → EndOp k L) (F : ι → ι → EndOp k L')
    (d : ι → ι → HomOp k L L')
    (hF : ∀ i j a b, F i j * F a b = if j = a then F i b else 0)
    (hdiag : ∑ i, F i i = 1)
    (hd : ∀ i j a b, lmul (F i j) (d a b) + rmul (d i j) (E a b) =
      if j = a then d i b else 0) :
    ∃ N : HomOp k L L', ∀ a b, d a b = lmul (F a b) N - rmul N (E a b) :=
  ⟨∑ i, lmul (F i o) (d o i), matrixUnitDerivation_inner_formula o E F d hF hdiag hd⟩

/-- The commutator of a homogeneous operator with the two evaluations of a
matrix unit. -/
noncomputable def unitCommutator (e : EndOp k L) (f : EndOp k L') (N : HomOp k L L') : HomOp k L L' :=
  lmul f N - rmul N e

private theorem unitCommutator_add (e : EndOp k L) (f : EndOp k L') (M N : HomOp k L L') :
    unitCommutator e f (M + N) = unitCommutator e f M + unitCommutator e f N := by
  unfold unitCommutator
  rw [lmul_add, add_rmul]
  abel

private theorem unitCommutator_sub (e : EndOp k L) (f : EndOp k L') (M N : HomOp k L L') :
    unitCommutator e f (M - N) = unitCommutator e f M - unitCommutator e f N := by
  unfold unitCommutator
  rw [lmul_sub, sub_rmul]
  abel

private theorem unitCommutator_sum {ι : Type*} (s : Finset ι) (e : EndOp k L) (f : EndOp k L')
    (M : ι → HomOp k L L') :
    unitCommutator e f (∑ i ∈ s, M i) = ∑ i ∈ s, unitCommutator e f (M i) := by
  unfold unitCommutator
  rw [lmul_sum, sum_rmul, Finset.sum_sub_distrib]

theorem unitCommutator_mul (e₁ e₂ : EndOp k L) (f₁ f₂ : EndOp k L') (N : HomOp k L L') :
    unitCommutator (e₁ * e₂) (f₁ * f₂) N =
      lmul f₁ (unitCommutator e₂ f₂ N) + rmul (unitCommutator e₁ f₁ N) e₂ := by
  unfold unitCommutator
  rw [lmul_assoc, rmul_assoc, lmul_sub, sub_rmul, lmul_rmul_assoc]
  abel

private theorem unitCommutator_lmul (e : EndOp k L) (f g : EndOp k L') (h : f * g = g * f)
    (N : HomOp k L L') : unitCommutator e f (lmul g N) = lmul g (unitCommutator e f N) := by
  unfold unitCommutator
  rw [← lmul_assoc, h, lmul_assoc, lmul_sub, lmul_rmul_assoc]

private theorem unitCommutator_comm (e₁ e₂ : EndOp k L) (f₁ f₂ : EndOp k L')
    (he : e₁ * e₂ = e₂ * e₁) (hf : f₁ * f₂ = f₂ * f₁) (N : HomOp k L L') :
    unitCommutator e₁ f₁ (unitCommutator e₂ f₂ N) = unitCommutator e₂ f₂ (unitCommutator e₁ f₁ N) := by
  unfold unitCommutator
  simp only [lmul_sub, sub_rmul, ← lmul_assoc, ← rmul_assoc, lmul_rmul_assoc]
  rw [he, hf]
  abel

/-- The inner corrections for commuting position algebras combine into one
operator when their commutator values obey the cross-position identities. -/
theorem exists_inner_of_commuting_matrixUnitDerivations
    {P ι : Type} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] (o : ι)
    (E : P → ι → ι → EndOp k L) (F : P → ι → ι → EndOp k L')
    (d : P → ι → ι → HomOp k L L')
    (hE : ∀ p i j a b, E p i j * E p a b = if j = a then E p i b else 0)
    (hF : ∀ p i j a b, F p i j * F p a b = if j = a then F p i b else 0)
    (hdiag : ∀ p, ∑ i, F p i i = 1)
    (hd : ∀ p i j a b, lmul (F p i j) (d p a b) + rmul (d p i j) (E p a b) =
      if j = a then d p i b else 0)
    (hEc : ∀ p q, p ≠ q → ∀ i j a b, E p i j * E q a b = E q a b * E p i j)
    (hFc : ∀ p q, p ≠ q → ∀ i j a b, F p i j * F q a b = F q a b * F p i j)
    (hdc : ∀ p q, p ≠ q → ∀ i j a b,
      unitCommutator (E p i j) (F p i j) (d q a b) = unitCommutator (E q a b) (F q a b) (d p i j)) :
    ∃ N : HomOp k L L', ∀ p a b, d p a b = unitCommutator (E p a b) (F p a b) N := by
  have existsOn (s : Finset P) : ∃ N : HomOp k L L',
      ∀ p ∈ s, ∀ a b, d p a b = unitCommutator (E p a b) (F p a b) N := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    | insert p s hp ih =>
      obtain ⟨N, hN⟩ := ih
      let r (a b : ι) := d p a b - unitCommutator (E p a b) (F p a b) N
      let M := ∑ i, lmul (F p i o) (r o i)
      have hr : ∀ i j a b, lmul (F p i j) (r a b) + rmul (r i j) (E p a b) =
          if j = a then r i b else 0 := by
        intro i j a b
        unfold r
        rw [lmul_sub, sub_rmul, sub_add_sub_comm, hd,
          ← unitCommutator_mul, hE, hF]
        by_cases h : j = a
        · simp [h]
        · simp [h, unitCommutator]
      refine ⟨N + M, fun q hq a b ↦ ?_⟩
      rw [unitCommutator_add]
      rcases Finset.mem_insert.mp hq with rfl | hq
      · have hM : r a b = unitCommutator (E q a b) (F q a b) M :=
          matrixUnitDerivation_inner_formula o (E q) (F q) r (hF q) (hdiag q) hr a b
        rw [← hM]
        unfold r
        abel
      · have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
        have hM : unitCommutator (E q a b) (F q a b) M = 0 := by
          unfold M
          rw [unitCommutator_sum]
          apply Finset.sum_eq_zero
          intro i _
          rw [unitCommutator_lmul _ _ _ (hFc q p hqp a b i o)]
          unfold r
          rw [unitCommutator_sub,
            unitCommutator_comm _ _ _ _ (hEc q p hqp a b o i) (hFc q p hqp a b o i),
            hdc q p hqp a b o i, hN q hq a b, sub_self, lmul_zero]
        rw [hM, add_zero]
        exact hN q hq a b
  obtain ⟨N, hN⟩ := existsOn Finset.univ
  exact ⟨N, fun p ↦ hN p (Finset.mem_univ p)⟩

end GorensteinSymmetry.Part1.HomOp
