module

public import GorensteinSymmetry.Part23.RelationProjectiveCounts

/-! # Projective counts in the reduced relation comparison -/

public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

/-- The substituted cell indices are exactly the two copied endpoint
indices in the ordinary substitution on projectives. -/
@[expose] def relationGammaSpecEquiv (n : ℤ) : (relationGammaSpec k n).Idx ≃ ((relationDiagSpec k n).gamma m₀).Idx where
  toFun
    | ⟨Sum.inl ⟨v, α, β⟩, hv⟩ =>
        ⟨⟨Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩, hv⟩, α.1, β.1, relationCoord v α, relationCoord v β⟩
    | ⟨Sum.inr ⟨g, α, β⟩, hg⟩ =>
        ⟨⟨Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩, hg⟩, α.1, β.1,
          relationCoord ((relationDGA k).src g) α, relationCoord ((relationDGA k).tgt g) β⟩
  invFun
    | ⟨⟨Sum.inl ⟨v, _, _⟩, hv⟩, a, b, α, β⟩ =>
        ⟨Sum.inl ⟨v, relationCopyOfCoord v a α, relationCopyOfCoord v b β⟩, hv⟩
    | ⟨⟨Sum.inr ⟨g, _, _⟩, hg⟩, a, b, α, β⟩ =>
        ⟨Sum.inr ⟨g, relationCopyOfCoord ((relationDGA k).src g) a α,
          relationCopyOfCoord ((relationDGA k).tgt g) b β⟩, hg⟩
  left_inv x := by
    rcases x with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, h⟩
    · exact Subtype.ext (congrArg₂ (fun a b ↦ (Sum.inl ⟨v, a, b⟩ :
          CellIdx (relationDGA k) (relationGammaRep k) (relationGammaRep k)))
        (relationCopyOfCoord_coord v α) (relationCopyOfCoord_coord v β))
    · exact Subtype.ext (congrArg₂ (fun a b ↦ (Sum.inr ⟨g, a, b⟩ :
          CellIdx (relationDGA k) (relationGammaRep k) (relationGammaRep k)))
        (relationCopyOfCoord_coord _ α) (relationCopyOfCoord_coord _ β))
  right_inv x := by
    rcases x with ⟨⟨⟨v, α, β⟩ | ⟨g, α, β⟩, h⟩, a, b, c, d⟩ <;>
      cases α <;> cases β
    · exact congrArg₂ (fun c' d' ↦ (⟨⟨Sum.inl ⟨v, PUnit.unit, PUnit.unit⟩, h⟩, a, b, c', d'⟩ :
          ((relationDiagSpec k n).gamma m₀).Idx))
        (relationCoord_copyOfCoord v a c) (relationCoord_copyOfCoord v b d)
    · exact congrArg₂ (fun c' d' ↦ (⟨⟨Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩, h⟩, a, b, c', d'⟩ :
          ((relationDiagSpec k n).gamma m₀).Idx))
        (relationCoord_copyOfCoord _ a c) (relationCoord_copyOfCoord _ b d)

theorem relationGammaSpecEquiv_src (n : ℤ) (s : (relationGammaSpec k n).Idx) :
    ((relationDiagSpec k n).gamma m₀).src (relationGammaSpecEquiv k n s) = (relationGammaSpec k n).src s := by
  rcases s with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, h⟩ <;> rfl

theorem relationGammaSpecEquiv_tgt (n : ℤ) (s : (relationGammaSpec k n).Idx) :
    ((relationDiagSpec k n).gamma m₀).tgt (relationGammaSpecEquiv k n s) = (relationGammaSpec k n).tgt s := by
  rcases s with ⟨⟨v, α, β⟩ | ⟨g, α, β⟩, h⟩ <;> rfl

/-- Reindex the substituted reduced term by ordinary projective copies. -/
@[expose] def relationGammaProjReindex (n : ℤ) :
    ProjBimod (relationVertexIdempotents k) (relationGammaSpec k n) ≃ₗ[relationEnv k]
      ProjBimod (relationVertexIdempotents k) ((relationDiagSpec k n).gamma m₀) :=
  ProjBimod.equivOfIdxEquiv (relationGammaSpecEquiv k n) (relationGammaSpecEquiv_src k n)
    (relationGammaSpecEquiv_tgt k n)

theorem relationGammaProjReindex_apply_val (n : ℤ)
    (x : ProjBimod (relationVertexIdempotents k) (relationGammaSpec k n))
    (s : ((relationDiagSpec k n).gamma m₀).Idx) :
    (relationGammaProjReindex k n x s).1 = (x ((relationGammaSpecEquiv k n).symm s)).1 := by
  unfold relationGammaProjReindex
  rfl

/-- The elementary counts of the substituted cell term obey the ordinary
projective substitution formula. -/
theorem relationGammaSpec_countMatrix (n : ℤ) (a b : Vertex) :
    (relationGammaSpec k n).countMatrix a b =
      ∑ i : Vertex, ∑ j : Vertex, multMatrix m₀ i a * (relationDiagSpec k n).countMatrix i j * multMatrix m₀ j b := by
  rw [← ProjSpec.countMatrix_gamma]
  exact relationProjBimod_count_eq k (relationGammaProjReindex k n) a b

/-- The signed counts of the three ordinary reduced terms. -/
def relationEulerCount (a b : Vertex) : ℤ :=
  ((relationDiagSpec k 0).countMatrix a b : ℤ) - (relationDiagSpec k (-1)).countMatrix a b +
    (relationDiagSpec k (-2)).countMatrix a b

/-- A projective specification with the prescribed matrix of multiplicities. -/
@[expose] def ProjSpec.ofCounts (C : Vertex → Vertex → ℕ) : ProjSpec where
  Idx := Σ a : Vertex, Σ b : Vertex, Fin (C a b)
  src s := s.1
  tgt s := s.2.1

theorem ProjSpec.ofCounts_countMatrix (C : Vertex → Vertex → ℕ) (a b : Vertex) :
    (ProjSpec.ofCounts C).countMatrix a b = C a b := by
  let e : {s : (ProjSpec.ofCounts C).Idx // (ProjSpec.ofCounts C).src s = a ∧
      (ProjSpec.ofCounts C).tgt s = b} ≃ Fin (C a b) := {
    toFun := fun ⟨⟨_, _, c⟩, ha, hb⟩ ↦ ha ▸ hb ▸ c
    invFun := fun c ↦ ⟨⟨a, b, c⟩, rfl, rfl⟩
    left_inv := by
      rintro ⟨⟨u, v, c⟩, ha, hb⟩
      change u = a at ha
      change v = b at hb
      subst u v
      rfl
    right_inv _ := rfl }
  rw [ProjSpec.countMatrix, Fintype.card_congr e, Fintype.card_fin]

/-- The positive and negative parts of the Euler count supply the initial
projectives in the block elimination. -/
abbrev relationEulerPositive := ProjSpec.ofCounts (fun a b ↦ (relationEulerCount k a b).toNat)
abbrev relationEulerNegative := ProjSpec.ofCounts (fun a b ↦ (-relationEulerCount k a b).toNat)

theorem relationEulerCount_difference (a b : Vertex) :
    ((relationEulerPositive k).countMatrix a b : ℤ) - (relationEulerNegative k).countMatrix a b =
      relationEulerCount k a b := by
  rw [relationEulerPositive, relationEulerNegative, ProjSpec.ofCounts_countMatrix, ProjSpec.ofCounts_countMatrix]
  omega

/-- The discrepancy is a sum of elementary projectives. -/
theorem relationProjectiveDiscrepancy_decompose :
    ∃ S : ProjSpec, Nonempty (relationProjectiveDiscrepancy k ≃ₗ[relationEnv k]
      ProjBimod (relationVertexIdempotents k) S) := by
  obtain ⟨p, hp⟩ := relationProjectiveDiscrepancy_split k
  exact relationProjectiveSummand_decompose k (relationGammaSpec k (-2)) (relationProjectiveDiscrepancy k) p hp

/-- The multiplicities of any elementary decomposition of the discrepancy
are the substituted Euler counts minus the original Euler counts. -/
theorem relationProjectiveDiscrepancy_countMatrix (S : ProjSpec)
    (e : relationProjectiveDiscrepancy k ≃ₗ[relationEnv k] ProjBimod (relationVertexIdempotents k) S)
    (a b : Vertex) :
    (S.countMatrix a b : ℤ) = (∑ i : Vertex, ∑ j : Vertex,
      (multMatrix m₀ i a : ℤ) * relationEulerCount k i j * (multMatrix m₀ j b : ℤ)) -
        relationEulerCount k a b := by
  let E := relationVertexIdempotents k
  let P := relationGammaSpec k
  let Q := relationDiagSpec k
  obtain ⟨p⟩ := relationProjectiveDiscrepancy_stableEquiv k
  let e₁ := (ProjBimod.sumEquiv (E := E) (P (-2)) ((Q (-1)).sum (P 0))).trans
    ((LinearEquiv.refl (relationEnv k) (ProjBimod E (P (-2)))).prodCongr (ProjBimod.sumEquiv (E := E) (Q (-1)) (P 0)))
  let e₂ := (e.prodCongr (ProjBimod.sumEquiv (E := E) (Q (-2)) (P (-1))).symm).prodCongr
    (LinearEquiv.refl (relationEnv k) (ProjBimod E (Q 0)))
  let e₃ := ((ProjBimod.sumEquiv (E := E) S ((Q (-2)).sum (P (-1)))).symm.prodCongr
    (LinearEquiv.refl (relationEnv k) (ProjBimod E (Q 0)))).trans
      (ProjBimod.sumEquiv (E := E) (S.sum ((Q (-2)).sum (P (-1)))) (Q 0)).symm
  have h := relationProjBimod_count_eq k (e₁.trans (p.trans (e₂.trans e₃))) a b
  simp only [ProjSpec.countMatrix_sum] at h
  have hz := congrArg (fun x : ℕ ↦ (x : ℤ)) h
  push_cast at hz
  have hg (n : ℤ) : ((P n).countMatrix a b : ℤ) = ∑ i : Vertex, ∑ j : Vertex,
      (multMatrix m₀ i a : ℤ) * (Q n).countMatrix i j * (multMatrix m₀ j b : ℤ) := by
    exact_mod_cast relationGammaSpec_countMatrix k n a b
  rw [relationEulerCount]
  simp only [relationEulerCount, mul_add, mul_sub, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← hg 0, ← hg (-1), ← hg (-2)]
  simp only [P, Q] at hz ⊢
  omega

end GorensteinSymmetry.Part23
