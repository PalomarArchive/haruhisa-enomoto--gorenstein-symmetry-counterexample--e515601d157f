module

public import GorensteinSymmetry.Part23.Block.Paths

/-! # Decomposing substituted projectives into common and extra summands
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- Bijection splitting `((WPlusSpec B).gamma I.m).Idx` into
`WPlusSpec B` (surviving extra rows), `CommonSpec I.m B` (common rows), and
`ExtraExtraSpec B` (isolated extra-to-extra rows). -/
def splitGammaWPlus (B : ℕ) :
    ((WPlusSpec B).gamma I.m).Idx ≃
      (WPlusSpec B).Idx ⊕ (CommonSpec I.m B).Idx ⊕ (ExtraExtraSpec B).Idx where
  toFun := fun ⟨⟨u, i⟩, a, b, _, β⟩ ↦
    match I.coords.classifyNonP b ⟨i, β⟩ with
    | .inl y => .inr (.inl (u, a, b, y))
    | .inr ⟨(), hb⟩ =>
      if ha : a = Vertex.p then .inl (u, ⟨b, hb⟩)
      else .inr (.inr (u, ⟨a, ha⟩, ⟨b, hb⟩))
  invFun := fun
    | .inl (u, b) =>
      ⟨(u, ⟨cVtx, cVtx_ne_p⟩), Vertex.p, b.1, .common (), .common I.coords.exchCoord⟩
    | .inr (.inl (u, a, b, y)) =>
      let p := (I.coords.classifyNonP b).symm (.inl y)
      ⟨(u, p.1), a, b, .common (), p.2⟩
    | .inr (.inr (u, a, b)) =>
      ⟨(u, ⟨cVtx, cVtx_ne_p⟩), a.1, b.1, .common (), .common I.coords.exchCoord⟩
  left_inv := by
    rintro ⟨⟨u, i⟩, a, b, α, β⟩
    have hα : α = .common () := coordIdx_p_eq α
    subst hα
    dsimp only
    cases hcl : I.coords.classifyNonP b ⟨i, β⟩ with
    | inl y =>
      dsimp only
      have hsymm : (I.coords.classifyNonP b).symm (.inl y) = ⟨i, β⟩ := by
        rw [← hcl, Equiv.symm_apply_apply]
      rcases hval : (I.coords.classifyNonP b).symm (.inl y) with ⟨i', β'⟩
      rw [hval] at hsymm
      cases hsymm
      rfl
    | inr p =>
      rcases p with ⟨⟨⟩, hb⟩
      have hsymm : (I.coords.classifyNonP b).symm (.inr ⟨(), hb⟩) = ⟨i, β⟩ := by
        rw [← hcl, Equiv.symm_apply_apply]
      dsimp only [SpecialCoords.classifyNonP] at hsymm
      by_cases ha : a = Vertex.p
      · subst ha
        simp only [↓reduceDIte]
        cases hsymm
        rfl
      · simp only [ha, ↓reduceDIte]
        cases hsymm
        rfl
  right_inv := by
    rintro ((⟨u, ⟨b, hb⟩⟩) | (⟨u, a, b, y⟩) | (⟨u, ⟨a, ha⟩, ⟨b, hb⟩⟩))
    · dsimp only
      have h : I.coords.classifyNonP b ⟨⟨cVtx, cVtx_ne_p⟩, .common I.coords.exchCoord⟩ =
          .inr ⟨(), hb⟩ :=
        (I.coords.classifyNonP b).apply_symm_apply (.inr ⟨(), hb⟩)
      rw [h]
      simp
    · dsimp only
      rw [(I.coords.classifyNonP b).apply_symm_apply (.inl y)]
    · dsimp only
      have h : I.coords.classifyNonP b ⟨⟨cVtx, cVtx_ne_p⟩, .common I.coords.exchCoord⟩ =
          .inr ⟨(), hb⟩ :=
        (I.coords.classifyNonP b).apply_symm_apply (.inr ⟨(), hb⟩)
      rw [h]
      simp [ha]

lemma splitGammaWPlus_symm_coord_surv (B : ℕ) (u : Fin B) (b : NonP) :
    MatrixSubst.gammaCoord ((I.splitGammaWPlus B).symm (.inl (u, b))) =
      (pPos I.m Vertex.p, I.coords.extraPos b.1 b.2) := rfl

lemma splitGammaWPlus_symm_coord_common (B : ℕ) (u : Fin B) (a b : Vertex) (y : CoordIndex I.m) :
    MatrixSubst.gammaCoord ((I.splitGammaWPlus B).symm (.inr (.inl (u, a, b, y)))) =
      (pPos I.m a, I.coords.physPos b y) := by
  refine Prod.ext rfl ?_
  change (⟨((I.coords.classifyNonP b).symm (.inl y)).1.1, b,
      ((I.coords.classifyNonP b).symm (.inl y)).2⟩ : FullCoord I.m) = I.coords.physPos b y
  unfold SpecialCoords.classifyNonP SpecialCoords.physPos
  dsimp only [Equiv.coe_fn_symm_mk]
  by_cases h : b ≠ Vertex.p ∧ y = I.coords.exchIdx
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]

lemma splitGammaWPlus_symm_coord_ee (B : ℕ) (u : Fin B) (a b : NonP) :
    MatrixSubst.gammaCoord ((I.splitGammaWPlus B).symm (.inr (.inr (u, a, b)))) =
      (pPos I.m a.1, I.coords.extraPos b.1 b.2) := rfl

lemma splitGammaWPlus_src (B : ℕ) (x : ((WPlusSpec B).gamma I.m).Idx) :
    ((WPlusSpec B).sum ((CommonSpec I.m B).sum (ExtraExtraSpec B))).src (I.splitGammaWPlus B x) =
      ((WPlusSpec B).gamma I.m).src x := by
  rcases x with ⟨⟨u, i⟩, a, b, α, β⟩
  dsimp only [splitGammaWPlus, Equiv.coe_fn_mk]
  cases hcl : I.coords.classifyNonP b ⟨i, β⟩ with
  | inl y => rfl
  | inr p =>
    rcases p with ⟨⟨⟩, hb⟩
    by_cases ha : a = Vertex.p
    · subst ha; simp
    · simp [ha]

lemma splitGammaWPlus_tgt (B : ℕ) (x : ((WPlusSpec B).gamma I.m).Idx) :
    ((WPlusSpec B).sum ((CommonSpec I.m B).sum (ExtraExtraSpec B))).tgt (I.splitGammaWPlus B x) =
      ((WPlusSpec B).gamma I.m).tgt x := by
  rcases x with ⟨⟨u, i⟩, a, b, α, β⟩
  dsimp only [splitGammaWPlus, Equiv.coe_fn_mk]
  cases hcl : I.coords.classifyNonP b ⟨i, β⟩ with
  | inl y => rfl
  | inr p =>
    rcases p with ⟨⟨⟩, hb⟩
    by_cases ha : a = Vertex.p
    · subst ha; simp
    · simp [ha]

/-- Bijection splitting `((HPlusSpec B).gamma I.m).Idx` into
`HPlusSpec B` (surviving extra cols), `CommonSpec I.m B` (common cols), and
`ExtraExtraSpec B` (isolated extra-to-extra cols). -/
def splitGammaHPlus (B : ℕ) :
    ((HPlusSpec B).gamma I.m).Idx ≃
      (HPlusSpec B).Idx ⊕ (CommonSpec I.m B).Idx ⊕ (ExtraExtraSpec B).Idx where
  toFun := fun ⟨⟨v, j⟩, c, d, α, _⟩ ↦
    match I.coords.classifyNonP c ⟨j, α⟩ with
    | .inl z => .inr (.inl (v, c, d, z))
    | .inr ⟨(), hc⟩ =>
      if hd : d = Vertex.p then .inl (v, ⟨c, hc⟩)
      else .inr (.inr (v, ⟨c, hc⟩, ⟨d, hd⟩))
  invFun := fun
    | .inl (v, c) =>
      ⟨(v, ⟨cVtx, cVtx_ne_p⟩), c.1, Vertex.p, .common I.coords.exchCoord, .common ()⟩
    | .inr (.inl (v, c, d, z)) =>
      let p := (I.coords.classifyNonP c).symm (.inl z)
      ⟨(v, p.1), c, d, p.2, .common ()⟩
    | .inr (.inr (v, c, d)) =>
      ⟨(v, ⟨cVtx, cVtx_ne_p⟩), c.1, d.1, .common I.coords.exchCoord, .common ()⟩
  left_inv := by
    rintro ⟨⟨v, j⟩, c, d, α, β⟩
    have hβ : β = .common () := coordIdx_p_eq β
    subst hβ
    dsimp only
    cases hcl : I.coords.classifyNonP c ⟨j, α⟩ with
    | inl z =>
      dsimp only
      have hsymm : (I.coords.classifyNonP c).symm (.inl z) = ⟨j, α⟩ := by
        rw [← hcl, Equiv.symm_apply_apply]
      rcases hval : (I.coords.classifyNonP c).symm (.inl z) with ⟨j', α'⟩
      rw [hval] at hsymm
      cases hsymm
      rfl
    | inr p =>
      rcases p with ⟨⟨⟩, hc⟩
      have hsymm : (I.coords.classifyNonP c).symm (.inr ⟨(), hc⟩) = ⟨j, α⟩ := by
        rw [← hcl, Equiv.symm_apply_apply]
      dsimp only [SpecialCoords.classifyNonP] at hsymm
      by_cases hd : d = Vertex.p
      · subst hd
        simp only [↓reduceDIte]
        cases hsymm
        rfl
      · simp only [hd, ↓reduceDIte]
        cases hsymm
        rfl
  right_inv := by
    rintro ((⟨v, ⟨c, hc⟩⟩) | (⟨v, c, d, z⟩) | (⟨v, ⟨c, hc⟩, ⟨d, hd⟩⟩))
    · dsimp only
      have h : I.coords.classifyNonP c ⟨⟨cVtx, cVtx_ne_p⟩, .common I.coords.exchCoord⟩ =
          .inr ⟨(), hc⟩ :=
        (I.coords.classifyNonP c).apply_symm_apply (.inr ⟨(), hc⟩)
      rw [h]
      simp
    · dsimp only
      rw [(I.coords.classifyNonP c).apply_symm_apply (.inl z)]
    · dsimp only
      have h : I.coords.classifyNonP c ⟨⟨cVtx, cVtx_ne_p⟩, .common I.coords.exchCoord⟩ =
          .inr ⟨(), hc⟩ :=
        (I.coords.classifyNonP c).apply_symm_apply (.inr ⟨(), hc⟩)
      rw [h]
      simp [hd]

lemma splitGammaHPlus_symm_coord_surv (B : ℕ) (v : Fin B) (c : NonP) :
    MatrixSubst.gammaCoord ((I.splitGammaHPlus B).symm (.inl (v, c))) =
      (I.coords.extraPos c.1 c.2, pPos I.m Vertex.p) := rfl

lemma splitGammaHPlus_symm_coord_common (B : ℕ) (v : Fin B) (c d : Vertex) (z : CoordIndex I.m) :
    MatrixSubst.gammaCoord ((I.splitGammaHPlus B).symm (.inr (.inl (v, c, d, z)))) =
      (I.coords.physPos c z, pPos I.m d) := by
  refine Prod.ext ?_ rfl
  change (⟨((I.coords.classifyNonP c).symm (.inl z)).1.1, c,
      ((I.coords.classifyNonP c).symm (.inl z)).2⟩ : FullCoord I.m) = I.coords.physPos c z
  unfold SpecialCoords.classifyNonP SpecialCoords.physPos
  dsimp only [Equiv.coe_fn_symm_mk]
  by_cases h : c ≠ Vertex.p ∧ z = I.coords.exchIdx
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]

lemma splitGammaHPlus_symm_coord_ee (B : ℕ) (v : Fin B) (c d : NonP) :
    MatrixSubst.gammaCoord ((I.splitGammaHPlus B).symm (.inr (.inr (v, c, d)))) =
      (I.coords.extraPos c.1 c.2, pPos I.m d.1) := rfl

lemma splitGammaHPlus_src (B : ℕ) (x : ((HPlusSpec B).gamma I.m).Idx) :
    ((HPlusSpec B).sum ((CommonSpec I.m B).sum (ExtraExtraSpec B))).src (I.splitGammaHPlus B x) =
      ((HPlusSpec B).gamma I.m).src x := by
  rcases x with ⟨⟨v, j⟩, c, d, α, β⟩
  dsimp only [splitGammaHPlus, Equiv.coe_fn_mk]
  cases hcl : I.coords.classifyNonP c ⟨j, α⟩ with
  | inl z => rfl
  | inr p =>
    rcases p with ⟨⟨⟩, hc⟩
    by_cases hd : d = Vertex.p
    · subst hd; simp
    · simp [hd]

lemma splitGammaHPlus_tgt (B : ℕ) (x : ((HPlusSpec B).gamma I.m).Idx) :
    ((HPlusSpec B).sum ((CommonSpec I.m B).sum (ExtraExtraSpec B))).tgt (I.splitGammaHPlus B x) =
      ((HPlusSpec B).gamma I.m).tgt x := by
  rcases x with ⟨⟨v, j⟩, c, d, α, β⟩
  dsimp only [splitGammaHPlus, Equiv.coe_fn_mk]
  cases hcl : I.coords.classifyNonP c ⟨j, α⟩ with
  | inl z => rfl
  | inr p =>
    rcases p with ⟨⟨⟩, hc⟩
    by_cases hd : d = Vertex.p
    · subst hd; simp
    · simp [hd]

/-! ### Diagonal embedding of `W₀, H₀` in `Γ W₀, Γ H₀` and the complement isomorphism `Φ_iso` -/

/-- Canonical diagonal embedding `S.Idx ↪ (S.gamma I.m).Idx` using `coordZero I.hm`. -/
def embedDiag (S : ProjSpec) (s : S.Idx) : (S.gamma I.m).Idx :=
  ⟨s, S.src s, S.tgt s, coordZero I.hm (S.src s) (S.src s), coordZero I.hm (S.tgt s) (S.tgt s)⟩

lemma embedDiag_inj (S : ProjSpec) : Function.Injective (I.embedDiag S) := by
  intro s₁ s₂ h
  exact congrArg Sigma.fst h

/-- Complement of `S` inside `Γ S`. -/
@[reducible] def compSpec (S : ProjSpec) : ProjSpec where
  Idx := { x : (S.gamma I.m).Idx // ¬∃ s : S.Idx, x = I.embedDiag S s }
  src x := (S.gamma I.m).src x.1
  tgt x := (S.gamma I.m).tgt x.1

/-- Splitting `(S.gamma I.m).Idx ≃ S.Idx ⊕ (I.compSpec S).Idx` preserving `src` and `tgt`. -/
def splitGammaDiag (S : ProjSpec) : (S.gamma I.m).Idx ≃ S.Idx ⊕ (I.compSpec S).Idx where
  toFun x :=
    if h : x = I.embedDiag S x.1 then .inl x.1
    else .inr ⟨x, by rintro ⟨s, rfl⟩; exact h rfl⟩
  invFun := fun
    | .inl s => I.embedDiag S s
    | .inr x => x.1
  left_inv x := by
    by_cases h : x = I.embedDiag S x.1
    · dsimp only
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact h.symm
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false h)]
  right_inv := by
    rintro (s | ⟨x, hx⟩)
    · dsimp only
      exact dite_eq_left_of_eq_true (eq_true rfl)
    · dsimp only
      have hne : x ≠ I.embedDiag S x.1 := fun h ↦ hx ⟨x.1, h⟩
      rw [dite_eq_right_of_eq_false (eq_false hne)]

lemma splitGammaDiag_src (S : ProjSpec) (x : (S.gamma I.m).Idx) :
    (S.sum (I.compSpec S)).src (I.splitGammaDiag S x) = (S.gamma I.m).src x := by
  change Sum.elim S.src (I.compSpec S).src
    (if h : x = I.embedDiag S x.1 then .inl x.1 else .inr ⟨x, _⟩) = (S.gamma I.m).src x
  by_cases h : x = I.embedDiag S x.1
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    conv_rhs => rw [h]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    rfl

lemma splitGammaDiag_tgt (S : ProjSpec) (x : (S.gamma I.m).Idx) :
    (S.sum (I.compSpec S)).tgt (I.splitGammaDiag S x) = (S.gamma I.m).tgt x := by
  change Sum.elim S.tgt (I.compSpec S).tgt
    (if h : x = I.embedDiag S x.1 then .inl x.1 else .inr ⟨x, _⟩) = (S.gamma I.m).tgt x
  by_cases h : x = I.embedDiag S x.1
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    conv_rhs => rw [h]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    rfl

lemma countMatrix_gamma_eq_add_comp (S : ProjSpec) (a b : Vertex) :
    (S.gamma I.m).countMatrix a b = S.countMatrix a b + (I.compSpec S).countMatrix a b := by
  rw [← ProjSpec.countMatrix_sum]
  let e : { x : (S.gamma I.m).Idx // (S.gamma I.m).src x = a ∧ (S.gamma I.m).tgt x = b } ≃
      { y : (S.sum (I.compSpec S)).Idx //
          (S.sum (I.compSpec S)).src y = a ∧ (S.sum (I.compSpec S)).tgt y = b } :=
    { toFun := fun ⟨x, hs, ht⟩ ↦
        ⟨I.splitGammaDiag S x, (I.splitGammaDiag_src S x).trans hs,
          (I.splitGammaDiag_tgt S x).trans ht⟩
      invFun := fun ⟨y, hs, ht⟩ ↦
        ⟨(I.splitGammaDiag S).symm y,
          by rw [← I.splitGammaDiag_src S, Equiv.apply_symm_apply]; exact hs,
          by rw [← I.splitGammaDiag_tgt S, Equiv.apply_symm_apply]; exact ht⟩
      left_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext ((I.splitGammaDiag S).symm_apply_apply x)
      right_inv := fun ⟨y, _, _⟩ ↦ Subtype.ext ((I.splitGammaDiag S).apply_symm_apply y) }
  exact Fintype.card_congr e

lemma compSpec_countMatrix_eq (a b : Vertex) :
    (I.compSpec I.W₀).countMatrix a b = ((I.compSpec I.H₀).sum I.S_U).countMatrix a b := by
  rw [ProjSpec.countMatrix_sum]
  zify
  have hw := I.countMatrix_gamma_eq_add_comp I.W₀ a b
  have hh := I.countMatrix_gamma_eq_add_comp I.H₀ a b
  have hgw := ProjSpec.countMatrix_gamma I.m I.W₀ a b
  have hgh := ProjSpec.countMatrix_gamma I.m I.H₀ a b
  have hU := I.hU a b
  have hdiff : ((I.W₀.gamma I.m).countMatrix a b : ℤ) - ((I.H₀.gamma I.m).countMatrix a b : ℤ) =
      ∑ i : Vertex, ∑ j : Vertex,
        (multMatrix I.m i a : ℤ) * I.E₁ i j * (multMatrix I.m j b : ℤ) := by
    rw [hgw, hgh]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hE := I.hE₁ i j
    rw [← hE]
    ring
  have hwz : ((I.W₀.gamma I.m).countMatrix a b : ℤ) =
      (I.W₀.countMatrix a b : ℤ) + ((I.compSpec I.W₀).countMatrix a b : ℤ) := by
    exact_mod_cast hw
  have hhz : ((I.H₀.gamma I.m).countMatrix a b : ℤ) =
      (I.H₀.countMatrix a b : ℤ) + ((I.compSpec I.H₀).countMatrix a b : ℤ) := by
    exact_mod_cast hh
  have hEab := I.hE₁ a b
  linarith

/-- Explicit `Aᵉ`-bimodule isomorphism `Γ W₀ \ W₀ ≃ₗ (Γ H₀ \ H₀) × U`. -/
def phiIso :
    ProjBimod I.idemp (I.compSpec I.W₀) ≃ₗ[EnvAlg k I.A]
      (ProjBimod I.idemp (I.compSpec I.H₀) × ProjBimod I.idemp I.S_U) :=
  let h := ProjSpec.equivOfCountEq I.compSpec_countMatrix_eq
  (ProjBimod.equivOfIdxEquiv h.1 h.2.1 h.2.2).trans (ProjBimod.sumEquiv (I.compSpec I.H₀) I.S_U)

end BlockElimInput

end GorensteinSymmetry.Part23
