module

public import GorensteinSymmetry.Part23.Block.RankPacking

/-! # Computing the common block after substitution

For each group j in a family X, the vector on copies (j,x) has value g(x)
and vanishes on all other groups. Its tensor square contributes at one pair of
labels for each pair of copies in that group. Summing gives the involution
of `CommonInvolution`. The edges then add the chain matrix.
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

lemma gammaMat_add {S₁ S₂ : ProjSpec} (M N : ProjMat I.idemp S₁ S₂) :
    I.subst.gammaMat (M + N) = I.subst.gammaMat M + I.subst.gammaMat N := by
  ext x y; simp [MatrixSubst.gammaMat]

lemma gammaMat_sum {ι : Type*} (t : Finset ι) {S₁ S₂ : ProjSpec}
    (f : ι → ProjMat I.idemp S₁ S₂) :
    I.subst.gammaMat (∑ i ∈ t, f i) = ∑ i ∈ t, I.subst.gammaMat (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => ext x y; simp [MatrixSubst.gammaMat]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, I.gammaMat_add, ih]

@[simp] lemma splitGammaWPlus_symm_copy_surv (B : ℕ) (u : Fin B) (b : NonP) :
    ((I.splitGammaWPlus B).symm (.inl (u, b))).1.1 = u := rfl
@[simp] lemma splitGammaWPlus_symm_copy_common (B : ℕ) (u : Fin B) (a b : Vertex) (y : CoordIndex I.m) :
    ((I.splitGammaWPlus B).symm (.inr (.inl (u, a, b, y)))).1.1 = u := rfl
@[simp] lemma splitGammaWPlus_symm_copy_ee (B : ℕ) (u : Fin B) (a b : NonP) :
    ((I.splitGammaWPlus B).symm (.inr (.inr (u, a, b)))).1.1 = u := rfl
@[simp] lemma splitGammaHPlus_symm_copy_surv (B : ℕ) (v : Fin B) (c : NonP) :
    ((I.splitGammaHPlus B).symm (.inl (v, c))).1.1 = v := rfl
@[simp] lemma splitGammaHPlus_symm_copy_common (B : ℕ) (v : Fin B) (c d : Vertex) (z : CoordIndex I.m) :
    ((I.splitGammaHPlus B).symm (.inr (.inl (v, c, d, z)))).1.1 = v := rfl
@[simp] lemma splitGammaHPlus_symm_copy_ee (B : ℕ) (v : Fin B) (c d : NonP) :
    ((I.splitGammaHPlus B).symm (.inr (.inr (v, c, d)))).1.1 = v := rfl

/-- Sum the terms from one family of labels. Fixing the input copy determines
the group. The two tensor factors test the two coordinates of the transposition. -/
private lemma gamma_group {J X : Type} [Fintype J] [DecidableEq J] [Fintype X]
    (e : Fin I.BFinal ≃ J × X) (pos : X → CoordIndex I.m) (hinj : Function.Injective pos)
    (hs : ∀ u a b i, I.invPerm (u, a, b, pos i) =
      (e.symm ((e u).1, i), a, b, pos (e u).2))
    (u v : Fin I.BFinal) (a b c d : Vertex) (y z : CoordIndex I.m) :
    (∑ j : J, (I.subst.gammaMat (I.rankPairMat (I.groupFactor e pos j, I.groupFactor e pos j))).entry
        ((I.splitGammaWPlus I.BFinal).symm (.inr (.inl (u, a, b, y))))
        ((I.splitGammaHPlus I.BFinal).symm (.inr (.inl (v, c, d, z))))) =
      if ∃ i, pos i = y then I.PInvolutionMat.entry (u,a,b,y) (v,c,d,z) else 0 := by
  simp_rw [I.gammaMat_rankPairMat, I.splitGammaWPlus_symm_coord_common,
    I.splitGammaHPlus_symm_coord_common, I.splitGammaWPlus_symm_copy_common,
    I.splitGammaHPlus_symm_copy_common]
  rw [Fintype.sum_eq_single (e u).1]
  · by_cases hy : ∃ i, pos i = y
    · rw [ite_eq_left hy]
      obtain ⟨i, rfl⟩ := hy
      have he : v = e.symm ((e u).1, i) ↔ (e v).1 = (e u).1 ∧ (e v).2 = i := by
        rw [← e.apply_eq_iff_eq, Equiv.apply_symm_apply, Prod.ext_iff]
      have cond : ((v,c,d,z) : (CommonSpec I.m I.BFinal).Idx) = I.invPerm (u,a,b,pos i) ↔
          (e v).1 = (e u).1 ∧ (a = c ∧ pos (e u).2 = z) ∧ (d = b ∧ pos (e v).2 = pos i) := by
        rw [hs, Prod.mk.injEq, he, Prod.mk.injEq, Prod.mk.injEq, hinj.eq_iff, eq_comm (a := c),
          eq_comm (a := z)]
        tauto
      simp only [PInvolutionMat, cond, groupFactor, ↓reduceIte, I.F_gPath_physPos]
      by_cases h : (e v).1 = (e u).1
      · rw [ite_eq_left h, I.F_gPath_physPos]
        simp only [h, true_and, VertexIdempotents.ePair]
        split_ifs <;> simp_all
      · simp [h]
    · have hv : pos (e v).2 ≠ y := fun h ↦ hy ⟨_,h⟩
      by_cases h : (e v).1 = (e u).1 <;> simp [hy, groupFactor, h, I.F_gPath_physPos, hv]
  · intro j hj
    simp [groupFactor, Ne.symm hj]

private lemma gamma_permMat_common (u v : Fin I.BFinal) (a b c d : Vertex) (y z : CoordIndex I.m) :
    (I.subst.gammaMat I.permMat).entry
      ((I.splitGammaWPlus I.BFinal).symm (.inr (.inl (u, a, b, y))))
      ((I.splitGammaHPlus I.BFinal).symm (.inr (.inl (v, c, d, z)))) =
      I.PInvolutionMat.entry (u,a,b,y) (v,c,d,z) := by
  unfold permMat
  rw [I.gammaMat_sum, ProjMat.sum_entry, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sum_type]
  have hf (i : Fin 7) := I.gamma_group (Equiv.prodUnique _ Unit).symm
    (fun _ ↦ I.coords.setAside i) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun u a b _ ↦ I.invPerm_setAside u a b i) u v a b c d y z
  simp only [permFactor]
  simp_rw [hf]
  rw [I.gamma_group I.dCopies I.coords.dIdx I.coords.dIdx_inj
        (fun u a b i ↦ I.invPerm_dIdx u a b i),
      I.gamma_group I.otherCopies Subtype.val Subtype.val_injective
        (fun u a b i ↦ I.invPerm_IPrime u a b i)]
  obtain ⟨i|j|r,rfl⟩ := I.labels.surjective y
  · change (∑ t, if ∃ _ : Unit, I.coords.setAside t = I.coords.setAside i then _ else _) + _ = _
    have hd (d : Fin 16) := (I.coords.setAside_ne_dIdx i d).symm
    have hr (r : I.coords.IPrime) := r.2.1 i
    simp [show I.labels (.inl i) = I.coords.setAside i from rfl, hd, hr, I.coords.setAside_inj.eq_iff]
  · have hr (r : I.coords.IPrime) := r.2.2 j
    simp [show I.labels (.inr (.inl j)) = I.coords.dIdx j from rfl, I.coords.setAside_ne_dIdx,
      hr, I.coords.dIdx_inj.eq_iff]
  · have h₁ (i : Fin 7) := (r.2.1 i).symm
    have h₂ (j : Fin 16) := (r.2.2 j).symm
    simp [show I.labels (.inr (.inr r)) = r.1 from rfl, h₁, h₂]

lemma gamma_diagEEMat (x : (WPlusSpec I.BFinal).Idx ⊕ (CommonSpec I.m I.BFinal).Idx ⊕ (ExtraExtraSpec I.BFinal).Idx)
    (y : (HPlusSpec I.BFinal).Idx ⊕ (CommonSpec I.m I.BFinal).Idx ⊕ (ExtraExtraSpec I.BFinal).Idx) :
    (I.subst.gammaMat I.diagEEMat).entry
        ((I.splitGammaWPlus I.BFinal).symm x) ((I.splitGammaHPlus I.BFinal).symm y) =
      match x, y with
      | .inr (.inr e₁), .inr (.inr e₂) => (ProjMat.id (E := I.idemp) (ExtraExtraSpec I.BFinal)).entry e₁ e₂
      | _, _ => 0 := by
  unfold diagEEMat
  rw [I.gammaMat_sum, ProjMat.sum_entry]
  simp_rw [I.gammaMat_rankPairMat]
  rw [Fintype.sum_eq_single (((I.splitGammaWPlus I.BFinal).symm x).1.1)]
  swap
  · intro w hw; simp [diagFactor, Ne.symm hw]
  have hn (b : NonP) : Vertex.p ≠ b.1 := Ne.symm b.2
  rcases x with ⟨u, b⟩ | ⟨u, a, b, y₀⟩ | ⟨u, a, b⟩ <;>
    rcases y with ⟨v, c⟩ | ⟨v, c, d, z₀⟩ | ⟨v, c, d⟩
  all_goals
    simp only [I.splitGammaWPlus_symm_coord_surv, I.splitGammaWPlus_symm_coord_common,
      I.splitGammaWPlus_symm_coord_ee, I.splitGammaHPlus_symm_coord_surv,
      I.splitGammaHPlus_symm_coord_common, I.splitGammaHPlus_symm_coord_ee,
      I.splitGammaWPlus_symm_copy_surv, I.splitGammaWPlus_symm_copy_common,
      I.splitGammaWPlus_symm_copy_ee, I.splitGammaHPlus_symm_copy_surv,
      I.splitGammaHPlus_symm_copy_common, I.splitGammaHPlus_symm_copy_ee, diagFactor,
      ↓reduceIte, I.F_ePath_extraPos, I.F_ePath_physPos]
  all_goals
    by_cases hv : v = u <;> simp [hv, I.F_ePath_extraPos, I.F_ePath_physPos, hn, ProjMat.id]
  · split_ifs <;> simp_all [Subtype.ext_iff, VertexIdempotents.ePair]
  · exact fun h _ _ ↦ (hv h.symm).elim

lemma gamma_CMat_common (c₁ c₂ : (CommonSpec I.m I.BFinal).Idx) :
    (I.subst.gammaMat I.CMat).entry
        ((I.splitGammaWPlus I.BFinal).symm (.inr (.inl c₁)))
        ((I.splitGammaHPlus I.BFinal).symm (.inr (.inl c₂))) =
      I.PMat.entry c₁ c₂ := by
  rcases c₁ with ⟨u, a, b, y⟩
  rcases c₂ with ⟨v, c, d, z⟩
  rw [CMat, PMat, I.gammaMat_add]
  exact congrArg₂ (· + ·) (I.gamma_permMat_common u v a b c d y z)
    (I.gamma_deltaMat_common I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge
      (u,a,b,y) (v,c,d,z))

private lemma permFactor_extra (i : I.PermIdx) (u : Fin I.BFinal) (a c : Vertex) (hc : c ≠ Vertex.p) :
    I.subst.F (I.permFactor i u) (pPos I.m a) (I.coords.extraPos c hc) = 0 := by
  have hg {J X : Type} [DecidableEq J] (e : Fin I.BFinal ≃ J × X)
      (pos : X → CoordIndex I.m) (j : J) :
      I.subst.F (I.groupFactor e pos j u) (pPos I.m a) (I.coords.extraPos c hc) = 0 := by
    by_cases h : (e u).1 = j <;> simp [groupFactor, h, I.F_gPath_extraPos]
  rcases i with ⟨j,w⟩|j|j <;> exact hg _ _ _

lemma gamma_CMat_nonCommon_zero
    (x : (WPlusSpec I.BFinal).Idx ⊕ (CommonSpec I.m I.BFinal).Idx ⊕ (ExtraExtraSpec I.BFinal).Idx)
    (y : (HPlusSpec I.BFinal).Idx ⊕ (CommonSpec I.m I.BFinal).Idx ⊕ (ExtraExtraSpec I.BFinal).Idx)
    (h : ¬((∃ c₁, x = .inr (.inl c₁)) ∧ (∃ c₂, y = .inr (.inl c₂)))) :
    (I.subst.gammaMat I.CMat).entry
        ((I.splitGammaWPlus I.BFinal).symm x) ((I.splitGammaHPlus I.BFinal).symm y) = 0 := by
  have hp : (I.subst.gammaMat I.permMat).entry
      ((I.splitGammaWPlus I.BFinal).symm x) ((I.splitGammaHPlus I.BFinal).symm y) = 0 := by
    rw [permMat, I.gammaMat_sum, ProjMat.sum_entry]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [I.gammaMat_rankPairMat]
    rcases x with ⟨u,b⟩ | ⟨u,a,b,y₀⟩ | ⟨u,a,b⟩ <;>
      rcases y with ⟨v,c⟩ | ⟨v,c,d,z₀⟩ | ⟨v,c,d⟩
    all_goals
      simp only [I.splitGammaWPlus_symm_coord_surv, I.splitGammaWPlus_symm_coord_common,
        I.splitGammaWPlus_symm_coord_ee, I.splitGammaHPlus_symm_coord_surv,
        I.splitGammaHPlus_symm_coord_common, I.splitGammaHPlus_symm_coord_ee,
        I.permFactor_extra, MulOpposite.op_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ h
  have hD0 : (I.subst.gammaMat (I.deltaMat I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge)).entry
      ((I.splitGammaWPlus I.BFinal).symm x) ((I.splitGammaHPlus I.BFinal).symm y) = 0 := by
    rcases x with ⟨u, b⟩ | ⟨u, a, b, y₀⟩ | ⟨u, a, b⟩
    · exact I.gamma_deltaMat_nonCommon_row I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge
        _ _ (by simp [I.splitGammaWPlus_symm_coord_surv, SpecialCoords.extraPos, b.2])
    · rcases y with ⟨v, c⟩ | ⟨v, c, d, z₀⟩ | ⟨v, c, d⟩
      · exact I.gamma_deltaMat_nonCommon_col I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge
          _ _ (by simp [I.splitGammaHPlus_symm_coord_surv, SpecialCoords.extraPos, c.2])
      · exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ h
      · exact I.gamma_deltaMat_nonCommon_col I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge
          _ _ (by simp [I.splitGammaHPlus_symm_coord_ee, SpecialCoords.extraPos, c.2])
    · exact I.gamma_deltaMat_nonCommon_row I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge
        _ _ (by simp [I.splitGammaWPlus_symm_coord_ee, SpecialCoords.extraPos, b.2])
  rw [CMat, I.gammaMat_add]
  exact (congrArg₂ (· + ·) hp hD0).trans (add_zero _)

end BlockElimInput

end GorensteinSymmetry.Part23
