module

public import GorensteinSymmetry.Part23.Block.TargetChains

/-! # Extending the chain matrix by an involution on the remaining slots

For each of the two families of movable labels X, choose a decomposition of
the copies as J × X. On a copy (j,x) and a label y the involution interchanges
x and y. This leaves j fixed. The seven individual labels are fixed.
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- Size `|I'| > 0` of the remaining common indices. -/
abbrev qIPrime : ℕ := Fintype.card I.coords.IPrime

lemma qIPrime_pos : 0 < I.qIPrime := I.coords.card_IPrime_pos

/-- Final copy count `B = 16 * |I'| * (nA + nB + nInter + nDelta + 1)`. -/
def BFinal : ℕ :=
  16 * I.qIPrime * (I.nA + I.nB + I.nInter I.targetChains + I.nDelta I.targetChains + 1)

lemma hBFinal_ge : I.nA + I.nB + I.nInter I.targetChains ≤ I.BFinal := by
  unfold BFinal
  have hq : 1 ≤ I.qIPrime := I.qIPrime_pos
  have h16 : 1 ≤ 16 * I.qIPrime := by omega
  calc
    I.nA + I.nB + I.nInter I.targetChains
        ≤ 1 * (I.nA + I.nB + I.nInter I.targetChains + I.nDelta I.targetChains + 1) := by omega
    _ ≤ 16 * I.qIPrime * (I.nA + I.nB + I.nInter I.targetChains + I.nDelta I.targetChains + 1) :=
        Nat.mul_le_mul_right _ h16

lemma hBFinal_ge_nA : I.nA ≤ I.BFinal := le_trans (by omega) I.hBFinal_ge
lemma hBFinal_ge_B₀ : I.nA + I.nB ≤ I.BFinal := le_trans (Nat.le_add_right _ _) I.hBFinal_ge

lemma h16_dvd_BFinal : 16 ∣ I.BFinal := by
  unfold BFinal
  exact ⟨I.qIPrime * (I.nA + I.nB + I.nInter I.targetChains + I.nDelta I.targetChains + 1), by ring⟩

lemma hq_dvd_BFinal : I.qIPrime ∣ I.BFinal := by
  unfold BFinal
  exact ⟨16 * (I.nA + I.nB + I.nInter I.targetChains + I.nDelta I.targetChains + 1), by ring⟩

/-- The seven individual coordinates, the sixteen packing coordinates, and the rest. -/
def labels : Fin 7 ⊕ Fin 16 ⊕ I.coords.IPrime ≃ CoordIndex I.m :=
  Equiv.ofBijective (Sum.elim I.coords.setAside (Sum.elim I.coords.dIdx Subtype.val)) (by
    constructor
    · rintro (i|d|y) (j|e|z) h
      · rw [I.coords.setAside_inj h]
      · exact (I.coords.setAside_ne_dIdx i e h).elim
      · exact (z.2.1 i h.symm).elim
      · exact (I.coords.setAside_ne_dIdx j d h.symm).elim
      · rw [I.coords.dIdx_inj h]
      · exact (z.2.2 d h.symm).elim
      · exact (y.2.1 j h).elim
      · exact (y.2.2 e h).elim
      · rw [show y = z from Subtype.ext h]
    · intro y
      by_cases h : ∃ i, I.coords.setAside i = y
      · exact ⟨.inl h.choose, h.choose_spec⟩
      by_cases hd : ∃ d, I.coords.dIdx d = y
      · exact ⟨.inr (.inl hd.choose), hd.choose_spec⟩
      exact ⟨.inr (.inr ⟨y, fun i e ↦ h ⟨i,e.symm⟩, fun d e ↦ hd ⟨d,e.symm⟩⟩), rfl⟩)

/-- Choose a product decomposition of the copies for each family of labels. -/
def dCopies : Fin I.BFinal ≃ Fin (I.BFinal / 16) × Fin 16 :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Nat.div_mul_cancel I.h16_dvd_BFinal])

def otherCopies : Fin I.BFinal ≃ Fin (I.BFinal / I.qIPrime) × I.coords.IPrime :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.div_mul_cancel I.hq_dvd_BFinal])

/-- Exchange the label with the second component of a copy. -/
def swapLabel {B G X : Type} (e : B ≃ G × X) (p : B × X) : B × X :=
  (e.symm ((e p.1).1, p.2), (e p.1).2)

lemma swapLabel_involutive {B G X : Type} (e : B ≃ G × X) :
    Function.Involutive (swapLabel e) := by
  rintro ⟨u,x⟩
  simp [swapLabel]

abbrev swapD := swapLabel I.dCopies

lemma swapD_involutive : Function.Involutive I.swapD := swapLabel_involutive I.dCopies

/-- Fix the seven set-aside labels and exchange the others within their families. -/
def invPerm (c : (CommonSpec I.m I.BFinal).Idx) : (CommonSpec I.m I.BFinal).Idx :=
  match I.labels.symm c.2.2.2 with
  | .inl _ => c
  | .inr (.inl d) =>
      let p := I.swapD (c.1, d)
      (p.1, c.2.1, c.2.2.1, I.coords.dIdx p.2)
  | .inr (.inr r) =>
      let p := swapLabel I.otherCopies (c.1, r)
      (p.1, c.2.1, c.2.2.1, p.2.1)

lemma invPerm_setAside (u : Fin I.BFinal) (a b : Vertex) (i : Fin 7) :
    I.invPerm (u, a, b, I.coords.setAside i) = (u, a, b, I.coords.setAside i) := by
  unfold invPerm; rw [show I.labels.symm (I.coords.setAside i) = .inl i from
    I.labels.symm_apply_apply (.inl i)]

lemma invPerm_dIdx (u : Fin I.BFinal) (a b : Vertex) (d : Fin 16) :
    I.invPerm (u, a, b, I.coords.dIdx d) =
      ((I.swapD (u, d)).1, a, b, I.coords.dIdx (I.swapD (u, d)).2) := by
  unfold invPerm; rw [show I.labels.symm (I.coords.dIdx d) = .inr (.inl d) from
    I.labels.symm_apply_apply (.inr (.inl d))]

lemma invPerm_IPrime (u : Fin I.BFinal) (a b : Vertex) (y : I.coords.IPrime) :
    I.invPerm (u, a, b, y.1) =
      ((swapLabel I.otherCopies (u, y)).1, a, b, (swapLabel I.otherCopies (u, y)).2.1) := by
  unfold invPerm; rw [show I.labels.symm y.1 = .inr (.inr y) from
    I.labels.symm_apply_apply (.inr (.inr y))]

lemma invPerm_involutive : Function.Involutive I.invPerm := by
  rintro ⟨u, a, b, y⟩
  obtain ⟨i|d|r,rfl⟩ := I.labels.surjective y
  · change I.invPerm (I.invPerm (u,a,b,I.coords.setAside i)) = _
    rw [I.invPerm_setAside, I.invPerm_setAside]; rfl
  · change I.invPerm (I.invPerm (u,a,b,I.coords.dIdx d)) = (u,a,b,I.coords.dIdx d)
    rw [I.invPerm_dIdx, I.invPerm_dIdx]
    simp [swapD, swapLabel]
  · change I.invPerm (I.invPerm (u,a,b,r.1)) = (u,a,b,r.1)
    rw [I.invPerm_IPrime, I.invPerm_IPrime]
    simp [swapLabel]

lemma invPerm_ab (c : (CommonSpec I.m I.BFinal).Idx) :
    (I.invPerm c).2.1 = c.2.1 ∧ (I.invPerm c).2.2.1 = c.2.2.1 := by
  unfold invPerm
  cases I.labels.symm c.2.2.2 with
  | inl _ => exact ⟨rfl, rfl⟩
  | inr rest => cases rest <;> exact ⟨rfl, rfl⟩

/-- The involution matrix `P_involution` on `CommonSpec I.m BFinal`. -/
def PInvolutionMat :
    ProjMat I.idemp (CommonSpec I.m I.BFinal) (CommonSpec I.m I.BFinal) where
  entry c₁ c₂ := if c₂ = I.invPerm c₁ then I.idemp.ePair c₁.2.1 c₁.2.2.1 else 0
  corner c₁ c₂ := by
    split_ifs with h
    · subst h
      have hab := I.invPerm_ab c₁
      change I.idemp.ePair c₁.2.1 c₁.2.2.1 * I.idemp.ePair c₁.2.1 c₁.2.2.1 *
          I.idemp.ePair (I.invPerm c₁).2.1 (I.invPerm c₁).2.2.1 = _
      rw [hab.1, hab.2, I.idemp.ePair_mul_self, I.idemp.ePair_mul_self]
    · simp

lemma PInvolutionMat_mul_self :
    I.PInvolutionMat.mul I.PInvolutionMat = ProjMat.id (CommonSpec I.m I.BFinal) := by
  ext c₁ c₂
  simp only [ProjMat.mul, PInvolutionMat, ProjMat.id]
  rw [Finset.sum_eq_single (I.invPerm c₁)]
  · have hab := I.invPerm_ab c₁
    rw [hab.1, hab.2, I.invPerm_involutive c₁]
    by_cases h : c₁ = c₂
    · subst h; simp
    · have h' : c₂ ≠ c₁ := Ne.symm h
      simp [h, h']
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Shorthand for `deltaCommonMat` and `deltaNeumannInv` at `targetChains, BFinal`. -/
abbrev deltaCommonFinal :
    ProjMat I.idemp (CommonSpec I.m I.BFinal) (CommonSpec I.m I.BFinal) :=
  I.deltaCommonMat I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge

abbrev deltaNeumannFinal :
    ProjMat I.idemp (CommonSpec I.m I.BFinal) (CommonSpec I.m I.BFinal) :=
  I.deltaNeumannInv I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge

lemma invPerm_eq_self_of_five (c : (CommonSpec I.m I.BFinal).Idx)
    (hin : c.2.2.2 = SpecialCoords.tIdx ∨ c.2.2.2 = I.coords.exchIdx ∨
      c.2.2.2 = I.coords.xIdx ∨ c.2.2.2 = I.coords.sLIdx ∨ c.2.2.2 = I.coords.sRIdx) :
    I.invPerm c = c := by
  rcases c with ⟨u, a, b, y⟩
  dsimp only at hin
  rcases hin with rfl | rfl | rfl | rfl | rfl
  · exact I.invPerm_setAside u a b ⟨0, by decide⟩
  · exact I.invPerm_setAside u a b ⟨1, by decide⟩
  · exact I.invPerm_setAside u a b ⟨2, by decide⟩
  · exact I.invPerm_setAside u a b ⟨3, by decide⟩
  · exact I.invPerm_setAside u a b ⟨4, by decide⟩

lemma invPerm_outside_five (c : (CommonSpec I.m I.BFinal).Idx)
    (hout : c.2.2.2 ≠ SpecialCoords.tIdx ∧ c.2.2.2 ≠ I.coords.exchIdx ∧
      c.2.2.2 ≠ I.coords.xIdx ∧ c.2.2.2 ≠ I.coords.sLIdx ∧ c.2.2.2 ≠ I.coords.sRIdx) :
    (I.invPerm c).2.2.2 ≠ SpecialCoords.tIdx ∧ (I.invPerm c).2.2.2 ≠ I.coords.exchIdx ∧
      (I.invPerm c).2.2.2 ≠ I.coords.xIdx ∧ (I.invPerm c).2.2.2 ≠ I.coords.sLIdx ∧
      (I.invPerm c).2.2.2 ≠ I.coords.sRIdx := by
  have haux : ∀ y₀, (y₀ = SpecialCoords.tIdx ∨ y₀ = I.coords.exchIdx ∨
      y₀ = I.coords.xIdx ∨ y₀ = I.coords.sLIdx ∨ y₀ = I.coords.sRIdx) →
      (I.invPerm c).2.2.2 = y₀ → c.2.2.2 = y₀ := by
    intro y₀ hy₀ h
    have hfix : I.invPerm (I.invPerm c) = I.invPerm c :=
      I.invPerm_eq_self_of_five (I.invPerm c) (by rw [h]; exact hy₀)
    rw [I.invPerm_involutive c] at hfix
    rw [hfix]; exact h
  exact ⟨fun h ↦ hout.1 (haux _ (Or.inl rfl) h),
         fun h ↦ hout.2.1 (haux _ (Or.inr (Or.inl rfl)) h),
         fun h ↦ hout.2.2.1 (haux _ (Or.inr (Or.inr (Or.inl rfl))) h),
         fun h ↦ hout.2.2.2.1 (haux _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h),
         fun h ↦ hout.2.2.2.2 (haux _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h)⟩

lemma PInvolutionMat_mul_delta :
    I.PInvolutionMat.mul I.deltaCommonFinal = I.deltaCommonFinal := by
  ext c₁ c₂
  simp only [ProjMat.mul, PInvolutionMat]
  rw [Finset.sum_eq_single (I.invPerm c₁)]
  · simp only [↓reduceIte]
    by_cases hin : c₁.2.2.2 = SpecialCoords.tIdx ∨ c₁.2.2.2 = I.coords.exchIdx ∨
        c₁.2.2.2 = I.coords.xIdx ∨ c₁.2.2.2 = I.coords.sLIdx ∨ c₁.2.2.2 = I.coords.sRIdx
    · rw [I.invPerm_eq_self_of_five c₁ hin]
      exact I.deltaCommonFinal.corner_left c₁ c₂
    · push Not at hin
      have hzero1 := (I.deltaCommonMat_zero_outside_five I.targetChains I.targetChains_valid
        I.BFinal I.hBFinal_ge c₁ hin).1 c₂
      have hout2 := I.invPerm_outside_five c₁ hin
      have hzero2 := (I.deltaCommonMat_zero_outside_five I.targetChains I.targetChains_valid
        I.BFinal I.hBFinal_ge (I.invPerm c₁) hout2).1 c₂
      rw [hzero1, hzero2, mul_zero]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma delta_mul_PInvolutionMat :
    I.deltaCommonFinal.mul I.PInvolutionMat = I.deltaCommonFinal := by
  ext c₁ c₂
  simp only [ProjMat.mul, PInvolutionMat]
  rw [Finset.sum_eq_single (I.invPerm c₂)]
  · have hi := I.invPerm_involutive c₂
    have hab := I.invPerm_ab c₂
    simp only [hi, ↓reduceIte, hab.1, hab.2]
    by_cases hin : c₂.2.2.2 = SpecialCoords.tIdx ∨ c₂.2.2.2 = I.coords.exchIdx ∨
        c₂.2.2.2 = I.coords.xIdx ∨ c₂.2.2.2 = I.coords.sLIdx ∨ c₂.2.2.2 = I.coords.sRIdx
    · rw [I.invPerm_eq_self_of_five c₂ hin]
      exact I.deltaCommonFinal.corner_right c₁ c₂
    · push Not at hin
      have hzero1 := (I.deltaCommonMat_zero_outside_five I.targetChains I.targetChains_valid
        I.BFinal I.hBFinal_ge c₂ hin).2 c₁
      have hout2 := I.invPerm_outside_five c₂ hin
      have hzero2 := (I.deltaCommonMat_zero_outside_five I.targetChains I.targetChains_valid
        I.BFinal I.hBFinal_ge (I.invPerm c₂) hout2).2 c₁
      rw [hzero1, hzero2, zero_mul]
  · intro c _ hc
    have hne : c₂ ≠ I.invPerm c := fun heq ↦ hc (by rw [heq, I.invPerm_involutive])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The invertible common-block matrix `P = P_involution + Δ_common`. -/
def PMat : ProjMat I.idemp (CommonSpec I.m I.BFinal) (CommonSpec I.m I.BFinal) :=
  I.PInvolutionMat + I.deltaCommonFinal

/-- The explicit inverse `P⁻¹ = P_involution + (deltaNeumannFinal - I)`. -/
def PInvMat : ProjMat I.idemp (CommonSpec I.m I.BFinal) (CommonSpec I.m I.BFinal) :=
  I.PInvolutionMat + (I.deltaNeumannFinal + -(ProjMat.id (E := I.idemp) (CommonSpec I.m I.BFinal)))

private lemma PMat_factor :
    I.PMat = I.PInvolutionMat.mul (ProjMat.id _ + I.deltaCommonFinal) := by
  rw [ProjMat.mul_add, ProjMat.mul_id, I.PInvolutionMat_mul_delta]; rfl

/-- The involution fixes the support of the correction. Hence the inverse
can also be read as a product, in the opposite order. -/
private lemma PInvMat_factor :
    I.PInvMat = I.deltaNeumannFinal.mul I.PInvolutionMat := by
  have h := I.deltaNeumannInv_mul_right I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge
  rw [ProjMat.add_mul, ProjMat.id_mul] at h
  have h' : (ProjMat.id _ + I.deltaCommonFinal).mul I.PInvMat = I.PInvolutionMat := by
    unfold PInvMat
    rw [ProjMat.add_mul, ProjMat.id_mul, ProjMat.mul_add, I.delta_mul_PInvolutionMat,
      ProjMat.mul_add, ProjMat.mul_neg, ProjMat.mul_id]
    rw [add_comm I.deltaCommonFinal, add_assoc _ _ I.deltaCommonFinal,
      neg_add_cancel, add_zero, add_assoc, add_right_comm I.deltaNeumannFinal, h,
      add_neg_cancel, add_zero]
  rw [← h', ← ProjMat.mul_assoc, I.deltaNeumannInv_mul_left, ProjMat.id_mul]

lemma PMat_mul_PInvMat : I.PMat.mul I.PInvMat = ProjMat.id (E := I.idemp) (CommonSpec I.m I.BFinal) := by
  rw [I.PMat_factor, I.PInvMat_factor, ProjMat.mul_assoc, ← ProjMat.mul_assoc _ I.deltaNeumannFinal,
    I.deltaNeumannInv_mul_right, ProjMat.id_mul, I.PInvolutionMat_mul_self]

lemma PInvMat_mul_PMat : I.PInvMat.mul I.PMat = ProjMat.id (E := I.idemp) (CommonSpec I.m I.BFinal) := by
  rw [I.PMat_factor, I.PInvMat_factor, ProjMat.mul_assoc, ← ProjMat.mul_assoc I.PInvolutionMat,
    I.PInvolutionMat_mul_self, ProjMat.id_mul, I.deltaNeumannInv_mul_left]

/-- Linear equivalence `P : CommonSpec BFinal ≃ₗ CommonSpec BFinal` with inverse `PInvMat`. -/
def PEquiv :
    ProjBimod I.idemp (CommonSpec I.m I.BFinal) ≃ₗ[EnvAlg k I.A]
      ProjBimod I.idemp (CommonSpec I.m I.BFinal) :=
  ProjMat.toLinearEquiv I.PMat I.PInvMat I.PMat_mul_PInvMat I.PInvMat_mul_PMat

/-- Outside the 5 chain coordinates `{tIdx, exchIdx, xIdx, sLIdx, sRIdx}`, `PInvMat` equals `PInvolutionMat`. -/
lemma PInvMat_entry_outside_five (c₁ c₂ : (CommonSpec I.m I.BFinal).Idx)
    (h : (c₁.2.2.2 ≠ SpecialCoords.tIdx ∧ c₁.2.2.2 ≠ I.coords.exchIdx ∧
          c₁.2.2.2 ≠ I.coords.xIdx ∧ c₁.2.2.2 ≠ I.coords.sLIdx ∧ c₁.2.2.2 ≠ I.coords.sRIdx) ∨
         (c₂.2.2.2 ≠ SpecialCoords.tIdx ∧ c₂.2.2.2 ≠ I.coords.exchIdx ∧
          c₂.2.2.2 ≠ I.coords.xIdx ∧ c₂.2.2.2 ≠ I.coords.sLIdx ∧ c₂.2.2.2 ≠ I.coords.sRIdx)) :
    I.PInvMat.entry c₁ c₂ = I.PInvolutionMat.entry c₁ c₂ := by
  have hsub : I.deltaNeumannFinal.entry c₁ c₂ +
      -(ProjMat.id (E := I.idemp) (CommonSpec I.m I.BFinal)).entry c₁ c₂ = 0 := by
    rcases h with h1 | h2
    · rw [(I.deltaNeumannInv_outside_five I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge
        c₁ h1).1 c₂, add_neg_cancel]
    · rw [(I.deltaNeumannInv_outside_five I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge
        c₂ h2).2 c₁, add_neg_cancel]
  change I.PInvolutionMat.entry c₁ c₂ +
    (I.deltaNeumannFinal.entry c₁ c₂ +
      -(ProjMat.id (E := I.idemp) (CommonSpec I.m I.BFinal)).entry c₁ c₂) = _
  rw [hsub, add_zero]

/-- On `isSourcePos → isTargetPos`, `PInvMat` equals `targetMat` (since `σ ≠ τ`). -/
lemma PInvMat_entry_src_to_tgt (σ τ : (CommonSpec I.m I.BFinal).Idx)
    (hσ : I.isSourcePos σ.1.val σ.2.2.2) (hτ : I.isTargetPos τ.1.val τ.2.2.2) :
    I.PInvMat.entry σ τ =
      I.targetMat.entry
        (⟨σ.1.val, I.isSourcePos_lt _ _ hσ⟩, σ.2)
        (⟨τ.1.val, I.isTargetPos_lt _ _ hτ⟩, τ.2) := by
  have hne : σ ≠ τ := fun heq ↦ by
    subst heq; exact I.not_isSourcePos_and_isTargetPos _ _ ⟨hσ, hτ⟩
  have hfix : I.invPerm σ = σ := by
    apply I.invPerm_eq_self_of_five
    rcases hσ with ⟨_, h | h⟩ | ⟨_, _, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hP0 : I.PInvolutionMat.entry σ τ = 0 := by
    simp [PInvolutionMat, hfix, Ne.symm hne]
  have hid0 : (ProjMat.id (E := I.idemp) (CommonSpec I.m I.BFinal)).entry σ τ = 0 := by
    simp [ProjMat.id, hne]
  change I.PInvolutionMat.entry σ τ +
    (I.deltaNeumannFinal.entry σ τ +
      -(ProjMat.id (E := I.idemp) (CommonSpec I.m I.BFinal)).entry σ τ) = _
  rw [hP0, hid0, neg_zero, add_zero, zero_add]
  exact I.targetChains_spec I.BFinal I.hBFinal_ge σ τ hσ hτ

lemma deltaCommonFinal_row_zero_of_not_source_not_x (σ : (CommonSpec I.m I.BFinal).Idx)
    (hnotSrc : ¬I.isSourcePos σ.1.val σ.2.2.2) (hnotX : σ.2.2.2 ≠ I.coords.xIdx) :
    ∀ c', I.deltaCommonFinal.entry σ c' = 0 :=
  I.delta_row_zero I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge σ hnotSrc hnotX

lemma deltaCommonFinal_col_zero_of_not_target_not_x (τ : (CommonSpec I.m I.BFinal).Idx)
    (hnotTgt : ¬I.isTargetPos τ.1.val τ.2.2.2) (hnotX : τ.2.2.2 ≠ I.coords.xIdx) :
    ∀ c', I.deltaCommonFinal.entry c' τ = 0 :=
  I.delta_col_zero I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge τ hnotTgt hnotX

lemma deltaNeumannFinal_row_id_of_row_zero (σ : (CommonSpec I.m I.BFinal).Idx)
    (hrow : ∀ c', I.deltaCommonFinal.entry σ c' = 0) (τ : (CommonSpec I.m I.BFinal).Idx) :
    I.deltaNeumannFinal.entry σ τ = (ProjMat.id (E := I.idemp) (CommonSpec I.m I.BFinal)).entry σ τ :=
  I.inverse_row I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge σ hrow τ

lemma deltaNeumannFinal_col_id_of_col_zero (τ : (CommonSpec I.m I.BFinal).Idx)
    (hcol : ∀ c', I.deltaCommonFinal.entry c' τ = 0) (σ : (CommonSpec I.m I.BFinal).Idx) :
    I.deltaNeumannFinal.entry σ τ = (ProjMat.id (E := I.idemp) (CommonSpec I.m I.BFinal)).entry σ τ :=
  I.inverse_col I.targetChains I.targetChains_valid I.BFinal I.hBFinal_ge τ hcol σ

end BlockElimInput

end GorensteinSymmetry.Part23
