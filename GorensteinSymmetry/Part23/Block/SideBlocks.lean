module

public import GorensteinSymmetry.Part23.Block.CommonBlock

/-! # The two side blocks and the new differential
-/

@[expose] public noncomputable section

open GorensteinSymmetry.Part1
open scoped TensorProduct

namespace GorensteinSymmetry.Part23

universe u

namespace BlockElimInput

variable {k : Type u} [Field k] (I : BlockElimInput k)

/-- The prescribed paths `l_{u,v} : p → c` from `I.exists_l`. -/
def lMat (u v : Fin I.BFinal) : I.A :=
  Classical.choose (I.exists_l (if u = v then 1 else 0) (fun d ↦ -I.αFactor (v, d) u)
    (fun d ↦ I.allowedSpan.neg_mem (I.αFactor_mem (v, d) u)))

/-- The prescribed paths `r_{u,v} : p → c` from `I.exists_r`. -/
def rMat (u v : Fin I.BFinal) : I.A :=
  Classical.choose (I.exists_r (if u = v then 1 else 0) (fun d ↦ I.βFactor (I.swapD (u, d)) v)
    (fun d ↦ I.βFactor_mem (I.swapD (u, d)) v))

lemma lMat_corner (u v : Fin I.BFinal) :
    I.idemp.e Vertex.p * I.lMat u v * I.idemp.e cVtx = I.lMat u v :=
  (Classical.choose_spec (I.exists_l (if u = v then 1 else 0) (fun d ↦ -I.αFactor (v, d) u)
    (fun d ↦ I.allowedSpan.neg_mem (I.αFactor_mem (v, d) u)))).1

lemma lMat_corner_left (u v : Fin I.BFinal) :
    I.idemp.e Vertex.p * I.lMat u v = I.lMat u v := by
  calc
    I.idemp.e Vertex.p * I.lMat u v
        = I.idemp.e Vertex.p * (I.idemp.e Vertex.p * I.lMat u v * I.idemp.e cVtx) := by
            rw [I.lMat_corner]
    _ = (I.idemp.e Vertex.p * I.idemp.e Vertex.p) * I.lMat u v * I.idemp.e cVtx := by
            simp only [_root_.mul_assoc]
    _ = I.lMat u v := by rw [I.idemp.e_mul_self, I.lMat_corner]

lemma F_lMat (u v : Fin I.BFinal) :
    I.subst.F (I.lMat u v) =
      placeAt I.idemp I.coords (I.lMat u v) I.coords.bLIdx +
      (if u = v then (1 : k) else 0) •
        (placeAt I.idemp I.coords (I.idemp.e Vertex.p) I.coords.sLIdx -
         placeAt I.idemp I.coords I.ePath I.coords.bRIdx) +
      ∑ d : Fin 16, placeAt I.idemp I.coords (-I.αFactor (v, d) u) (I.coords.dIdx d) :=
  (Classical.choose_spec (I.exists_l (if u = v then 1 else 0) (fun d ↦ -I.αFactor (v, d) u)
    (fun d ↦ I.allowedSpan.neg_mem (I.αFactor_mem (v, d) u)))).2

lemma rMat_corner (u v : Fin I.BFinal) :
    I.idemp.e Vertex.p * I.rMat u v * I.idemp.e cVtx = I.rMat u v :=
  (Classical.choose_spec (I.exists_r (if u = v then 1 else 0) (fun d ↦ I.βFactor (I.swapD (u, d)) v)
    (fun d ↦ I.βFactor_mem (I.swapD (u, d)) v))).1

lemma rMat_corner_left (u v : Fin I.BFinal) :
    I.idemp.e Vertex.p * I.rMat u v = I.rMat u v := by
  calc
    I.idemp.e Vertex.p * I.rMat u v
        = I.idemp.e Vertex.p * (I.idemp.e Vertex.p * I.rMat u v * I.idemp.e cVtx) := by
            rw [I.rMat_corner]
    _ = (I.idemp.e Vertex.p * I.idemp.e Vertex.p) * I.rMat u v * I.idemp.e cVtx := by
            simp only [_root_.mul_assoc]
    _ = I.rMat u v := by rw [I.idemp.e_mul_self, I.rMat_corner]

lemma F_rMat (u v : Fin I.BFinal) :
    I.subst.F (I.rMat u v) =
      placeAt I.idemp I.coords (I.rMat u v) I.coords.bRIdx +
      (if u = v then (1 : k) else 0) •
        (placeAt I.idemp I.coords (I.idemp.e Vertex.p) I.coords.sRIdx -
         placeAt I.idemp I.coords I.ePath I.coords.bLIdx) +
      ∑ d : Fin 16, placeAt I.idemp I.coords (I.βFactor (I.swapD (u, d)) v) (I.coords.dIdx d) :=
  (Classical.choose_spec (I.exists_r (if u = v then 1 else 0) (fun d ↦ I.βFactor (I.swapD (u, d)) v)
    (fun d ↦ I.βFactor_mem (I.swapD (u, d)) v))).2

lemma F_lMat_extraPos (u v : Fin I.BFinal) (a c : Vertex) (hc : c ≠ Vertex.p) :
    I.subst.F (I.lMat u v) (pPos I.m a) (I.coords.extraPos c hc) = 0 := by
  rw [I.F_lMat]
  by_cases huv : u = v <;>
    simp [huv, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, I.placeAt_extraPos]

lemma F_rMat_extraPos (u v : Fin I.BFinal) (a c : Vertex) (hc : c ≠ Vertex.p) :
    I.subst.F (I.rMat u v) (pPos I.m a) (I.coords.extraPos c hc) = 0 := by
  rw [I.F_rMat]
  by_cases huv : u = v <;>
    simp [huv, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, I.placeAt_extraPos]

lemma F_lMat_physPos_of_ne_p (u v : Fin I.BFinal) (a c : Vertex) (ha : a ≠ Vertex.p) (z : CoordIndex I.m) :
    I.subst.F (I.lMat u v) (pPos I.m a) (I.coords.physPos c z) = 0 := by
  rw [I.F_lMat]
  by_cases huv : u = v <;>
    simp [huv, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, I.placeAt_physPos, ha]

lemma F_rMat_physPos_of_ne_p (u v : Fin I.BFinal) (a c : Vertex) (ha : a ≠ Vertex.p) (z : CoordIndex I.m) :
    I.subst.F (I.rMat u v) (pPos I.m a) (I.coords.physPos c z) = 0 := by
  rw [I.F_rMat]
  by_cases huv : u = v <;>
    simp [huv, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, I.placeAt_physPos, ha]

lemma F_lMat_physPos_p (u v : Fin I.BFinal) (c : Vertex) (z : CoordIndex I.m) :
    I.subst.F (I.lMat u v) (pPos I.m Vertex.p) (I.coords.physPos c z) =
      (if z = I.coords.bLIdx then I.lMat u v * I.idemp.e c else 0) +
      (if u = v ∧ z = I.coords.sLIdx then I.idemp.e Vertex.p * I.idemp.e c else 0) +
      (if u = v ∧ z = I.coords.bRIdx then -(I.ePath * I.idemp.e c) else 0) +
      ∑ d : Fin 16, if z = I.coords.dIdx d then (-I.αFactor (v, d) u) * I.idemp.e c else 0 := by
  rw [I.F_lMat]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
    I.placeAt_physPos, true_and]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte, one_smul, true_and, sub_eq_add_neg, add_assoc]
    congr 2; by_cases hz : z = I.coords.bRIdx <;> simp [hz]
  · simp [huv]

lemma F_rMat_physPos_p (u v : Fin I.BFinal) (b : Vertex) (y : CoordIndex I.m) :
    I.subst.F (I.rMat u v) (pPos I.m Vertex.p) (I.coords.physPos b y) =
      (if y = I.coords.bRIdx then I.rMat u v * I.idemp.e b else 0) +
      (if u = v ∧ y = I.coords.sRIdx then I.idemp.e Vertex.p * I.idemp.e b else 0) +
      (if u = v ∧ y = I.coords.bLIdx then -(I.ePath * I.idemp.e b) else 0) +
      ∑ d : Fin 16, if y = I.coords.dIdx d then I.βFactor (I.swapD (u, d)) v * I.idemp.e b else 0 := by
  rw [I.F_rMat]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
    I.placeAt_physPos, true_and]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte, one_smul, true_and, sub_eq_add_neg, add_assoc]
    congr 2; by_cases hy : y = I.coords.bLIdx <;> simp [hy]
  · simp [huv]

/-- The `l ⊗ E` and `E ⊗ r` blocks of `D₊`, and the full map `D₊ : W₊(BFinal) → H₊(BFinal)`. -/
def LBlockMat : ProjMat I.idemp (WPlusSpec I.BFinal) (HPlusSpec I.BFinal) :=
  I.tensorBlock I.BFinal I.lMat (fun _ _ ↦ I.ePath) I.lMat_corner_left (fun _ _ ↦ I.ePath_corner_left)

def RBlockMat : ProjMat I.idemp (WPlusSpec I.BFinal) (HPlusSpec I.BFinal) :=
  I.tensorBlock I.BFinal (fun _ _ ↦ I.ePath) I.rMat (fun _ _ ↦ I.ePath_corner_left) I.rMat_corner_left

def DPlusMat : ProjMat I.idemp (WPlusSpec I.BFinal) (HPlusSpec I.BFinal) :=
  I.diagEEMat + I.CMat + I.LBlockMat + I.RBlockMat

/-- The surviving-to-common block `L : W₊(BFinal) → CommonSpec BFinal` from `Γ(LBlockMat)`. -/
def LMat : ProjMat I.idemp (WPlusSpec I.BFinal) (CommonSpec I.m I.BFinal) where
  entry x c :=
    if c.2.2.1 = x.2.1 then
      I.subst.F (I.lMat x.1 c.1) (pPos I.m Vertex.p) (I.coords.physPos c.2.1 c.2.2.2) ⊗ₜ[k]
        MulOpposite.op (I.idemp.e x.2.1)
    else 0
  corner x c := by
    split_ifs with hb
    · simp only [VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
      congr 1
      · have hc := I.subst.F_corner (I.lMat x.1 c.1) (pPos I.m Vertex.p) (I.coords.physPos c.2.1 c.2.2.2)
        simpa [pPos, I.coords.physPos_label] using hc
      · congr 1
        rw [hb, I.idemp.e_mul_self, I.idemp.e_mul_self]
    · simp

/-- The common-to-surviving block `R : CommonSpec BFinal → H₊(BFinal)` from `Γ(RBlockMat)`. -/
def RMat : ProjMat I.idemp (CommonSpec I.m I.BFinal) (HPlusSpec I.BFinal) where
  entry c y :=
    if c.2.1 = y.2.1 then
      I.idemp.e y.2.1 ⊗ₜ[k]
        MulOpposite.op (I.subst.F (I.rMat c.1 y.1) (pPos I.m Vertex.p) (I.coords.physPos c.2.2.1 c.2.2.2))
    else 0
  corner c y := by
    split_ifs with ha
    · simp only [VertexIdempotents.ePair, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
      congr 1
      · rw [ha, I.idemp.e_mul_self, I.idemp.e_mul_self]
      · congr 1
        have hc := I.subst.F_corner (I.rMat c.1 y.1) (pPos I.m Vertex.p) (I.coords.physPos c.2.2.1 c.2.2.2)
        simpa [pPos, I.coords.physPos_label, _root_.mul_assoc] using hc
    · simp

lemma gamma_LBlockMat
    (x : (WPlusSpec I.BFinal).Idx ⊕ (CommonSpec I.m I.BFinal).Idx ⊕ (ExtraExtraSpec I.BFinal).Idx)
    (y : (HPlusSpec I.BFinal).Idx ⊕ (CommonSpec I.m I.BFinal).Idx ⊕ (ExtraExtraSpec I.BFinal).Idx) :
    (I.subst.gammaMat I.LBlockMat).entry
        ((I.splitGammaWPlus I.BFinal).symm x) ((I.splitGammaHPlus I.BFinal).symm y) =
      match x, y with
      | .inl x₀, .inr (.inl c₀) => I.LMat.entry x₀ c₀
      | _, _ => 0 := by
  rw [LBlockMat, I.gamma_tensorBlock]
  have hlo (u v) (a : NonP) (c z) := I.F_lMat_physPos_of_ne_p u v a.1 c a.2 z
  rcases x with ⟨u, b⟩ | ⟨u, a, b, y₀⟩ | ⟨u, a, b⟩ <;>
    rcases y with ⟨v, c⟩ | ⟨v, c, d, z₀⟩ | ⟨v, c, d⟩
  all_goals
    simp only [I.splitGammaWPlus_symm_coord_surv, I.splitGammaWPlus_symm_coord_common,
      I.splitGammaWPlus_symm_coord_ee, I.splitGammaHPlus_symm_coord_surv,
      I.splitGammaHPlus_symm_coord_common, I.splitGammaHPlus_symm_coord_ee,
      I.splitGammaWPlus_symm_copy_surv, I.splitGammaWPlus_symm_copy_common,
      I.splitGammaWPlus_symm_copy_ee, I.splitGammaHPlus_symm_copy_surv,
      I.splitGammaHPlus_symm_copy_common, I.splitGammaHPlus_symm_copy_ee,
      I.F_lMat_extraPos, I.F_ePath_physPos, I.F_ePath_extraPos, hlo, TensorProduct.zero_tmul,
      MulOpposite.op_zero, TensorProduct.tmul_zero]
  by_cases h : d = b.1 <;> simp [LMat,h]

lemma gamma_RBlockMat
    (x : (WPlusSpec I.BFinal).Idx ⊕ (CommonSpec I.m I.BFinal).Idx ⊕ (ExtraExtraSpec I.BFinal).Idx)
    (y : (HPlusSpec I.BFinal).Idx ⊕ (CommonSpec I.m I.BFinal).Idx ⊕ (ExtraExtraSpec I.BFinal).Idx) :
    (I.subst.gammaMat I.RBlockMat).entry
        ((I.splitGammaWPlus I.BFinal).symm x) ((I.splitGammaHPlus I.BFinal).symm y) =
      match x, y with
      | .inr (.inl c₀), .inl y₀ => I.RMat.entry c₀ y₀
      | _, _ => 0 := by
  rw [RBlockMat, I.gamma_tensorBlock]
  have hro (u v) (a : NonP) (c z) := I.F_rMat_physPos_of_ne_p u v a.1 c a.2 z
  rcases x with ⟨u, b⟩ | ⟨u, a, b, y₀⟩ | ⟨u, a, b⟩ <;>
    rcases y with ⟨v, c⟩ | ⟨v, c, d, z₀⟩ | ⟨v, c, d⟩
  all_goals
    simp only [I.splitGammaWPlus_symm_coord_surv, I.splitGammaWPlus_symm_coord_common,
      I.splitGammaWPlus_symm_coord_ee, I.splitGammaHPlus_symm_coord_surv,
      I.splitGammaHPlus_symm_coord_common, I.splitGammaHPlus_symm_coord_ee,
      I.splitGammaWPlus_symm_copy_surv, I.splitGammaWPlus_symm_copy_common,
      I.splitGammaWPlus_symm_copy_ee, I.splitGammaHPlus_symm_copy_surv,
      I.splitGammaHPlus_symm_copy_common, I.splitGammaHPlus_symm_copy_ee,
      I.F_rMat_extraPos, I.F_ePath_physPos, I.F_ePath_extraPos, hro, TensorProduct.zero_tmul,
      MulOpposite.op_zero, TensorProduct.tmul_zero]
  by_cases h : a = c.1 <;> simp [RMat,h]

/-- Master 9-block evaluation of `Γ(DPlusMat)` under `splitGammaWPlus` and `splitGammaHPlus`. -/
lemma gamma_DPlusMat
    (x : (WPlusSpec I.BFinal).Idx ⊕ (CommonSpec I.m I.BFinal).Idx ⊕ (ExtraExtraSpec I.BFinal).Idx)
    (y : (HPlusSpec I.BFinal).Idx ⊕ (CommonSpec I.m I.BFinal).Idx ⊕ (ExtraExtraSpec I.BFinal).Idx) :
    (I.subst.gammaMat I.DPlusMat).entry
        ((I.splitGammaWPlus I.BFinal).symm x) ((I.splitGammaHPlus I.BFinal).symm y) =
      match x, y with
      | .inl x₀, .inr (.inl c₀) => I.LMat.entry x₀ c₀
      | .inr (.inl c₀), .inl y₀ => I.RMat.entry c₀ y₀
      | .inr (.inl c₁), .inr (.inl c₂) => I.PMat.entry c₁ c₂
      | .inr (.inr e₁), .inr (.inr e₂) => (ProjMat.id (E := I.idemp) (ExtraExtraSpec I.BFinal)).entry e₁ e₂
      | _, _ => 0 := by
  unfold DPlusMat
  rw [I.gammaMat_add, I.gammaMat_add, I.gammaMat_add]
  change (I.subst.gammaMat I.diagEEMat).entry _ _ + (I.subst.gammaMat I.CMat).entry _ _ +
      (I.subst.gammaMat I.LBlockMat).entry _ _ + (I.subst.gammaMat I.RBlockMat).entry _ _ = _
  rw [I.gamma_diagEEMat x y, I.gamma_LBlockMat x y, I.gamma_RBlockMat x y]
  rcases x with x₀ | c₁ | e₁ <;> rcases y with y₀ | c₂ | e₂
  · rw [I.gamma_CMat_nonCommon_zero _ _ (by simp)]; simp
  · rw [I.gamma_CMat_nonCommon_zero _ _ (by simp)]; simp
  · rw [I.gamma_CMat_nonCommon_zero _ _ (by simp)]; simp
  · rw [I.gamma_CMat_nonCommon_zero _ _ (by simp)]; simp
  · rw [I.gamma_CMat_common]; simp
  · rw [I.gamma_CMat_nonCommon_zero _ _ (by simp)]; simp
  · rw [I.gamma_CMat_nonCommon_zero _ _ (by simp)]; simp
  · rw [I.gamma_CMat_nonCommon_zero _ _ (by simp)]; simp
  · rw [I.gamma_CMat_nonCommon_zero _ _ (by simp)]; simp

end BlockElimInput

end GorensteinSymmetry.Part23
