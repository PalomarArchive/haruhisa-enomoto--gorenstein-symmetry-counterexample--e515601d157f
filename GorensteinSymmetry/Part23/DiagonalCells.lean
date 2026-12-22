module

public import GorensteinSymmetry.Part23.CornerBimodules

/-! # Matrix representations and the differential on diagonal cells -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open GorensteinSymmetry.Part5
open scoped DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part23

universe u

section CellBimoduleSection

variable {k : Type u} [Field k]

/-- Induction principle for `PathAlg k Q` on basis words `ofWord w`. -/
@[elab_as_elim]
lemma PathAlg.induction_word {Q : FreeGradedQuiver} {P : PathAlg k Q → Prop} (x : PathAlg k Q)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (c : k) a, P a → P (c • a)) (ofWord : ∀ w, P (PathAlg.ofWord w)) : P x :=
  PathAlg.induction_linear x zero add fun w c ↦ by
    rw [PathAlg.single_eq_smul_ofWord]; exact smul c _ (ofWord w)

/-- Compose two DGA homomorphisms `ψ ∘ φ`. -/
def dgaHomComp {A B C : DifferentialGradedAlgebra.{u, u} k} (ψ : B.Hom C) (φ : A.Hom B) :
    A.Hom C where
  toAlgebraHom := ψ.toAlgebraHom.comp φ.toAlgebraHom
  map_grading n a ha := ψ.map_grading n _ (φ.map_grading n a ha)
  map_d a := by simp only [AlgHom.comp_apply, φ.map_d, ψ.map_d]

/-- Evaluate a path in a free graded quiver along a family of generator matrices in a `k`-algebra. -/
def evalMatrixPath {Q : FreeGradedQuiver} {B : Type u} [Ring B]
    (Idx : Q.V → Type) [∀ v, Fintype (Idx v)] [∀ v, DecidableEq (Idx v)]
    (idem : ∀ {v : Q.V}, Idx v → B)
    (matGen : ∀ g : Q.G, Idx (Q.src g) → Idx (Q.tgt g) → B) :
    ∀ {u v : Q.V}, GPath Q u v → Idx u → Idx v → B
  | _, _, .nil _, α, β => if α = β then idem α else 0
  | _, _, .cons g p, α, β => ∑ γ : Idx (Q.tgt g), matGen g α γ * evalMatrixPath Idx idem matGen p γ β

/-- Linear extension of `evalMatrixPath` to `PathAlg k Q` for fixed endpoints `(u, v)` and indices
`(α, β)`. -/
def evalMatrixAlg {Q : FreeGradedQuiver} {B : Type u} [Ring B] [Algebra k B]
    (Idx : Q.V → Type) [∀ v, Fintype (Idx v)] [∀ v, DecidableEq (Idx v)]
    (idem : ∀ {v : Q.V}, Idx v → B)
    (matGen : ∀ g : Q.G, Idx (Q.src g) → Idx (Q.tgt g) → B)
    (u v : Q.V) (α : Idx u) (β : Idx v) : PathAlg k Q →ₗ[k] B :=
  PathAlg.liftWord fun (w : PathWord Q) ↦
    if hu : w.src = u then
      if hv : w.tgt = v then
        evalMatrixPath Idx idem matGen (hu ▸ hv ▸ w.path) α β
      else 0
    else 0

/-- A differential graded matrix representation of a `FreeGradedQuiverDGA` `T` in a dg `k`-algebra `B`. -/
structure MatrixRep (T : FreeGradedQuiverDGA k) (B : DifferentialGradedAlgebra.{u, u} k) where
  Idx : T.V → Type
  [fintypeIdx : ∀ v, Fintype (Idx v)]
  [decEqIdx : ∀ v, DecidableEq (Idx v)]
  idem : ∀ {v : T.V}, Idx v → DGIdem B
  matGen : ∀ g : T.G, Idx (T.src g) → Idx (T.tgt g) → B.A
  matGen_idem_left : ∀ g α β, (idem α).val * matGen g α β = matGen g α β
  matGen_idem_right : ∀ g α β, matGen g α β * (idem β).val = matGen g α β
  matGen_mem : ∀ g α β, matGen g α β ∈ B.grading (T.deg g)
  matGen_d : ∀ g α β,
    B.d (matGen g α β) =
      evalMatrixAlg Idx (fun x ↦ (idem x).val) matGen (T.src g) (T.tgt g) α β (T.dGen g)

attribute [instance] MatrixRep.fintypeIdx MatrixRep.decEqIdx

namespace MatrixRep

variable {T : FreeGradedQuiverDGA k} {B C : DifferentialGradedAlgebra.{u, u} k}

/-- Evaluate a path `p : GPath u v` in `R : MatrixRep T B`. -/
def evalPath (R : MatrixRep T B) {u v : T.V} (p : GPath T.toFreeGradedQuiver u v)
    (α : R.Idx u) (β : R.Idx v) : B.A :=
  evalMatrixPath R.Idx (fun x ↦ (R.idem x).val) R.matGen p α β

/-- Evaluate an algebra element `x : PathAlg k T.toFreeGradedQuiver` at `(u, v, α, β)`. -/
def evalEntry (R : MatrixRep T B) (u v : T.V) (α : R.Idx u) (β : R.Idx v) :
    PathAlg k T.toFreeGradedQuiver →ₗ[k] B.A :=
  evalMatrixAlg R.Idx (fun x ↦ (R.idem x).val) R.matGen u v α β

@[simp] lemma evalPath_nil (R : MatrixRep T B) (v : T.V) (α β : R.Idx v) :
    R.evalPath (.nil v) α β = if α = β then (R.idem α).val else 0 := rfl

@[simp] lemma evalPath_cons (R : MatrixRep T B) {w : T.V} (g : T.G)
    (p : GPath T.toFreeGradedQuiver (T.tgt g) w) (α : R.Idx (T.src g)) (β : R.Idx w) :
    R.evalPath (.cons g p) α β = ∑ γ : R.Idx (T.tgt g), R.matGen g α γ * R.evalPath p γ β := rfl

lemma evalPath_idem_left (R : MatrixRep T B) {u v : T.V} (p : GPath T.toFreeGradedQuiver u v)
    (α : R.Idx u) (β : R.Idx v) :
    (R.idem α).val * R.evalPath p α β = R.evalPath p α β := by
  cases p with
  | nil _ =>
    simp only [evalPath_nil]
    split_ifs
    · exact (R.idem α).idem
    · simp
  | cons g q =>
    simp only [evalPath_cons, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← mul_assoc, R.matGen_idem_left]

lemma evalPath_idem_right (R : MatrixRep T B) {u v : T.V} (p : GPath T.toFreeGradedQuiver u v)
    (α : R.Idx u) (β : R.Idx v) :
    R.evalPath p α β * (R.idem β).val = R.evalPath p α β := by
  induction p with
  | nil _ =>
    simp only [evalPath_nil]
    split_ifs with h
    · subst h; exact (R.idem α).idem
    · simp
  | cons g q ih =>
    simp only [evalPath_cons, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [mul_assoc, ih]

lemma evalPath_single (R : MatrixRep T B) (g : T.G) (α : R.Idx (T.src g)) (β : R.Idx (T.tgt g)) :
    R.evalPath (GPath.single g) α β = R.matGen g α β := by
  simp only [GPath.single, evalPath_cons, evalPath_nil, mul_ite, mul_zero]
  simp [R.matGen_idem_right]

lemma evalPath_append (R : MatrixRep T B) {u v w : T.V}
    (p : GPath T.toFreeGradedQuiver u v) (q : GPath T.toFreeGradedQuiver v w)
    (α : R.Idx u) (β : R.Idx w) :
    R.evalPath (GPath.append p q) α β =
      ∑ γ : R.Idx v, R.evalPath p α γ * R.evalPath q γ β := by
  induction p with
  | nil _ =>
    simp only [GPath.nil_append, evalPath_nil, ite_mul, zero_mul]
    simp [R.evalPath_idem_left]
  | cons g p ih =>
    simp only [GPath.append, evalPath_cons, ih, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    rw [mul_assoc]

lemma evalPath_mem (R : MatrixRep T B) {u v : T.V} (p : GPath T.toFreeGradedQuiver u v)
    (α : R.Idx u) (β : R.Idx v) :
    R.evalPath p α β ∈ B.grading p.deg := by
  induction p with
  | nil _ =>
    simp only [evalPath_nil, GPath.deg]
    split_ifs
    · exact (R.idem α).mem_zero
    · exact Submodule.zero_mem _
  | cons g q ih =>
    simp only [evalPath_cons, GPath.deg]
    refine Submodule.sum_mem _ fun γ _ ↦ SetLike.mul_mem_graded (R.matGen_mem g α γ) (ih γ β)

@[simp] lemma evalEntry_ofWord (R : MatrixRep T B) (u v : T.V) (α : R.Idx u) (β : R.Idx v)
    (w : PathWord T.toFreeGradedQuiver) :
    R.evalEntry u v α β (PathAlg.ofWord w) =
      if hu : w.src = u then
        if hv : w.tgt = v then
          R.evalPath (hu ▸ hv ▸ w.path) α β
        else 0
      else 0 :=
  PathAlg.liftWord_ofWord _ w

@[simp] lemma evalEntry_ofPath (R : MatrixRep T B) {u v : T.V} (p : GPath T.toFreeGradedQuiver u v)
    (α : R.Idx u) (β : R.Idx v) :
    R.evalEntry u v α β (PathAlg.ofPath p) = R.evalPath p α β := by
  simp [PathAlg.ofPath]

@[simp] lemma evalEntry_e_same (R : MatrixRep T B) (v : T.V) (α β : R.Idx v) :
    R.evalEntry v v α β (PathAlg.e v) = if α = β then (R.idem α).val else 0 := by
  simp [PathAlg.e, PathWord.nilWord]

lemma evalEntry_e (R : MatrixRep T B) (u v w : T.V) (α : R.Idx u) (β : R.Idx v) :
    R.evalEntry u v α β (PathAlg.e w) =
      if hu : w = u then if hv : w = v then
        if (hu ▸ α) = (hv ▸ β) then (R.idem α).val else 0
      else 0 else 0 := by
  by_cases hu : w = u
  · subst hu
    by_cases hv : w = v
    · subst hv; simp [PathAlg.e, PathWord.nilWord]
    · simp [PathAlg.e, PathWord.nilWord, hv]
  · simp [PathAlg.e, PathWord.nilWord, hu]

@[simp] lemma evalEntry_gen (R : MatrixRep T B) (g : T.G) (α : R.Idx (T.src g))
    (β : R.Idx (T.tgt g)) :
    R.evalEntry (T.src g) (T.tgt g) α β (PathAlg.gen g) = R.matGen g α β := by
  simp [PathAlg.gen, PathWord.genWord, evalPath_single]

lemma evalEntry_idem_left (R : MatrixRep T B) (u v : T.V) (α : R.Idx u) (β : R.Idx v)
    (x : PathAlg k T.toFreeGradedQuiver) :
    (R.idem α).val * R.evalEntry u v α β x = R.evalEntry u v α β x := by
  induction x using PathAlg.induction_word with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]
  | smul c x hx => simp [map_smul, hx]
  | ofWord w =>
    simp only [evalEntry_ofWord]
    split_ifs
    · exact R.evalPath_idem_left _ α β
    · simp
    · simp

lemma evalEntry_idem_right (R : MatrixRep T B) (u v : T.V) (α : R.Idx u) (β : R.Idx v)
    (x : PathAlg k T.toFreeGradedQuiver) :
    R.evalEntry u v α β x * (R.idem β).val = R.evalEntry u v α β x := by
  induction x using PathAlg.induction_word with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, add_mul, h₁, h₂]
  | smul c x hx => simp [map_smul, hx]
  | ofWord w =>
    simp only [evalEntry_ofWord]
    split_ifs
    · exact R.evalPath_idem_right _ α β
    · simp
    · simp

lemma evalEntry_mul (R : MatrixRep T B) (u z : T.V) (α : R.Idx u) (β : R.Idx z)
    (x y : PathAlg k T.toFreeGradedQuiver) :
    R.evalEntry u z α β (x * y) =
      ∑ w : T.V, ∑ γ : R.Idx w, R.evalEntry u w α γ x * R.evalEntry w z γ β y := by
  induction x using PathAlg.induction_word with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂, Finset.sum_add_distrib]
  | smul c x hx =>
    simp only [smul_mul_assoc, map_smul, hx, Finset.smul_sum]
  | ofWord w₁ =>
    induction y using PathAlg.induction_word with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂, Finset.sum_add_distrib]
    | smul c y hy =>
      simp only [mul_smul_comm, map_smul, hy, Finset.smul_sum]
    | ofWord w₂ =>
      rw [PathAlg.ofWord_mul_ofWord]
      have hterm : ∀ w : T.V, (∑ γ : R.Idx w,
            R.evalEntry u w α γ (PathAlg.ofWord w₁) * R.evalEntry w z γ β (PathAlg.ofWord w₂)) =
          if hw : w₁.tgt = w then
            if hw' : w₂.src = w then
              if hu : w₁.src = u then
                if hz : w₂.tgt = z then
                  ∑ γ : R.Idx w, R.evalPath (hu ▸ hw ▸ w₁.path) α γ *
                    R.evalPath (hw' ▸ hz ▸ w₂.path) γ β
                else 0
              else 0
            else 0
          else 0 := fun w ↦ by
        simp only [evalEntry_ofWord]
        by_cases hw : w₁.tgt = w <;> by_cases hw' : w₂.src = w <;>
          by_cases hu : w₁.src = u <;> by_cases hz : w₂.tgt = z <;> simp [hw, hw', hu, hz]
      simp_rw [hterm]
      rcases w₁ with ⟨u₁, v₁, p₁⟩
      rcases w₂ with ⟨u₂, v₂, p₂⟩
      by_cases hmid : v₁ = u₂
      · subst hmid
        simp only [PathAlg.mulWord, PathWord.compOption, ↓reduceDIte, evalEntry_ofWord]
        have hsum : (∑ w : T.V, if hw : v₁ = w then if hw' : v₁ = w then
              if hu : u₁ = u then if hz : v₂ = z then
                ∑ γ : R.Idx w, R.evalPath (hu ▸ hw ▸ p₁) α γ * R.evalPath (hw' ▸ hz ▸ p₂) γ β
              else 0 else 0 else 0 else 0) =
            if hu : u₁ = u then if hz : v₂ = z then
              ∑ γ : R.Idx v₁, R.evalPath (hu ▸ p₁) α γ * R.evalPath (hz ▸ p₂) γ β
            else 0 else 0 := by
          rw [Finset.sum_eq_single v₁]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · intro h; exact absurd (Finset.mem_univ v₁) h
        rw [hsum]
        by_cases hu : u₁ = u <;> by_cases hz : v₂ = z
        · subst hu; subst hz; simp [evalPath_append]
        · simp [hu, hz]
        · simp [hu]
        · simp [hu]
      · simp only [PathAlg.mulWord, PathWord.compOption, hmid, ↓reduceDIte, map_zero]
        symm
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hw : v₁ = w
        · subst hw; simp [Ne.symm hmid]
        · simp [hw]

lemma evalEntry_mem (R : MatrixRep T B) (u v : T.V) (α : R.Idx u) (β : R.Idx v)
    {n : ℤ} {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading (k := k) n) :
    R.evalEntry u v α β x ∈ B.grading n := by
  rw [← PathAlg.sum_coeff_smul_ofWord x, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdeg : w.path.deg = n := hx w (Finsupp.mem_support_iff.mp hw)
  rw [evalEntry_ofWord]
  split_ifs with hu hv
  · subst hu; subst hv; simpa [hdeg] using R.evalPath_mem w.path α β
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

lemma evalPath_d (R : MatrixRep T B) {u v : T.V} (p : GPath T.toFreeGradedQuiver u v)
    (α : R.Idx u) (β : R.Idx v) :
    B.d (R.evalPath p α β) = R.evalEntry u v α β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath p)) := by
  induction p with
  | nil v =>
    simp only [evalPath_nil, PathAlg.ofPath, PathAlg.gradedLeibnizExtend_ofWord, PathAlg.dPath, map_zero]
    split_ifs
    · exact (R.idem α).d_eq_zero
    · exact map_zero B.d
  | cons g q ih =>
    have hpath : PathAlg.ofPath (k := k) (GPath.cons g q) = PathAlg.gen g * PathAlg.ofPath q := by
      simpa [PathAlg.gen, PathAlg.ofPath, PathWord.genWord, GPath.single, GPath.append] using
        (PathAlg.ofPath_mul_ofPath (k := k) (GPath.single g) q).symm
    have hleib := PathAlg.gradedLeibnizExtend_leibniz T.dGen T.dGen_corner (T.deg g) q.deg
      (PathAlg.gen g) (PathAlg.ofPath q) (PathAlg.gen_mem_grading g) (PathAlg.ofPath_mem_grading q)
    rw [hpath, hleib, map_add, map_zsmul, evalPath_cons, map_sum,
      evalEntry_mul, evalEntry_mul]
    have hdg : PathAlg.gradedLeibnizExtend T.dGen (PathAlg.gen g) = T.dGen g :=
      PathAlg.gradedLeibnizExtend_gen T.dGen g T.dGen_corner
    have hterm1 : (∑ w : T.V, ∑ γ : R.Idx w,
          R.evalEntry (T.src g) w α γ (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.gen g)) *
            R.evalEntry w _ γ β (PathAlg.ofPath q)) =
        ∑ γ : R.Idx (T.tgt g), B.d (R.matGen g α γ) * R.evalPath q γ β := by
      rw [Finset.sum_eq_single (T.tgt g)]
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [hdg, R.matGen_d g α γ, evalEntry_ofPath]; rfl
      · intro w _ hw
        refine Finset.sum_eq_zero fun γ _ ↦ ?_
        have h0 : R.evalEntry w _ γ β (PathAlg.ofPath q) = 0 := by
          simp [PathAlg.ofPath, evalEntry_ofWord, Ne.symm hw]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hterm2 : (∑ w : T.V, ∑ γ : R.Idx w,
          R.evalEntry (T.src g) w α γ (PathAlg.gen g) *
            R.evalEntry w _ γ β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath q))) =
        ∑ γ : R.Idx (T.tgt g), R.matGen g α γ * B.d (R.evalPath q γ β) := by
      rw [Finset.sum_eq_single (T.tgt g)]
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [evalEntry_gen, ← ih γ β]
      · intro w _ hw
        refine Finset.sum_eq_zero fun γ _ ↦ ?_
        have h0 : R.evalEntry (T.src g) w α γ (PathAlg.gen g) = 0 := by
          simp [PathAlg.gen, PathWord.genWord, evalEntry_ofWord, Ne.symm hw]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hterm1, hterm2, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    exact B.leibniz (T.deg g) q.deg (R.matGen g α γ) (R.evalPath q γ β)
      (R.matGen_mem g α γ) (R.evalPath_mem q γ β)

lemma evalEntry_d (R : MatrixRep T B) (u v : T.V) (α : R.Idx u) (β : R.Idx v)
    (x : PathAlg k T.toFreeGradedQuiver) :
    B.d (R.evalEntry u v α β x) = R.evalEntry u v α β (PathAlg.gradedLeibnizExtend T.dGen x) := by
  induction x using PathAlg.induction_word with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | smul c x hx => simp [map_smul, hx]
  | ofWord w =>
    rcases w with ⟨u', v', p⟩
    change B.d (R.evalEntry u v α β (PathAlg.ofPath p)) =
      R.evalEntry u v α β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath p))
    by_cases hu : u' = u
    · subst hu
      by_cases hv : v' = v
      · subst hv
        rw [evalEntry_ofPath, evalPath_d]
      · have h0L : R.evalEntry u' v α β (PathAlg.ofPath p) = 0 := by
          simp [PathAlg.ofPath, evalEntry_ofWord, hv]
        have hmem : PathAlg.dPath T.dGen p ∈ PathAlg.corner (k := k) u' v' :=
          PathAlg.dPath_mem_corner T.dGen T.dGen_corner p
        have h0R : R.evalEntry u' v α β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath p)) = 0 := by
          rw [PathAlg.gradedLeibnizExtend_ofPath, ← PathAlg.sum_coeff_smul_ofWord (PathAlg.dPath T.dGen p),
            map_sum]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hwt := hmem w (Finsupp.mem_support_iff.mp hw)
          simp [evalEntry_ofWord, hwt.1, hwt.2, hv]
        rw [h0L, map_zero, h0R]
    · have h0L : R.evalEntry u v α β (PathAlg.ofPath p) = 0 := by
        simp [PathAlg.ofPath, evalEntry_ofWord, hu]
      have hmem : PathAlg.dPath T.dGen p ∈ PathAlg.corner (k := k) u' v' :=
        PathAlg.dPath_mem_corner T.dGen T.dGen_corner p
      have h0R : R.evalEntry u v α β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath p)) = 0 := by
        rw [PathAlg.gradedLeibnizExtend_ofPath, ← PathAlg.sum_coeff_smul_ofWord (PathAlg.dPath T.dGen p),
          map_sum]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hwt := hmem w (Finsupp.mem_support_iff.mp hw)
        simp [evalEntry_ofWord, hwt.1, hu]
      rw [h0L, map_zero, h0R]

/-- Push forward a `MatrixRep T B` along a DGA homomorphism `φ : B.Hom C`. -/
@[reducible] def map (R : MatrixRep T B) (φ : B.Hom C) : MatrixRep T C where
  Idx := R.Idx
  fintypeIdx := R.fintypeIdx
  decEqIdx := R.decEqIdx
  idem α := (R.idem α).map φ
  matGen g α β := φ.toAlgebraHom (R.matGen g α β)
  matGen_idem_left g α β := by
    change φ.toAlgebraHom (R.idem α).val * φ.toAlgebraHom (R.matGen g α β) = _
    rw [← map_mul, R.matGen_idem_left]
  matGen_idem_right g α β := by
    change φ.toAlgebraHom (R.matGen g α β) * φ.toAlgebraHom (R.idem β).val = _
    rw [← map_mul, R.matGen_idem_right]
  matGen_mem g α β := φ.map_grading (T.deg g) _ (R.matGen_mem g α β)
  matGen_d g α β := by
    rw [← φ.map_d, R.matGen_d]
    have hpath : ∀ {u v} (p : GPath T.toFreeGradedQuiver u v) (α : R.Idx u) (β : R.Idx v),
        φ.toAlgebraHom (evalMatrixPath R.Idx (fun x ↦ (R.idem x).val) R.matGen p α β) =
          evalMatrixPath R.Idx (fun x ↦ ((R.idem x).map φ).val)
            (fun g a b ↦ φ.toAlgebraHom (R.matGen g a b)) p α β := by
      intro u v p
      induction p with
      | nil _ => intro α β; simp [evalMatrixPath]; split_ifs <;> simp [DGIdem.map]
      | cons g q ih =>
        intro α β
        simp only [evalMatrixPath, map_sum, map_mul, ih]
    have halg : ∀ (x : PathAlg k T.toFreeGradedQuiver),
        φ.toAlgebraHom (evalMatrixAlg R.Idx (fun x ↦ (R.idem x).val) R.matGen
            (T.src g) (T.tgt g) α β x) =
          evalMatrixAlg R.Idx (fun x ↦ ((R.idem x).map φ).val)
            (fun g a b ↦ φ.toAlgebraHom (R.matGen g a b)) (T.src g) (T.tgt g) α β x := fun x ↦ by
      induction x using PathAlg.induction_word with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | smul c x hx => simp [map_smul, hx]
      | ofWord w =>
        simp only [evalMatrixAlg, PathAlg.liftWord_ofWord]
        split_ifs
        · exact hpath _ α β
        · exact map_zero _
        · exact map_zero _
    exact halg (T.dGen g)

lemma map_evalPath (R : MatrixRep T B) (φ : B.Hom C) {u v : T.V}
    (p : GPath T.toFreeGradedQuiver u v) (α : R.Idx u) (β : R.Idx v) :
    (R.map φ).evalPath p α β = φ.toAlgebraHom (R.evalPath p α β) := by
  change evalMatrixPath R.Idx (fun x ↦ ((R.idem x).map φ).val)
      (fun g a b ↦ φ.toAlgebraHom (R.matGen g a b)) p α β =
    φ.toAlgebraHom (evalMatrixPath R.Idx (fun x ↦ (R.idem x).val) R.matGen p α β)
  induction p with
  | nil _ =>
    simp only [evalMatrixPath]
    split_ifs
    · rfl
    · exact (map_zero φ.toAlgebraHom).symm
  | cons g q ih =>
    simp only [evalMatrixPath, map_sum, map_mul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [ih]

lemma map_evalEntry (R : MatrixRep T B) (φ : B.Hom C) (u v : T.V) (α : R.Idx u) (β : R.Idx v)
    (x : PathAlg k T.toFreeGradedQuiver) :
    (R.map φ).evalEntry u v α β x = φ.toAlgebraHom (R.evalEntry u v α β x) := by
  induction x using PathAlg.induction_word with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | smul c x hx => simp [map_smul, hx]
  | ofWord w =>
    change evalMatrixAlg R.Idx (fun x ↦ ((R.idem x).map φ).val)
        (fun g a b ↦ φ.toAlgebraHom (R.matGen g a b)) u v α β (PathAlg.ofWord w) =
      φ.toAlgebraHom (evalMatrixAlg R.Idx (fun x ↦ (R.idem x).val) R.matGen u v α β (PathAlg.ofWord w))
    simp only [evalMatrixAlg, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · exact R.map_evalPath φ (hu ▸ hv ▸ w.path) α β
    · exact (map_zero φ.toAlgebraHom).symm
    · exact (map_zero φ.toAlgebraHom).symm

/-- The rank-`1` matrix representation of `T` in `B` induced by a DGA homomorphism `φ : T.toDGA ⟶ B`. -/
@[reducible] def ofHom (T : FreeGradedQuiverDGA k) {B : DifferentialGradedAlgebra.{u, u} k}
    (φ : T.toDGA.Hom B) : MatrixRep T B where
  Idx _ := PUnit
  fintypeIdx _ := inferInstance
  decEqIdx _ := inferInstance
  idem {v} _ := (T.vertexIdem v).map φ
  matGen g _ _ := φ.toAlgebraHom (PathAlg.gen g)
  matGen_idem_left g _ _ := by
    have hmul : φ.toAlgebraHom (PathAlg.e (T.src g) : T.toDGA.A) *
        φ.toAlgebraHom (PathAlg.gen g : T.toDGA.A) =
        φ.toAlgebraHom ((PathAlg.e (T.src g) * PathAlg.gen g : PathAlg k T.toFreeGradedQuiver)) :=
      (map_mul φ.toAlgebraHom (PathAlg.e (T.src g) : T.toDGA.A) (PathAlg.gen g : T.toDGA.A)).symm
    exact hmul.trans (congrArg φ.toAlgebraHom
      (PathAlg.e_mul_of_mem_corner (PathAlg.ofPath_mem_corner (GPath.single g))))
  matGen_idem_right g _ _ := by
    have hmul : φ.toAlgebraHom (PathAlg.gen g : T.toDGA.A) *
        φ.toAlgebraHom (PathAlg.e (T.tgt g) : T.toDGA.A) =
        φ.toAlgebraHom ((PathAlg.gen g * PathAlg.e (T.tgt g) : PathAlg k T.toFreeGradedQuiver)) :=
      (map_mul φ.toAlgebraHom (PathAlg.gen g : T.toDGA.A) (PathAlg.e (T.tgt g) : T.toDGA.A)).symm
    exact hmul.trans (congrArg φ.toAlgebraHom
      (PathAlg.mul_e_of_mem_corner (PathAlg.ofPath_mem_corner (GPath.single g))))
  matGen_mem g _ _ := φ.map_grading (T.deg g) _ (PathAlg.gen_mem_grading g)
  matGen_d g _ _ := by
    let f : PathAlg k T.toFreeGradedQuiver →ₗ[k] B.A :=
      { toFun := fun x ↦ φ.toAlgebraHom x
        map_add' := fun a b ↦ map_add φ.toAlgebraHom a b
        map_smul' := fun c a ↦ map_smul φ.toAlgebraHom c a }
    have hd : B.d (φ.toAlgebraHom (PathAlg.gen g : T.toDGA.A)) = f (T.dGen g) :=
      (φ.map_d (PathAlg.gen g : T.toDGA.A)).symm.trans
        (congrArg f (PathAlg.gradedLeibnizExtend_gen T.dGen g T.dGen_corner))
    rw [hd]
    have hpath : ∀ {u v} (p : GPath T.toFreeGradedQuiver u v),
        evalMatrixPath (fun _ ↦ PUnit) (fun {v} _ ↦ ((T.vertexIdem v).map φ).val)
            (fun g _ _ ↦ φ.toAlgebraHom (PathAlg.gen g)) p PUnit.unit PUnit.unit =
          f (PathAlg.ofPath p) := by
      intro u v p
      induction p with
      | nil v => simp [f, evalMatrixPath, PathAlg.ofPath, FreeGradedQuiverDGA.vertexIdem, DGIdem.map, PathAlg.e, PathWord.nilWord]
      | cons g q ih =>
        simp only [evalMatrixPath, Finset.univ_unique, Finset.sum_singleton, ih]
        have hmul : f (PathAlg.gen g) * f (PathAlg.ofPath q) =
            f (PathAlg.gen g * PathAlg.ofPath q) :=
          (map_mul φ.toAlgebraHom (PathAlg.gen g : T.toDGA.A) (PathAlg.ofPath q : T.toDGA.A)).symm
        have hp : PathAlg.gen (k := k) g * PathAlg.ofPath q = PathAlg.ofPath (GPath.cons g q) := by
          simpa [PathAlg.gen, PathAlg.ofPath, PathWord.genWord, GPath.single, GPath.append] using
            (PathAlg.ofPath_mul_ofPath (k := k) (GPath.single g) q)
        exact hmul.trans (congrArg f hp)
    conv_lhs => rw [← PathAlg.sum_coeff_smul_ofWord (T.dGen g)]
    conv_rhs => rw [← PathAlg.sum_coeff_smul_ofWord (T.dGen g)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwt := T.dGen_corner g w (Finsupp.mem_support_iff.mp hw)
    rw [map_smul, map_smul]
    congr 1
    rcases w with ⟨u', v', p⟩
    obtain ⟨rfl, rfl⟩ := hwt
    exact (hpath p).symm.trans (by simp [evalMatrixAlg])

lemma ofHom_evalEntry_of_mem_corner (T : FreeGradedQuiverDGA k)
    {B : DifferentialGradedAlgebra.{u, u} k} (φ : T.toDGA.Hom B)
    {u v : T.V} {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.corner (k := k) u v) :
    (ofHom T φ).evalEntry u v PUnit.unit PUnit.unit x = φ.toAlgebraHom x := by
  let f : PathAlg k T.toFreeGradedQuiver →ₗ[k] B.A :=
    { toFun := fun a ↦ φ.toAlgebraHom a
      map_add' := fun a b ↦ map_add φ.toAlgebraHom a b
      map_smul' := fun c a ↦ map_smul φ.toAlgebraHom c a }
  change (ofHom T φ).evalEntry u v PUnit.unit PUnit.unit x = f x
  have hpath : ∀ {u' v'} (p : GPath T.toFreeGradedQuiver u' v'),
      evalMatrixPath (fun _ ↦ PUnit) (fun {v} _ ↦ ((T.vertexIdem v).map φ).val)
        (fun g _ _ ↦ φ.toAlgebraHom (PathAlg.gen g)) p PUnit.unit PUnit.unit =
      f (PathAlg.ofPath p) := by
    intro u' v' p
    induction p with
    | nil v =>
      simp [f, evalMatrixPath, FreeGradedQuiverDGA.vertexIdem, DGIdem.map, PathAlg.ofPath, PathAlg.e, PathWord.nilWord]
    | cons g q ih =>
      simp only [evalMatrixPath, Finset.univ_unique, Finset.sum_singleton, ih]
      have hmul : f (PathAlg.gen g) * f (PathAlg.ofPath q) =
          f (PathAlg.gen g * PathAlg.ofPath q) :=
        (map_mul φ.toAlgebraHom (PathAlg.gen g : T.toDGA.A) (PathAlg.ofPath q : T.toDGA.A)).symm
      have hp : PathAlg.gen (k := k) g * PathAlg.ofPath q = PathAlg.ofPath (GPath.cons g q) := by
        simpa [PathAlg.gen, PathAlg.ofPath, PathWord.genWord, GPath.single, GPath.append] using
          (PathAlg.ofPath_mul_ofPath (k := k) (GPath.single g) q)
      exact hmul.trans (congrArg f hp)
  conv_lhs => rw [← PathAlg.sum_coeff_smul_ofWord x]
  conv_rhs => rw [← PathAlg.sum_coeff_smul_ofWord x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwt := hx w (Finsupp.mem_support_iff.mp hw)
  rw [map_smul, map_smul]
  congr 1
  rcases w with ⟨u', v', p⟩
  obtain ⟨rfl, rfl⟩ := hwt
  exact (show (ofHom T φ).evalEntry u' v' PUnit.unit PUnit.unit (PathAlg.ofPath p) =
      evalMatrixPath (fun _ ↦ PUnit) (fun {v} _ ↦ ((T.vertexIdem v).map φ).val)
        (fun g _ _ ↦ φ.toAlgebraHom (PathAlg.gen g)) p PUnit.unit PUnit.unit by
      simp [evalEntry, evalMatrixAlg, PathAlg.ofPath]).trans (hpath p)

lemma ofHom_evalEntry_eq_corner (T : FreeGradedQuiverDGA k)
    {B : DifferentialGradedAlgebra.{u, u} k} (φ : T.toDGA.Hom B)
    (u v : T.V) (x : PathAlg k T.toFreeGradedQuiver) :
    (ofHom T φ).evalEntry u v PUnit.unit PUnit.unit x =
      φ.toAlgebraHom (PathAlg.e u * x * PathAlg.e v) := by
  let f : PathAlg k T.toFreeGradedQuiver →ₗ[k] B.A :=
    { toFun := fun a ↦ φ.toAlgebraHom a
      map_add' := fun a b ↦ map_add φ.toAlgebraHom a b
      map_smul' := fun c a ↦ map_smul φ.toAlgebraHom c a }
  change (ofHom T φ).evalEntry u v PUnit.unit PUnit.unit x = f (PathAlg.e u * x * PathAlg.e v)
  induction x using PathAlg.induction_word with
  | zero =>
    rw [map_zero, mul_zero, zero_mul, map_zero]
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, mul_add, add_mul, map_add]
  | smul c x hx =>
    rw [map_smul, hx, mul_smul_comm, smul_mul_assoc, map_smul]
  | ofWord w =>
    rcases w with ⟨u', v', p⟩
    by_cases hu : u' = u
    · subst hu
      by_cases hv : v' = v
      · subst hv
        have hmem : PathAlg.ofWord (k := k) ⟨u', v', p⟩ ∈ PathAlg.corner u' v' :=
          PathAlg.ofPath_mem_corner p
        rw [ofHom_evalEntry_of_mem_corner T φ hmem, PathAlg.e_mul_of_mem_corner hmem,
          PathAlg.mul_e_of_mem_corner hmem]
        rfl
      · have h0L : (ofHom T φ).evalEntry u' v PUnit.unit PUnit.unit (PathAlg.ofWord ⟨u', v', p⟩) = 0 := by
          change evalMatrixAlg (fun _ ↦ PUnit) (fun {v} _ ↦ ((T.vertexIdem v).map φ).val)
            (fun g _ _ ↦ φ.toAlgebraHom (PathAlg.gen g)) u' v PUnit.unit PUnit.unit
            (PathAlg.ofWord ⟨u', v', p⟩) = 0
          simp [evalMatrixAlg, hv]
        have h0R : PathAlg.e (k := k) u' * PathAlg.ofWord ⟨u', v', p⟩ * PathAlg.e v = 0 := by
          simp [PathAlg.e_mul_ofWord, PathAlg.ofWord_mul_e, hv]
        rw [h0L, h0R, map_zero]
    · have h0L : (ofHom T φ).evalEntry u v PUnit.unit PUnit.unit (PathAlg.ofWord ⟨u', v', p⟩) = 0 := by
        change evalMatrixAlg (fun _ ↦ PUnit) (fun {v} _ ↦ ((T.vertexIdem v).map φ).val)
          (fun g _ _ ↦ φ.toAlgebraHom (PathAlg.gen g)) u v PUnit.unit PUnit.unit
          (PathAlg.ofWord ⟨u', v', p⟩) = 0
        simp [evalMatrixAlg, hu]
      have h0R : PathAlg.e (k := k) u * PathAlg.ofWord ⟨u', v', p⟩ * PathAlg.e v = 0 := by
        simp [PathAlg.e_mul_ofWord, Ne.symm hu]
      rw [h0L, h0R, map_zero]

lemma ofHom_map (T : FreeGradedQuiverDGA k) {B C : DifferentialGradedAlgebra.{u, u} k}
    (φ : T.toDGA.Hom B) (ψ : B.Hom C) :
    (ofHom T φ).map ψ = ofHom T (dgaHomComp ψ φ) := rfl

end MatrixRep

/-- Index type for the two-layer cell complex `CellBimodule T R_L R_R`. -/
abbrev CellIdx (T : FreeGradedQuiverDGA k) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) : Type :=
  (Σ v : T.V, R_L.Idx v × R_R.Idx v) ⊕ (Σ g : T.G, R_L.Idx (T.src g) × R_R.Idx (T.tgt g))

/-- Component right dg `B_R`-modules of `CellBimodule T R_L R_R`. -/
def cellPiece (T : FreeGradedQuiverDGA k) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    CellIdx T R_L R_R → DifferentialGradedModule.{u, u, u} B_R
  | Sum.inl ⟨_, α, β⟩ => shiftedCornerMod (R_L.idem α) (R_R.idem β) 0
  | Sum.inr ⟨g, α, β⟩ => shiftedCornerMod (R_L.idem α) (R_R.idem β) (T.deg g - 1)

/-- Component left dg `B_L`-modules of `CellBimodule T R_L R_R`. -/
def cellLeftPiece (T : FreeGradedQuiverDGA k) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    CellIdx T R_L R_R → DifferentialGraded.LeftModule B_L
  | Sum.inl ⟨_, α, β⟩ => shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) 0
  | Sum.inr ⟨g, α, β⟩ => shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) (T.deg g - 1)

/-- Underlying carrier of `CellBimodule T R_L R_R`. -/
abbrev CellCarrier (T : FreeGradedQuiverDGA k) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) : Type u :=
  Π i : CellIdx T R_L R_R, (cellPiece T R_L R_R i).M

/-- Both vertex and arrow cells carry the same left action on a corner.
The shift on an arrow affects its grading and differential only. -/
@[instance_reducible]
def cellPieceLeftModule (T : FreeGradedQuiverDGA k) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    ∀ i, Module B_L.A (cellPiece T R_L R_R i).M
  | Sum.inl ⟨_, α, β⟩ => cornerLeftModule (R_L.idem α) (R_R.idem β)
  | Sum.inr ⟨_, α, β⟩ => cornerLeftModule (R_L.idem α) (R_R.idem β)

/-- Componentwise left action on the diagonal resolution. -/
def cellLeftSMul {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (a : B_L.A) (z : CellCarrier T R_L R_R) : CellCarrier T R_L R_R :=
  fun i ↦ @SMul.smul _ _ (cellPieceLeftModule T R_L R_R i).toSMul a (z i)

@[instance_reducible]
def cellCarrierLeftModule (T : FreeGradedQuiverDGA k) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) : Module B_L.A (CellCarrier T R_L R_R) :=
  letI := cellPieceLeftModule T R_L R_R
  Pi.module _ _ _

/-- Pure degree-`0`-cell element `a ⊗ b` at `(v, α, β)`. -/
def cell0 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A) :
    CellCarrier T R_L R_R :=
  Function.update (0 : CellCarrier T R_L R_R) (Sum.inl ⟨v, α, β⟩)
    (cornerTmul (R_L.idem α) (R_R.idem β) a b)

/-- Pure generator-cell element `a ⊗ δg ⊗ b` at `(g, α, β)`. -/
def cell1 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b : B_R.A) :
    CellCarrier T R_L R_R :=
  Function.update (0 : CellCarrier T R_L R_R) (Sum.inr ⟨g, α, β⟩)
    (cornerTmul (R_L.idem α) (R_R.idem β) a b)

@[simp] lemma cell0_apply_eq {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A) :
    cell0 (R_L := R_L) (R_R := R_R) v α β a b (Sum.inl ⟨v, α, β⟩) =
      cornerTmul (R_L.idem α) (R_R.idem β) a b :=
  Function.update_self _ _ _

lemma cell0_apply_ne {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A)
    {i : CellIdx T R_L R_R} (hi : i ≠ Sum.inl ⟨v, α, β⟩) :
    cell0 (R_L := R_L) (R_R := R_R) v α β a b i = 0 :=
  Function.update_of_ne hi _ _

@[simp] lemma cell0_apply_inr {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A)
    (x : Σ g : T.G, R_L.Idx (T.src g) × R_R.Idx (T.tgt g)) :
    cell0 (R_L := R_L) (R_R := R_R) v α β a b (Sum.inr x) = 0 :=
  cell0_apply_ne v α β a b (by simp)

@[simp] lemma cell1_apply_eq {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b : B_R.A) :
    cell1 (R_L := R_L) (R_R := R_R) g α β a b (Sum.inr ⟨g, α, β⟩) =
      cornerTmul (R_L.idem α) (R_R.idem β) a b :=
  Function.update_self _ _ _

lemma cell1_apply_ne {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b : B_R.A)
    {i : CellIdx T R_L R_R} (hi : i ≠ Sum.inr ⟨g, α, β⟩) :
    cell1 (R_L := R_L) (R_R := R_R) g α β a b i = 0 :=
  Function.update_of_ne hi _ _

@[simp] lemma cell1_apply_inl {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b : B_R.A)
    (x : Σ v : T.V, R_L.Idx v × R_R.Idx v) :
    cell1 (R_L := R_L) (R_R := R_R) g α β a b (Sum.inl x) = 0 :=
  cell1_apply_ne g α β a b (by simp)

def cornerPair {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (p : DGIdem B_L) (q : DGIdem B_R) :
    B_L.A →ₗ[k] B_R.A →ₗ[k] (cornerMod p q).M :=
  LinearMap.mk₂ k (cornerTmul p q)
    (fun a c b ↦ by
      apply Subtype.ext
      change bcTmul ((a + c) * p.val) _ = bcTmul (a * p.val) _ + bcTmul (c * p.val) _
      rw [add_mul, bcTmul_add_left])
    (fun c a b ↦ by
      apply Subtype.ext
      change bcTmul ((c • a) * p.val) _ = c • bcTmul (a * p.val) _
      rw [smul_mul_assoc, bcTmul_smul_left])
    (fun a b c ↦ by
      apply Subtype.ext
      change bcTmul _ (q.val * (b + c)) = bcTmul _ (q.val * b) + bcTmul _ (q.val * c)
      rw [mul_add, bcTmul_add_right])
    (fun c a b ↦ by
      apply Subtype.ext
      change bcTmul _ (q.val * (c • b)) = c • bcTmul _ (q.val * b)
      rw [mul_smul_comm, bcTmul_smul_right_k])

section
variable {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R)

def cell0Pair (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) :
    B_L.A →ₗ[k] B_R.A →ₗ[k] CellCarrier T R_L R_R :=
  (cornerPair (R_L.idem α) (R_R.idem β)).compr₂
    (LinearMap.single k (fun i ↦ (cellPiece T R_L R_R i).M) (.inl ⟨v, α, β⟩))

def cell1Pair (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) :
    B_L.A →ₗ[k] B_R.A →ₗ[k] CellCarrier T R_L R_R :=
  (cornerPair (R_L.idem α) (R_R.idem β)).compr₂
    (LinearMap.single k (fun i ↦ (cellPiece T R_L R_R i).M) (.inr ⟨g, α, β⟩))

lemma cell0Pair_apply (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A) :
    cell0Pair R_L R_R v α β a b = cell0 v α β a b := rfl

lemma cell1Pair_apply (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b : B_R.A) :
    cell1Pair R_L R_R g α β a b = cell1 g α β a b := rfl

variable {R_L R_R}

@[simp] lemma cell0_zero_left
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (b : B_R.A) :
    cell0 v α β 0 b = 0 :=
  map_zero ((cell0Pair R_L R_R v α β).flip b)

@[simp] lemma cell0_zero_right
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) :
    cell0 v α β a 0 = 0 :=
  map_zero (cell0Pair R_L R_R v α β a)

lemma cell0_add_left
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a₁ a₂ : B_L.A) (b : B_R.A) :
    cell0 v α β (a₁ + a₂) b =
      cell0 v α β a₁ b + cell0 v α β a₂ b :=
  map_add ((cell0Pair R_L R_R v α β).flip b) a₁ a₂

lemma cell0_add_right
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b₁ b₂ : B_R.A) :
    cell0 v α β a (b₁ + b₂) =
      cell0 v α β a b₁ + cell0 v α β a b₂ :=
  map_add (cell0Pair R_L R_R v α β a) b₁ b₂

lemma cell0_smul_left
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (c : k) (a : B_L.A) (b : B_R.A) :
    cell0 v α β (c • a) b = c • cell0 v α β a b :=
  map_smul ((cell0Pair R_L R_R v α β).flip b) c a

lemma cell0_smul_right
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (c : k) (b : B_R.A) :
    cell0 v α β a (c • b) = c • cell0 v α β a b :=
  map_smul (cell0Pair R_L R_R v α β a) c b

lemma cell0_sum_left
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (f : ι → B_L.A) (b : B_R.A) :
    cell0 v α β (∑ j ∈ s, f j) b =
      ∑ j ∈ s, cell0 v α β (f j) b :=
  map_sum ((cell0Pair R_L R_R v α β).flip b) f s

lemma cell0_sum_right
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (f : ι → B_R.A) :
    cell0 v α β a (∑ j ∈ s, f j) =
      ∑ j ∈ s, cell0 v α β a (f j) :=
  map_sum (cell0Pair R_L R_R v α β a) f s

lemma cell0_zsmul_left
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (n : ℤ) (a : B_L.A) (b : B_R.A) :
    cell0 v α β (n • a) b = n • cell0 v α β a b :=
  map_zsmul ((cell0Pair R_L R_R v α β).flip b) n a

lemma cell0_zsmul_right
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (n : ℤ) (b : B_R.A) :
    cell0 v α β a (n • b) = n • cell0 v α β a b :=
  map_zsmul (cell0Pair R_L R_R v α β a) n b

@[simp] lemma cell1_zero_left
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (b : B_R.A) :
    cell1 g α β 0 b = 0 :=
  map_zero ((cell1Pair R_L R_R g α β).flip b)

@[simp] lemma cell1_zero_right
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) :
    cell1 g α β a 0 = 0 :=
  map_zero (cell1Pair R_L R_R g α β a)

lemma cell1_add_left
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a₁ a₂ : B_L.A) (b : B_R.A) :
    cell1 g α β (a₁ + a₂) b =
      cell1 g α β a₁ b + cell1 g α β a₂ b :=
  map_add ((cell1Pair R_L R_R g α β).flip b) a₁ a₂

lemma cell1_add_right
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b₁ b₂ : B_R.A) :
    cell1 g α β a (b₁ + b₂) =
      cell1 g α β a b₁ + cell1 g α β a b₂ :=
  map_add (cell1Pair R_L R_R g α β a) b₁ b₂

lemma cell1_smul_left
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (c : k) (a : B_L.A) (b : B_R.A) :
    cell1 g α β (c • a) b = c • cell1 g α β a b :=
  map_smul ((cell1Pair R_L R_R g α β).flip b) c a

lemma cell1_smul_right
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (c : k) (b : B_R.A) :
    cell1 g α β a (c • b) = c • cell1 g α β a b :=
  map_smul (cell1Pair R_L R_R g α β a) c b

lemma cell1_sum_right
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (f : ι → B_R.A) :
    cell1 g α β a (∑ j ∈ s, f j) =
      ∑ j ∈ s, cell1 g α β a (f j) :=
  map_sum (cell1Pair R_L R_R g α β a) f s

end

@[simp] lemma cellLeftSMul_zero_right {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (a : B_L.A) :
    cellLeftSMul a (0 : CellCarrier T R_L R_R) = 0 :=
  (cellCarrierLeftModule T R_L R_R).smul_zero a

@[simp] lemma cellLeftSMul_zero_left {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (z : CellCarrier T R_L R_R) :
    cellLeftSMul (0 : B_L.A) z = 0 :=
  (cellCarrierLeftModule T R_L R_R).zero_smul z

lemma cellLeftSMul_add_left {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (a₁ a₂ : B_L.A) (z : CellCarrier T R_L R_R) :
    cellLeftSMul (a₁ + a₂) z = cellLeftSMul a₁ z + cellLeftSMul a₂ z :=
  (cellCarrierLeftModule T R_L R_R).add_smul a₁ a₂ z

@[simp] lemma cellPiece_zero_inl {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) :
    ((0 : (cellPiece T R_L R_R (Sum.inl ⟨v, α, β⟩)).M).1 :
      (DifferentialGraded.baseChangeModule B_L B_R).M) = 0 := rfl

@[simp] lemma cellPiece_zero_inr {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) :
    ((0 : (cellPiece T R_L R_R (Sum.inr ⟨g, α, β⟩)).M).1 :
      (DifferentialGraded.baseChangeModule B_L B_R).M) = 0 := rfl

@[simp] lemma cellPiece_add_inr {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g))
    (x y : (cellPiece T R_L R_R (Sum.inr ⟨g, α, β⟩)).M) :
    ((x + y).1 : (DifferentialGraded.baseChangeModule B_L B_R).M) = x.1 + y.1 := rfl

@[simp] lemma cellPiece_smul_inr {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g))
    (c : k) (x : (cellPiece T R_L R_R (Sum.inr ⟨g, α, β⟩)).M) :
    ((c • x).1 : (DifferentialGraded.baseChangeModule B_L B_R).M) = c • x.1 := rfl

@[simp] lemma cellPiece_add_inl {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v)
    (x y : (cellPiece T R_L R_R (Sum.inl ⟨v, α, β⟩)).M) :
    ((x + y).1 : (DifferentialGraded.baseChangeModule B_L B_R).M) = x.1 + y.1 := rfl

@[simp] lemma cellPiece_smul_inl {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v)
    (c : k) (x : (cellPiece T R_L R_R (Sum.inl ⟨v, α, β⟩)).M) :
    ((c • x).1 : (DifferentialGraded.baseChangeModule B_L B_R).M) = c • x.1 := rfl

section
variable {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
  {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}

lemma cell0_idem_left
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A) :
    cell0 (R_L := R_L) (R_R := R_R) v α β (a * (R_L.idem α).val) b = cell0 v α β a b := by
  unfold cell0
  congr 1
  apply Subtype.ext
  change bcTmul ((a * (R_L.idem α).val) * (R_L.idem α).val) _ = bcTmul (a * (R_L.idem α).val) _
  rw [mul_assoc, (R_L.idem α).idem]

lemma cell0_idem_right
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A) :
    cell0 (R_L := R_L) (R_R := R_R) v α β a ((R_R.idem β).val * b) = cell0 v α β a b := by
  unfold cell0
  congr 1
  apply Subtype.ext
  change bcTmul _ ((R_R.idem β).val * ((R_R.idem β).val * b)) = bcTmul _ ((R_R.idem β).val * b)
  rw [← mul_assoc, (R_R.idem β).idem]

lemma cell1_idem_left
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b : B_R.A) :
    cell1 (R_L := R_L) (R_R := R_R) g α β (a * (R_L.idem α).val) b = cell1 g α β a b := by
  unfold cell1
  congr 1
  apply Subtype.ext
  change bcTmul ((a * (R_L.idem α).val) * (R_L.idem α).val) _ = bcTmul (a * (R_L.idem α).val) _
  rw [mul_assoc, (R_L.idem α).idem]

lemma cell1_idem_right
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b : B_R.A) :
    cell1 (R_L := R_L) (R_R := R_R) g α β a ((R_R.idem β).val * b) = cell1 g α β a b := by
  unfold cell1
  congr 1
  apply Subtype.ext
  change bcTmul _ ((R_R.idem β).val * ((R_R.idem β).val * b)) = bcTmul _ ((R_R.idem β).val * b)
  rw [← mul_assoc, (R_R.idem β).idem]

end

lemma cellLeftSMul_neg {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (a : B_L.A) (z : CellCarrier T R_L R_R) :
    cellLeftSMul a (-z) = -cellLeftSMul a z := by
  let := cellCarrierLeftModule T R_L R_R
  exact smul_neg a z

lemma cellLeftSMul_sub {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (a : B_L.A) (z₁ z₂ : CellCarrier T R_L R_R) :
    cellLeftSMul a (z₁ - z₂) = cellLeftSMul a z₁ - cellLeftSMul a z₂ := by
  let := cellCarrierLeftModule T R_L R_R
  exact smul_sub a z₁ z₂

lemma cellLeftSMul_mul {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (a₁ a₂ : B_L.A) (z : CellCarrier T R_L R_R) :
    cellLeftSMul (a₁ * a₂) z = cellLeftSMul a₁ (cellLeftSMul a₂ z) :=
  (cellCarrierLeftModule T R_L R_R).mul_smul a₁ a₂ z

lemma cellLeftSMul_smul_left {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (c : k) (a : B_L.A) (z : CellCarrier T R_L R_R) :
    cellLeftSMul (c • a) z = c • cellLeftSMul a z := by
  funext i
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;>
    exact (cornerLeftModule_isScalarTower (R_L.idem α) (R_R.idem β)).smul_assoc c a _

lemma cellLeftSMul_smul_right {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (c : k) (a : B_L.A) (z : CellCarrier T R_L R_R) :
    cellLeftSMul a (c • z) = c • cellLeftSMul a z := by
  funext i
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;>
    exact Subtype.ext (map_smul (baseChangeLeftMul (B_R := B_R) a) c _)

lemma cellLeftSMul_zsmul_left {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (n : ℤ) (a : B_L.A) (z : CellCarrier T R_L R_R) :
    cellLeftSMul (n • a) z = n • cellLeftSMul a z := by
  rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k]
  exact cellLeftSMul_smul_left (n : k) a z

lemma cellLeftSMul_zsmul_right {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (n : ℤ) (a : B_L.A) (z : CellCarrier T R_L R_R) :
    cellLeftSMul a (n • z) = n • cellLeftSMul a z := by
  rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k]
  exact cellLeftSMul_smul_right (n : k) a z

lemma cellLeftSMul_sum_left {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → B_L.A) (z : CellCarrier T R_L R_R) :
    cellLeftSMul (∑ i ∈ s, f i) z = ∑ i ∈ s, cellLeftSMul (f i) z := by
  let := cellCarrierLeftModule T R_L R_R
  change (∑ i ∈ s, f i) • z = ∑ i ∈ s, f i • z
  exact Finset.sum_smul

lemma cellLeftSMul_cell0 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a' a : B_L.A) (b : B_R.A) :
    cellLeftSMul a' (cell0 (R_L := R_L) (R_R := R_R) v α β a b) = cell0 v α β (a' * a) b := by
  funext i
  by_cases h : i = Sum.inl ⟨v, α, β⟩
  · subst h
    rw [cell0_apply_eq]
    apply Subtype.ext
    change baseChangeLeftMul a' (cell0 (R_L := R_L) (R_R := R_R) v α β a b (Sum.inl ⟨v, α, β⟩)).1 =
      bcTmul ((a' * a) * (R_L.idem α).val) ((R_R.idem β).val * b)
    rw [cell0_apply_eq]
    change baseChangeLeftMul a' (bcTmul (a * (R_L.idem α).val) ((R_R.idem β).val * b)) = _
    rw [baseChangeLeftMul_tmul, mul_assoc]
  · rw [cell0_apply_ne _ _ _ _ _ h]
    simp only [cellLeftSMul, cell0_apply_ne _ _ _ _ _ h]
    exact (cellPieceLeftModule T R_L R_R i).smul_zero a'

lemma cellLeftSMul_cell1 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a' a : B_L.A) (b : B_R.A) :
    cellLeftSMul a' (cell1 (R_L := R_L) (R_R := R_R) g α β a b) = cell1 g α β (a' * a) b := by
  funext i
  by_cases h : i = Sum.inr ⟨g, α, β⟩
  · subst h
    rw [cell1_apply_eq]
    apply Subtype.ext
    change baseChangeLeftMul a' (cell1 (R_L := R_L) (R_R := R_R) g α β a b (Sum.inr ⟨g, α, β⟩)).1 =
      bcTmul ((a' * a) * (R_L.idem α).val) ((R_R.idem β).val * b)
    rw [cell1_apply_eq]
    change baseChangeLeftMul a' (bcTmul (a * (R_L.idem α).val) ((R_R.idem β).val * b)) = _
    rw [baseChangeLeftMul_tmul, mul_assoc]
  · rw [cell1_apply_ne _ _ _ _ _ h]
    simp only [cellLeftSMul, cell1_apply_ne _ _ _ _ _ h]
    exact (cellPieceLeftModule T R_L R_R i).smul_zero a'

lemma cellRightSMul_cell0 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b b' : B_R.A) :
    MulOpposite.op b' • cell0 (R_L := R_L) (R_R := R_R) v α β a b = cell0 v α β a (b * b') := by
  funext i
  by_cases h : i = Sum.inl ⟨v, α, β⟩
  · subst h
    rw [Pi.smul_apply, cell0_apply_eq, cell0_apply_eq]
    apply Subtype.ext
    change MulOpposite.op b' • bcTmul (a * (R_L.idem α).val) ((R_R.idem β).val * b) =
      bcTmul (a * (R_L.idem α).val) ((R_R.idem β).val * (b * b'))
    rw [bcTmul_smul_right, mul_assoc]
  · rw [Pi.smul_apply, cell0_apply_ne _ _ _ _ _ h, cell0_apply_ne _ _ _ _ _ h, smul_zero]

lemma cellRightSMul_cell1 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) (a : B_L.A) (b b' : B_R.A) :
    MulOpposite.op b' • cell1 (R_L := R_L) (R_R := R_R) g α β a b = cell1 g α β a (b * b') := by
  funext i
  by_cases h : i = Sum.inr ⟨g, α, β⟩
  · subst h
    rw [Pi.smul_apply, cell1_apply_eq, cell1_apply_eq]
    apply Subtype.ext
    change MulOpposite.op b' • bcTmul (a * (R_L.idem α).val) ((R_R.idem β).val * b) =
      bcTmul (a * (R_L.idem α).val) ((R_R.idem β).val * (b * b'))
    rw [bcTmul_smul_right, mul_assoc]
  · rw [Pi.smul_apply, cell1_apply_ne _ _ _ _ _ h, cell1_apply_ne _ _ _ _ _ h, smul_zero]

/-- Universal matrix derivation `δ(p; α, β)` on paths into `CellCarrier T R_L R_R`. -/
def cellDerivPath {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    ∀ {u v : T.V}, GPath T.toFreeGradedQuiver u v → R_L.Idx u → R_R.Idx v → CellCarrier T R_L R_R
  | _, _, .nil _, _, _ => 0
  | _, _, .cons g p, α, β =>
      (∑ γ : R_R.Idx (T.tgt g), cell1 g α γ (R_L.idem α).val (R_R.evalPath p γ β)) +
        ((T.deg g).negOnePow : ℤ) •
          (∑ γ : R_L.Idx (T.tgt g), cellLeftSMul (R_L.matGen g α γ) (cellDerivPath R_L R_R p γ β))

/-- Linear extension of `cellDerivPath` to `PathAlg k T.toFreeGradedQuiver`. -/
def cellDeriv {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R)
    (u v : T.V) (α : R_L.Idx u) (β : R_R.Idx v) :
    PathAlg k T.toFreeGradedQuiver →ₗ[k] CellCarrier T R_L R_R :=
  PathAlg.liftWord fun (w : PathWord T.toFreeGradedQuiver) ↦
    if hu : w.src = u then
      if hv : w.tgt = v then
        cellDerivPath R_L R_R (hu ▸ hv ▸ w.path) α β
      else 0
    else 0

lemma cellLeftSMul_add {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (a : B_L.A) (z₁ z₂ : CellCarrier T R_L R_R) :
    cellLeftSMul a (z₁ + z₂) = cellLeftSMul a z₁ + cellLeftSMul a z₂ :=
  (cellCarrierLeftModule T R_L R_R).smul_add a z₁ z₂

lemma cellLeftSMul_sum {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : B_L.A) (f : ι → CellCarrier T R_L R_R) :
    cellLeftSMul a (∑ i ∈ s, f i) = ∑ i ∈ s, cellLeftSMul a (f i) := by
  let := cellCarrierLeftModule T R_L R_R
  change a • (∑ i ∈ s, f i) = ∑ i ∈ s, a • f i
  exact Finset.smul_sum

lemma cellLeftSMul_comm_right {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    (a : B_L.A) (z : CellCarrier T R_L R_R) (b : B_R.A) :
    cellLeftSMul a (MulOpposite.op b • z) = MulOpposite.op b • cellLeftSMul a z := by
  have comm (w : (DifferentialGraded.baseChangeModule B_L B_R).M) :
      baseChangeLeftMul a (MulOpposite.op b • w) = MulOpposite.op b • baseChangeLeftMul a w :=
    baseChange_induction
      (fun x y ↦ by rw [bcTmul_smul_right, baseChangeLeftMul_tmul, baseChangeLeftMul_tmul, bcTmul_smul_right])
      (fun w₁ w₂ h₁ h₂ ↦ by rw [smul_add, map_add, h₁, h₂, map_add, smul_add]) w
  funext i
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> exact Subtype.ext (comm _)

lemma cellDerivPath_append {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) {u v w : T.V}
    (p : GPath T.toFreeGradedQuiver u v) (q : GPath T.toFreeGradedQuiver v w)
    (α : R_L.Idx u) (β : R_R.Idx w) :
    cellDerivPath R_L R_R (GPath.append p q) α β =
      (∑ γ : R_R.Idx v, MulOpposite.op (R_R.evalPath q γ β) • cellDerivPath R_L R_R p α γ) +
        (p.deg.negOnePow : ℤ) •
          (∑ γ : R_L.Idx v, cellLeftSMul (R_L.evalPath p α γ) (cellDerivPath R_L R_R q γ β)) := by
  induction p with
  | nil v =>
    simp only [GPath.nil_append, cellDerivPath, smul_zero, Finset.sum_const_zero, zero_add,
      GPath.deg, Int.negOnePow_zero, Units.val_one, one_smul, MatrixRep.evalPath_nil]
    have hterm : ∀ γ : R_L.Idx v,
        cellLeftSMul (if α = γ then (R_L.idem α).val else 0) (cellDerivPath R_L R_R q γ β) =
        if γ = α then cellLeftSMul (R_L.idem α).val (cellDerivPath R_L R_R q α β) else 0 := fun γ ↦ by
      by_cases h : γ = α
      · subst h; simp
      · simp [Ne.symm h, h]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hidem : ∀ {v' w'} (r : GPath T.toFreeGradedQuiver v' w') (α' : R_L.Idx v') (β' : R_R.Idx w'),
        cellLeftSMul (R_L.idem α').val (cellDerivPath R_L R_R r α' β') = cellDerivPath R_L R_R r α' β' := by
      intro v' w' r α' β'
      cases r with
      | nil _ => simp [cellDerivPath]
      | cons g' r' =>
        simp only [cellDerivPath, cellLeftSMul_add, cellLeftSMul_sum, cellLeftSMul_zsmul_right]
        congr 1
        · refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [cellLeftSMul_cell1, (R_L.idem α').idem]
        · congr 1
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [← cellLeftSMul_mul, R_L.matGen_idem_left]
    exact (hidem q α β).symm
  | @cons v' g p ih =>
    simp only [GPath.append, cellDerivPath, MatrixRep.evalPath_append, GPath.deg,
      MatrixRep.evalPath_cons]
    simp_rw [ih q]
    have h1 : (∑ γ : R_R.Idx (T.tgt g),
          cell1 g α γ (R_L.idem α).val (∑ δ : R_R.Idx v', R_R.evalPath p γ δ * R_R.evalPath q δ β)) =
        ∑ δ : R_R.Idx v', MulOpposite.op (R_R.evalPath q δ β) •
          (∑ γ : R_R.Idx (T.tgt g), cell1 g α γ (R_L.idem α).val (R_R.evalPath p γ δ)) := by
      have hlin : ∀ (γ : R_R.Idx (T.tgt g)),
          cell1 (R_L := R_L) (R_R := R_R) g α γ (R_L.idem α).val
            (∑ δ : R_R.Idx v', R_R.evalPath p γ δ * R_R.evalPath q δ β) =
          ∑ δ : R_R.Idx v', MulOpposite.op (R_R.evalPath q δ β) •
            cell1 g α γ (R_L.idem α).val (R_R.evalPath p γ δ) := fun γ ↦ by
        rw [cell1_sum_right]
        refine Finset.sum_congr rfl fun δ _ ↦ (cellRightSMul_cell1 g α γ _ _ _).symm
      simp_rw [hlin]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ ↦ (Finset.smul_sum).symm
    have h2 : (∑ γ : R_L.Idx (T.tgt g), cellLeftSMul (R_L.matGen g α γ)
          ((∑ δ : R_R.Idx v', MulOpposite.op (R_R.evalPath q δ β) • cellDerivPath R_L R_R p γ δ) +
            (p.deg.negOnePow : ℤ) • (∑ δ : R_L.Idx v', cellLeftSMul (R_L.evalPath p γ δ)
              (cellDerivPath R_L R_R q δ β)))) =
        (∑ δ : R_R.Idx v', MulOpposite.op (R_R.evalPath q δ β) •
          (∑ γ : R_L.Idx (T.tgt g), cellLeftSMul (R_L.matGen g α γ) (cellDerivPath R_L R_R p γ δ))) +
        (p.deg.negOnePow : ℤ) •
          (∑ δ : R_L.Idx v', cellLeftSMul (∑ γ : R_L.Idx (T.tgt g), R_L.matGen g α γ * R_L.evalPath p γ δ)
            (cellDerivPath R_L R_R q δ β)) := by
      simp_rw [cellLeftSMul_add, Finset.sum_add_distrib]
      congr 1
      · simp_rw [cellLeftSMul_sum, cellLeftSMul_comm_right]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun δ _ ↦ (Finset.smul_sum).symm
      · simp_rw [cellLeftSMul_zsmul_right, ← Finset.smul_sum, cellLeftSMul_sum, ← cellLeftSMul_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun δ _ ↦ (cellLeftSMul_sum_left _ _ _).symm
    rw [h1, h2, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hsmul_r : ∀ δ : R_R.Idx v',
        MulOpposite.op (R_R.evalPath q δ β) •
          ((∑ γ : R_R.Idx (T.tgt g), cell1 g α γ (R_L.idem α).val (R_R.evalPath p γ δ)) +
            ((T.deg g).negOnePow : ℤ) •
              ∑ γ : R_L.Idx (T.tgt g), cellLeftSMul (R_L.matGen g α γ) (cellDerivPath R_L R_R p γ δ)) =
        MulOpposite.op (R_R.evalPath q δ β) •
          (∑ γ : R_R.Idx (T.tgt g), cell1 g α γ (R_L.idem α).val (R_R.evalPath p γ δ)) +
        ((T.deg g).negOnePow : ℤ) • (MulOpposite.op (R_R.evalPath q δ β) •
          ∑ γ : R_L.Idx (T.tgt g), cellLeftSMul (R_L.matGen g α γ) (cellDerivPath R_L R_R p γ δ)) := fun δ ↦ by
      rw [smul_add, smul_comm (MulOpposite.op (R_R.evalPath q δ β)) ((T.deg g).negOnePow : ℤ)]
    simp_rw [hsmul_r, Finset.sum_add_distrib, ← Finset.smul_sum]
    abel

lemma cellDeriv_ofPath {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) {u v : T.V}
    (p : GPath T.toFreeGradedQuiver u v) (α : R_L.Idx u) (β : R_R.Idx v) :
    cellDeriv R_L R_R u v α β (PathAlg.ofPath p) = cellDerivPath R_L R_R p α β := by
  simp [cellDeriv, PathAlg.ofPath]

lemma cellDeriv_idem_left {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R)
    (u v : T.V) (α : R_L.Idx u) (β : R_R.Idx v) (x : PathAlg k T.toFreeGradedQuiver) :
    cellLeftSMul (R_L.idem α).val (cellDeriv R_L R_R u v α β x) =
      cellDeriv R_L R_R u v α β x := by
  have hpath : ∀ {u' v'} (p : GPath T.toFreeGradedQuiver u' v') (α' : R_L.Idx u') (β' : R_R.Idx v'),
      cellLeftSMul (R_L.idem α').val (cellDerivPath R_L R_R p α' β') =
        cellDerivPath R_L R_R p α' β' := by
    intro u' v' p
    induction p with
    | nil _ => intro α' β'; exact (cellCarrierLeftModule T R_L R_R).smul_zero _
    | cons g q _ =>
      intro α' β'
      simp only [cellDerivPath, cellLeftSMul_add, cellLeftSMul_sum, cellLeftSMul_zsmul_right]
      congr 1
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [cellLeftSMul_cell1, (R_L.idem α').idem]
      · congr 1
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [← cellLeftSMul_mul, R_L.matGen_idem_left]
  induction x using PathAlg.induction_word with
  | zero => rw [map_zero]; exact (cellCarrierLeftModule T R_L R_R).smul_zero _
  | add x₁ x₂ h₁ h₂ => rw [map_add, cellLeftSMul_add, h₁, h₂]
  | smul c x hx => rw [map_smul, cellLeftSMul_smul_right, hx]
  | ofWord w =>
    rcases w with ⟨u', v', p⟩
    simp only [cellDeriv, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · subst hu; subst hv; exact hpath p α β
    · exact (cellCarrierLeftModule T R_L R_R).smul_zero _
    · exact (cellCarrierLeftModule T R_L R_R).smul_zero _

lemma cellDeriv_idem_right {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R)
    (u v : T.V) (α : R_L.Idx u) (β : R_R.Idx v) (x : PathAlg k T.toFreeGradedQuiver) :
    MulOpposite.op (R_R.idem β).val • cellDeriv R_L R_R u v α β x =
      cellDeriv R_L R_R u v α β x := by
  have hpath : ∀ {u' v'} (p : GPath T.toFreeGradedQuiver u' v') (α' : R_L.Idx u') (β' : R_R.Idx v'),
      MulOpposite.op (R_R.idem β').val • cellDerivPath R_L R_R p α' β' =
        cellDerivPath R_L R_R p α' β' := by
    intro u' v' p
    induction p with
    | nil _ => intro α' β'; exact smul_zero _
    | cons g q ih =>
      intro α' β'
      rw [cellDerivPath, smul_add, Finset.smul_sum,
        smul_comm (MulOpposite.op (R_R.idem β').val) ((T.deg g).negOnePow : ℤ), Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [cellRightSMul_cell1, R_R.evalPath_idem_right]
      · congr 1
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [← cellLeftSMul_comm_right, ih γ β']
  induction x using PathAlg.induction_word with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, smul_add, h₁, h₂]
  | smul c x hx => rw [map_smul, smul_comm, hx]
  | ofWord w =>
    rcases w with ⟨u', v', p⟩
    simp only [cellDeriv, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · subst hu; subst hv; exact hpath p α β
    · exact smul_zero _
    · exact smul_zero _

lemma cellDeriv_gen {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R)
    (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) :
    cellDeriv R_L R_R (T.src g) (T.tgt g) α β (PathAlg.gen g) =
      cell1 g α β (R_L.idem α).val (R_R.idem β).val := by
  simp only [PathAlg.gen, PathWord.genWord, cellDeriv, PathAlg.liftWord_ofWord, ↓reduceDIte,
    GPath.single, cellDerivPath, MatrixRep.evalPath_nil, cellLeftSMul_zero_right,
    Finset.sum_const_zero, smul_zero, add_zero]
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ _ hne; simp [hne]
  · simp

lemma cellDeriv_mul {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (u z : T.V) (α : R_L.Idx u) (β : R_R.Idx z)
    {m : ℤ} {x y : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading (k := k) m) :
    cellDeriv R_L R_R u z α β (x * y) =
      (∑ w : T.V, ∑ γ : R_R.Idx w,
        MulOpposite.op (R_R.evalEntry w z γ β y) • cellDeriv R_L R_R u w α γ x) +
      (m.negOnePow : ℤ) • (∑ w : T.V, ∑ γ : R_L.Idx w,
        cellLeftSMul (R_L.evalEntry u w α γ x) (cellDeriv R_L R_R w z γ β y)) := by
  have hword : ∀ (w₁ : PathWord T.toFreeGradedQuiver), w₁.path.deg = m →
      cellDeriv R_L R_R u z α β (PathAlg.ofWord w₁ * y) =
        (∑ w : T.V, ∑ γ : R_R.Idx w,
          MulOpposite.op (R_R.evalEntry w z γ β y) • cellDeriv R_L R_R u w α γ (PathAlg.ofWord w₁)) +
        (m.negOnePow : ℤ) • (∑ w : T.V, ∑ γ : R_L.Idx w,
          cellLeftSMul (R_L.evalEntry u w α γ (PathAlg.ofWord w₁)) (cellDeriv R_L R_R w z γ β y)) := by
    intro w₁ hw₁
    induction y using PathAlg.induction_word with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      rw [mul_add, map_add, h₁, h₂]
      simp only [map_add, MulOpposite.op_add, add_smul, smul_add, cellLeftSMul_add,
        Finset.sum_add_distrib]
      abel
    | smul c y hy =>
      rw [mul_smul_comm, map_smul, hy, smul_add, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [map_smul, MulOpposite.op_smul, smul_assoc]
      · rw [smul_comm c (m.negOnePow : ℤ)]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [map_smul, cellLeftSMul_smul_right]
    | ofWord w₂ =>
      rw [PathAlg.ofWord_mul_ofWord]
      rcases w₁ with ⟨u₁, v₁, p₁⟩
      rcases w₂ with ⟨u₂, v₂, p₂⟩
      have hR1 : ∀ w : T.V, (∑ γ : R_R.Idx w,
            MulOpposite.op (R_R.evalEntry w z γ β (PathAlg.ofWord ⟨u₂, v₂, p₂⟩)) •
              cellDeriv R_L R_R u w α γ (PathAlg.ofWord ⟨u₁, v₁, p₁⟩)) =
          if hv : v₁ = w then if hu2 : u₂ = w then if hu1 : u₁ = u then if hv2 : v₂ = z then
            ∑ γ : R_R.Idx w, MulOpposite.op (R_R.evalPath (hu2 ▸ hv2 ▸ p₂) γ β) •
              cellDerivPath R_L R_R (hu1 ▸ hv ▸ p₁) α γ
          else 0 else 0 else 0 else 0 := fun w ↦ by
        simp only [MatrixRep.evalEntry_ofWord, cellDeriv, PathAlg.liftWord_ofWord]
        by_cases hv : v₁ = w <;> by_cases hu2 : u₂ = w <;>
          by_cases hu1 : u₁ = u <;> by_cases hv2 : v₂ = z <;> simp [hv, hu2, hu1, hv2]
      have hR2 : ∀ w : T.V, (∑ γ : R_L.Idx w,
            cellLeftSMul (R_L.evalEntry u w α γ (PathAlg.ofWord ⟨u₁, v₁, p₁⟩))
              (cellDeriv R_L R_R w z γ β (PathAlg.ofWord ⟨u₂, v₂, p₂⟩))) =
          if hv : v₁ = w then if hu2 : u₂ = w then if hu1 : u₁ = u then if hv2 : v₂ = z then
            ∑ γ : R_L.Idx w, cellLeftSMul (R_L.evalPath (hu1 ▸ hv ▸ p₁) α γ)
              (cellDerivPath R_L R_R (hu2 ▸ hv2 ▸ p₂) γ β)
          else 0 else 0 else 0 else 0 := fun w ↦ by
        simp only [MatrixRep.evalEntry_ofWord, cellDeriv, PathAlg.liftWord_ofWord]
        by_cases hv : v₁ = w <;> by_cases hu2 : u₂ = w <;>
          by_cases hu1 : u₁ = u <;> by_cases hv2 : v₂ = z <;> simp [hv, hu2, hu1, hv2]
      simp_rw [hR1, hR2]
      by_cases hmid : v₁ = u₂
      · subst hmid
        simp only [PathAlg.mulWord, PathWord.compOption, ↓reduceDIte, cellDeriv, PathAlg.liftWord_ofWord]
        have hs1 : (∑ w : T.V, if hv : v₁ = w then if hu2 : v₁ = w then if hu1 : u₁ = u then
              if hv2 : v₂ = z then ∑ γ : R_R.Idx w, MulOpposite.op (R_R.evalPath (hu2 ▸ hv2 ▸ p₂) γ β) •
                cellDerivPath R_L R_R (hu1 ▸ hv ▸ p₁) α γ else 0 else 0 else 0 else 0) =
            if hu1 : u₁ = u then if hv2 : v₂ = z then
              ∑ γ : R_R.Idx v₁, MulOpposite.op (R_R.evalPath (hv2 ▸ p₂) γ β) •
                cellDerivPath R_L R_R (hu1 ▸ p₁) α γ else 0 else 0 := by
          rw [Finset.sum_eq_single v₁]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : (∑ w : T.V, if hv : v₁ = w then if hu2 : v₁ = w then if hu1 : u₁ = u then
              if hv2 : v₂ = z then ∑ γ : R_L.Idx w, cellLeftSMul (R_L.evalPath (hu1 ▸ hv ▸ p₁) α γ)
                (cellDerivPath R_L R_R (hu2 ▸ hv2 ▸ p₂) γ β) else 0 else 0 else 0 else 0) =
            if hu1 : u₁ = u then if hv2 : v₂ = z then
              ∑ γ : R_L.Idx v₁, cellLeftSMul (R_L.evalPath (hu1 ▸ p₁) α γ)
                (cellDerivPath R_L R_R (hv2 ▸ p₂) γ β) else 0 else 0 := by
          rw [Finset.sum_eq_single v₁]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1, hs2]
        by_cases hu1 : u₁ = u <;> by_cases hv2 : v₂ = z
        · subst hu1; subst hv2; simp [← hw₁, cellDerivPath_append]
        · simp [hu1, hv2]
        · simp [hu1]
        · simp [hu1]
      · simp only [PathAlg.mulWord, PathWord.compOption, hmid, ↓reduceDIte, map_zero]
        have hz1 : (∑ w : T.V, if hv : v₁ = w then if hu2 : u₂ = w then if hu1 : u₁ = u then
              if hv2 : v₂ = z then ∑ γ : R_R.Idx w, MulOpposite.op (R_R.evalPath (hu2 ▸ hv2 ▸ p₂) γ β) •
                cellDerivPath R_L R_R (hu1 ▸ hv ▸ p₁) α γ else 0 else 0 else 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          by_cases hv : v₁ = w
          · subst hv; simp [Ne.symm hmid]
          · simp [hv]
        have hz2 : (∑ w : T.V, if hv : v₁ = w then if hu2 : u₂ = w then if hu1 : u₁ = u then
              if hv2 : v₂ = z then ∑ γ : R_L.Idx w, cellLeftSMul (R_L.evalPath (hu1 ▸ hv ▸ p₁) α γ)
                (cellDerivPath R_L R_R (hu2 ▸ hv2 ▸ p₂) γ β) else 0 else 0 else 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          by_cases hv : v₁ = w
          · subst hv; simp [Ne.symm hmid]
          · simp [hv]
        rw [hz1, hz2, smul_zero, add_zero]
  rw [← PathAlg.sum_coeff_smul_ofWord x, Finset.sum_mul, map_sum]
  have h1 : (∑ w₁ ∈ x.toFinsupp.support,
        cellDeriv R_L R_R u z α β ((x.coeff w₁ • PathAlg.ofWord w₁) * y)) =
      ∑ w₁ ∈ x.toFinsupp.support,
        ((∑ w : T.V, ∑ γ : R_R.Idx w,
            MulOpposite.op (R_R.evalEntry w z γ β y) •
              (x.coeff w₁ • cellDeriv R_L R_R u w α γ (PathAlg.ofWord w₁))) +
         (m.negOnePow : ℤ) • (∑ w : T.V, ∑ γ : R_L.Idx w,
            cellLeftSMul (x.coeff w₁ • R_L.evalEntry u w α γ (PathAlg.ofWord w₁))
              (cellDeriv R_L R_R w z γ β y))) := by
    refine Finset.sum_congr rfl fun w₁ hw₁ ↦ ?_
    rw [smul_mul_assoc, map_smul, hword w₁ (hx w₁ (Finsupp.mem_support_iff.mp hw₁)), smul_add,
      Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ (smul_comm _ _ _).symm
    · rw [smul_comm (x.coeff w₁) (m.negOnePow : ℤ), Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ (cellLeftSMul_smul_left _ _ _).symm
  rw [h1, Finset.sum_add_distrib, ← Finset.smul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w₁ _ ↦ by rw [map_smul]
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_sum, cellLeftSMul_sum_left]
    refine Finset.sum_congr rfl fun w₁ _ ↦ by rw [map_smul]

lemma cellDerivPath_mem {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) {u v : T.V}
    (p : GPath T.toFreeGradedQuiver u v) (α : R_L.Idx u) (β : R_R.Idx v) :
    (∀ i, cellDerivPath R_L R_R p α β i ∈ (cellPiece T R_L R_R i).grading (p.deg - 1)) ∧
    (∀ v' α' β', cellDerivPath R_L R_R p α β (Sum.inl ⟨v', α', β'⟩) = 0) ∧
    (∀ g' α' β', T.deg g' < p.deg → cellDerivPath R_L R_R p α β (Sum.inr ⟨g', α', β'⟩) = 0) := by
  induction p with
  | nil v =>
    exact ⟨fun i ↦ Submodule.zero_mem _, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  | cons g q ih =>
    have hdeg_g : T.deg g ≤ 0 := T.deg_nonpos g
    have hdeg_q : q.deg ≤ 0 := GPath.deg_nonpos q
    refine ⟨fun i ↦ ?_, fun v' α' β' ↦ ?_, fun g' α' β' hlt ↦ ?_⟩
    · simp only [cellDerivPath, GPath.deg, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun γ _ ↦ ?_) ?_
      · by_cases h : i = Sum.inr ⟨g, α, γ⟩
        · subst h
          rw [cell1_apply_eq]
          change (cornerTmul (R_L.idem α) (R_R.idem γ) (R_L.idem α).val (R_R.evalPath q γ β)).1 ∈
            (DifferentialGraded.baseChangeModule B_L B_R).grading ((T.deg g + q.deg - 1) - (T.deg g - 1))
          have hmem := cornerTmul_mem_grading (R_L.idem α) (R_R.idem γ)
            (R_L.idem α).mem_zero (R_R.evalPath_mem q γ β)
          have hrel : 0 + q.deg = (T.deg g + q.deg - 1) - (T.deg g - 1) := by omega
          rwa [hrel] at hmem
        · rw [cell1_apply_ne _ _ _ _ _ h]; exact Submodule.zero_mem _
      · rw [← Int.cast_smul_eq_zsmul k]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun γ _ ↦ ?_)
        rcases i with ⟨v', α', β'⟩ | ⟨g', α', β'⟩
        · have h0 := (ih γ β).2.1 v' α' β'
          have hzero : cellLeftSMul (R_L.matGen g α γ) (cellDerivPath R_L R_R q γ β)
              (Sum.inl ⟨v', α', β'⟩) = 0 := by
            simp only [cellLeftSMul, h0]
            exact (cornerLeftModule (R_L.idem α') (R_R.idem β')).smul_zero _
          rw [hzero]; exact Submodule.zero_mem _
        · have hmem := (shiftedCornerLeftMod (R_L.idem α') (R_R.idem β') (T.deg g' - 1)).smul_mem
            (T.deg g) (q.deg - 1) (R_L.matGen g α γ) _ (R_L.matGen_mem g α γ)
            ((ih γ β).1 (Sum.inr ⟨g', α', β'⟩))
          have hrel : T.deg g + (q.deg - 1) = T.deg g + q.deg - 1 := by omega
          rwa [hrel] at hmem
    · simp only [cellDerivPath, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, cell1_apply_inl,
        Finset.sum_const_zero, zero_add]
      have h2 : ∀ γ : R_L.Idx (T.tgt g),
          cellLeftSMul (R_L.matGen g α γ) (cellDerivPath R_L R_R q γ β) (Sum.inl ⟨v', α', β'⟩) = 0 := fun γ ↦ by
        simp only [cellLeftSMul, (ih γ β).2.1 v' α' β']
        exact (cornerLeftModule (R_L.idem α') (R_R.idem β')).smul_zero _
      simp [h2]
    · simp only [GPath.deg] at hlt
      simp only [cellDerivPath, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
      have hgne : g' ≠ g := fun h ↦ by subst h; omega
      have h1 : ∀ γ : R_R.Idx (T.tgt g),
          cell1 (R_L := R_L) (R_R := R_R) g α γ (R_L.idem α).val (R_R.evalPath q γ β)
            (Sum.inr ⟨g', α', β'⟩) = 0 := fun γ ↦
        cell1_apply_ne g α γ _ _ (fun h ↦ hgne (congrArg Sigma.fst (Sum.inr.inj h)))
      have h2 : ∀ γ : R_L.Idx (T.tgt g),
          cellLeftSMul (R_L.matGen g α γ) (cellDerivPath R_L R_R q γ β) (Sum.inr ⟨g', α', β'⟩) = 0 := fun γ ↦ by
        simp only [cellLeftSMul, (ih γ β).2.2 g' α' β' (by omega)]
        exact (cornerLeftModule (R_L.idem α') (R_R.idem β')).smul_zero _
      simp [h1, h2]

lemma cellDeriv_mem {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (u v : T.V) (α : R_L.Idx u) (β : R_R.Idx v)
    {n : ℤ} {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading (k := k) n) :
    (∀ i, cellDeriv R_L R_R u v α β x i ∈ (cellPiece T R_L R_R i).grading (n - 1)) ∧
    (∀ v' α' β', cellDeriv R_L R_R u v α β x (Sum.inl ⟨v', α', β'⟩) = 0) ∧
    (∀ g' α' β', T.deg g' < n → cellDeriv R_L R_R u v α β x (Sum.inr ⟨g', α', β'⟩) = 0) := by
  rw [← PathAlg.sum_coeff_smul_ofWord x, map_sum]
  refine ⟨fun i ↦ ?_, fun v' α' β' ↦ ?_, fun g' α' β' hlt ↦ ?_⟩
  · rw [Finset.sum_apply]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    rw [map_smul, Pi.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have hdeg : w.path.deg = n := hx w (Finsupp.mem_support_iff.mp hw)
    simp only [cellDeriv, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · subst hu; subst hv; simpa [hdeg] using (cellDerivPath_mem R_L R_R w.path α β).1 i
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [map_smul, Pi.smul_apply]
    simp only [cellDeriv, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · subst hu; subst hv; rw [(cellDerivPath_mem R_L R_R w.path α β).2.1, smul_zero]
    · simp
    · simp
  · rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hdeg : w.path.deg = n := hx w (Finsupp.mem_support_iff.mp hw)
    rw [map_smul, Pi.smul_apply]
    simp only [cellDeriv, PathAlg.liftWord_ofWord]
    split_ifs with hu hv
    · subst hu; subst hv
      rw [(cellDerivPath_mem R_L R_R w.path α β).2.2 g' α' β' (by omega), smul_zero]
    · simp
    · simp

/-- `k`-linear lift of a bilinear map `B_L.A →ₗ[k] B_R.A →ₗ[k] M` to `(baseChangeModule B_L B_R).M →ₗ[k] M`. -/
def bcLift {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {M : Type u} [AddCommGroup M] [Module k M]
    (f : B_L.A →ₗ[k] B_R.A →ₗ[k] M) :
    (DifferentialGraded.baseChangeModule B_L B_R).M →ₗ[k] M :=
  let raw : (B_L.grading ᵍ⊗[k] B_R.grading) →ₗ[k] M :=
    (TensorProduct.lift f).comp
      (GradedTensorProduct.of k B_L.grading B_R.grading).symm.toLinearMap
  { toFun := fun z ↦ raw z
    map_add' := fun z w ↦ map_add raw z w
    map_smul' := fun c z ↦ map_smul raw c z }

@[simp] lemma bcLift_tmul {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {M : Type u}
    [AddCommGroup M] [Module k M] (f : B_L.A →ₗ[k] B_R.A →ₗ[k] M) (a : B_L.A) (b : B_R.A) :
    bcLift f (bcTmul a b) = f a b := by
  change TensorProduct.lift f ((GradedTensorProduct.of k B_L.grading B_R.grading).symm
    ((GradedTensorProduct.of k B_L.grading B_R.grading) (a ⊗ₜ[k] b))) = f a b
  rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]

section CellLift

variable {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
  (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R)
  {M : Type u} [AddCommGroup M] [Module k M]
  (f₀ : ∀ v, R_L.Idx v → R_R.Idx v → B_L.A →ₗ[k] B_R.A →ₗ[k] M)
  (f₁ : ∀ g, R_L.Idx (T.src g) → R_R.Idx (T.tgt g) → B_L.A →ₗ[k] B_R.A →ₗ[k] M)

def cellLiftPiece : ∀ i : CellIdx T R_L R_R, (cellPiece T R_L R_R i).M →ₗ[k] M
  | .inl ⟨v, α, β⟩ => {
      toFun := fun x ↦ bcLift (f₀ v α β) x.1
      map_add' := fun x y ↦ map_add _ x.1 y.1
      map_smul' := fun c x ↦ map_smul _ c x.1 }
  | .inr ⟨g, α, β⟩ => {
      toFun := fun x ↦ bcLift (f₁ g α β) x.1
      map_add' := fun x y ↦ map_add _ x.1 y.1
      map_smul' := fun c x ↦ map_smul _ c x.1 }

/-- Define a linear map on the diagonal by giving its two families of
bilinear maps, one for vertices and one for arrows. -/
def cellLift : CellCarrier T R_L R_R →ₗ[k] M :=
  ∑ i, (cellLiftPiece R_L R_R f₀ f₁ i).comp (LinearMap.proj i)

private lemma cellLift_single (i : CellIdx T R_L R_R) (x : (cellPiece T R_L R_R i).M) :
    cellLift R_L R_R f₀ f₁ (Function.update 0 i x) = cellLiftPiece R_L R_R f₀ f₁ i x := by
  rw [cellLift, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Function.update_of_ne hj]
  · simp

lemma cellLift_cell0 (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v) (a : B_L.A) (b : B_R.A) :
    cellLift R_L R_R f₀ f₁ (cell0 v α β a b) =
      f₀ v α β (a * (R_L.idem α).val) ((R_R.idem β).val * b) := by
  refine (cellLift_single R_L R_R f₀ f₁ (.inl ⟨v, α, β⟩) (cornerTmul (R_L.idem α) (R_R.idem β) a b)).trans ?_
  exact bcLift_tmul (f₀ v α β) _ _

lemma cellLift_cell1 (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g))
    (a : B_L.A) (b : B_R.A) :
    cellLift R_L R_R f₀ f₁ (cell1 g α β a b) =
      f₁ g α β (a * (R_L.idem α).val) ((R_R.idem β).val * b) := by
  refine (cellLift_single R_L R_R f₀ f₁ (.inr ⟨g, α, β⟩) (cornerTmul (R_L.idem α) (R_R.idem β) a b)).trans ?_
  exact bcLift_tmul (f₁ g α β) _ _

/-- It suffices to check membership on homogeneous pure tensors in each
corner. The arrow cell for g is placed in degree deg(g) - 1. -/
lemma cellLift_mem (S : Submodule k M) (n : ℤ) (z : CellCarrier T R_L R_R)
    (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n)
    (h₀ : ∀ v α β, ∀ {i j : ℤ} {a : B_L.A} {b : B_R.A},
      a ∈ B_L.grading i → b ∈ B_R.grading j → i + j = n - 0 → f₀ v α β a b ∈ S)
    (h₁ : ∀ g α β, ∀ {i j : ℤ} {a : B_L.A} {b : B_R.A},
      a ∈ B_L.grading i → b ∈ B_R.grading j → i + j = n - (T.deg g - 1) → f₁ g α β a b ∈ S) :
    cellLift R_L R_R f₀ f₁ z ∈ S := by
  have h (f : B_L.A →ₗ[k] B_R.A →ₗ[k] M) (r : ℤ)
      (hf : ∀ {i j : ℤ} {a : B_L.A} {b : B_R.A},
        a ∈ B_L.grading i → b ∈ B_R.grading j → i + j = n - r → f a b ∈ S) :
      (DifferentialGraded.baseChangeModule B_L B_R).grading (n-r) ≤ S.comap (bcLift f) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, a, b, ha, hb, hij, rfl⟩
    change bcLift f (bcTmul a b) ∈ S
    rw [bcLift_tmul]
    exact hf ha hb hij
  rw [cellLift, LinearMap.sum_apply]
  refine S.sum_mem fun t _ ↦ ?_
  rcases t with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact h (f₀ v α β) 0 (h₀ v α β) (hz (.inl ⟨v, α, β⟩))
  · exact h (f₁ g α β) (T.deg g - 1) (h₁ g α β) (hz (.inr ⟨g, α, β⟩))

end CellLift

lemma cellLift_eq_zero_of_inl {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    {M : Type u} [AddCommGroup M] [Module k M]
    (f : ∀ v, R_L.Idx v → R_R.Idx v → B_L.A →ₗ[k] B_R.A →ₗ[k] M)
    (z : CellCarrier T R_L R_R) (hz : ∀ v α β, z (.inl ⟨v, α, β⟩) = 0) :
    cellLift R_L R_R f (fun _ _ _ ↦ 0) z = 0 := by
  rw [cellLift, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.proj_apply]
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · rw [hz, map_zero]
  · change bcLift (0 : B_L.A →ₗ[k] B_R.A →ₗ[k] M) (z (.inr ⟨g, α, β⟩)).1 = 0
    refine baseChange_induction (motive := fun t ↦ bcLift (0 : B_L.A →ₗ[k] B_R.A →ₗ[k] M) t = 0)
      (fun a b ↦ by simp)
      (fun x y hx hy ↦ by rw [map_add, hx, hy, zero_add]) _

/-- A map supported on vertex cells kills all translates of a path derivative. -/
lemma cellLift_zero_deriv {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R} {M : Type u} [AddCommGroup M] [Module k M]
    (f : ∀ v, R_L.Idx v → R_R.Idx v → B_L.A →ₗ[k] B_R.A →ₗ[k] M)
    (v w : T.V) (α : R_L.Idx v) (β : R_R.Idx w) (a : B_L.A) (b : B_R.A)
    {n : ℤ} {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading (k := k) n) :
    cellLift R_L R_R f (fun _ _ _ ↦ 0)
      (cellLeftSMul a (MulOpposite.op b • cellDeriv R_L R_R v w α β x)) = 0 := by
  apply cellLift_eq_zero_of_inl
  intro u γ δ
  have h0 := (cellDeriv_mem R_L R_R v w α β hx).2.1 u γ δ
  simp only [cellLeftSMul, Pi.smul_apply, h0, smul_zero]
  exact (cornerLeftModule (R_L.idem γ) (R_R.idem δ)).smul_zero _

private lemma corner_induction {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (p : DGIdem B_L) (q : DGIdem B_R) (P : (cornerMod p q).M → Prop)
    (hadd : ∀ x y, P x → P y → P (x + y)) (ht : ∀ a b, P (cornerTmul p q a b))
    (x : (cornerMod p q).M) : P x := by
  let proj : (DifferentialGraded.baseChangeModule B_L B_R).M →ₗ[k] (cornerMod p q).M :=
    { toFun := fun z ↦ ⟨(cornerIdem p q).toFun z,
        LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (cornerIdem_idem p q)) z⟩
      map_add' := fun z w ↦ Subtype.ext (map_add _ z w)
      map_smul' := fun c z ↦ Subtype.ext (map_smul _ c z) }
  have h : proj x.1 = x := Subtype.ext x.2
  rw [← h]
  refine baseChange_induction (fun a b ↦ ?_) (fun z w hz hw ↦ ?_) x.1
  · have he : proj (bcTmul a b) = cornerTmul p q a b := by
      apply Subtype.ext
      exact gradedTensorMap_tmul (LinearMap.mulRight k p.val) (LinearMap.mulLeft k q.val) a b
    rw [he]; exact ht a b
  · rw [map_add]; exact hadd _ _ hz hw

/-- Induction principle for `CellCarrier T R_L R_R` on pure generators `cell0` and `cell1`. -/
@[elab_as_elim]
lemma cellCarrier_induction {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R}
    {P : CellCarrier T R_L R_R → Prop}
    (z : CellCarrier T R_L R_R)
    (h0 : P 0) (hadd : ∀ z₁ z₂, P z₁ → P z₂ → P (z₁ + z₂))
    (hc0 : ∀ v α β a b, P (cell0 (R_L := R_L) (R_R := R_R) v α β a b))
    (hc1 : ∀ g α β a b, P (cell1 (R_L := R_L) (R_R := R_R) g α β a b)) : P z := by
  have h (i : CellIdx T R_L R_R) (x : (cellPiece T R_L R_R i).M) :
      P (Pi.single i x) := by
    have ha : ∀ x y, P (Pi.single i x) → P (Pi.single i y) → P (Pi.single i (x + y)) := by
      intros x y hx hy
      rw [Pi.single_add]
      exact hadd _ _ hx hy
    rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
    · exact corner_induction (R_L.idem α) (R_R.idem β) (fun t ↦ P (Pi.single (.inl ⟨v, α, β⟩) t))
        ha (hc0 v α β) x
    · exact corner_induction (R_L.idem α) (R_R.idem β) (fun t ↦ P (Pi.single (.inr ⟨g, α, β⟩) t))
        ha (hc1 g α β) x
  have he : (∑ i, Pi.single i (z i) : CellCarrier T R_L R_R) = z := by
    ext i : 1; simp [Finset.sum_apply]
  exact he ▸ Finset.sum_induction _ _ hadd h0 (fun i _ ↦ h i (z i))

/-- The bilinear map `(a, b) ↦ (-1)^{deg a} (a · z · b)` into `CellCarrier T R_L R_R`. -/
def cellSignedBilinear {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R} (z : CellCarrier T R_L R_R) :
    B_L.A →ₗ[k] B_R.A →ₗ[k] CellCarrier T R_L R_R :=
  LinearMap.mk₂ k
    (fun a b ↦ cellLeftSMul (dgaSignTwist B_L 1 0 a) (MulOpposite.op b • z))
    (fun a₁ a₂ b ↦ by rw [map_add, cellLeftSMul_add_left])
    (fun c a b ↦ by rw [map_smul, cellLeftSMul_smul_left])
    (fun a b₁ b₂ ↦ by rw [MulOpposite.op_add, add_smul, cellLeftSMul_add])
    (fun c a b ↦ by rw [MulOpposite.op_smul, smul_assoc, cellLeftSMul_smul_right])

section
variable {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
  (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R)

lemma cell0_mem (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v)
    {p q n : ℤ} {a : B_L.A} {b : B_R.A} (ha : a ∈ B_L.grading p) (hb : b ∈ B_R.grading q)
    (h : p + q = n - 0) (i : CellIdx T R_L R_R) :
    cell0 (R_L := R_L) (R_R := R_R) v α β a b i ∈ (cellPiece T R_L R_R i).grading n := by
  by_cases hi : i = Sum.inl ⟨v, α, β⟩
  · subst i
    rw [cell0_apply_eq]
    have e := cornerTmul_mem_grading (R_L.idem α) (R_R.idem β) ha hb
    rw [h] at e
    exact e
  · rw [cell0_apply_ne _ _ _ _ _ hi]; exact Submodule.zero_mem _

lemma cell1_mem (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g))
    {p q n : ℤ} {a : B_L.A} {b : B_R.A} (ha : a ∈ B_L.grading p) (hb : b ∈ B_R.grading q)
    (h : p + q = n - (T.deg g - 1)) (i : CellIdx T R_L R_R) :
    cell1 (R_L := R_L) (R_R := R_R) g α β a b i ∈ (cellPiece T R_L R_R i).grading n := by
  by_cases hi : i = Sum.inr ⟨g, α, β⟩
  · subst i
    rw [cell1_apply_eq]
    have e := cornerTmul_mem_grading (R_L.idem α) (R_R.idem β) ha hb
    rw [h] at e
    exact e
  · rw [cell1_apply_ne _ _ _ _ _ hi]; exact Submodule.zero_mem _

lemma cellLeftSMul_mem {r n : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r)
    (z : CellCarrier T R_L R_R) (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n)
    (i : CellIdx T R_L R_R) :
    cellLeftSMul a z i ∈ (cellPiece T R_L R_R i).grading (r + n) := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) 0).smul_mem r n a _ ha
      (hz (Sum.inl ⟨v, α, β⟩))
  · exact (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) (T.deg g - 1)).smul_mem r n a _ ha
      (hz (Sum.inr ⟨g, α, β⟩))

end

section
variable {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
  (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R)
  (f : ∀ g, R_L.Idx (T.src g) → R_R.Idx (T.tgt g) → CellCarrier T R_L R_R)

/-- Extend values on arrows by the graded bimodule rule in degree one.
Both off-diagonal parts of the differential are of this form. -/
def cellArrowLift : CellCarrier T R_L R_R →ₗ[k] CellCarrier T R_L R_R :=
  cellLift R_L R_R (fun _ _ _ ↦ 0) (fun g α β ↦ cellSignedBilinear (f g α β))

private lemma cellArrowLift_leftSMul {r : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r)
    (z : CellCarrier T R_L R_R) :
    cellArrowLift R_L R_R f (cellLeftSMul a z) =
      (r.negOnePow : ℤ) • cellLeftSMul a (cellArrowLift R_L R_R f z) := by
  unfold cellArrowLift
  induction z using cellCarrier_induction with
  | h0 => simp
  | hadd z w hz hw => rw [cellLeftSMul_add, map_add, hz, hw, map_add, cellLeftSMul_add, smul_add]
  | hc0 v α β x y => simp [cellLeftSMul_cell0, cellLift_cell0]
  | hc1 g α β x y =>
    induction x using DirectSum.Decomposition.inductionOn B_L.grading with
    | zero => simp
    | add x t hx ht => rw [cell1_add_left, cellLeftSMul_add, map_add, hx, ht, map_add, cellLeftSMul_add, smul_add]
    | @homogeneous s x =>
      have hx : x.1 * (R_L.idem α).val ∈ B_L.grading s := by
        simpa using SetLike.mul_mem_graded x.2 (R_L.idem α).mem_zero
      simp only [cellLeftSMul_cell1, cellLift_cell1, cellSignedBilinear, LinearMap.mk₂_apply, mul_assoc]
      rw [dgaSignTwist_of_mem 1 0 (r + s) (SetLike.mul_mem_graded ha hx),
        dgaSignTwist_of_mem 1 0 s hx, mul_one, mul_one, add_zero, add_zero, cellLeftSMul_zsmul_left,
        cellLeftSMul_zsmul_left, cellLeftSMul_mul, cellLeftSMul_zsmul_right, smul_smul,
        ← Units.val_mul, ← Int.negOnePow_add]

private lemma cellArrowLift_rightSMul (z : CellCarrier T R_L R_R) (b : B_R.A) :
    cellArrowLift R_L R_R f (MulOpposite.op b • z) =
      MulOpposite.op b • cellArrowLift R_L R_R f z := by
  unfold cellArrowLift
  induction z using cellCarrier_induction with
  | h0 => simp
  | hadd z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]
  | hc0 v α β x y => simp [cellRightSMul_cell0, cellLift_cell0]
  | hc1 g α β x y =>
    simp only [cellRightSMul_cell1, cellLift_cell1, cellSignedBilinear, LinearMap.mk₂_apply]
    rw [← mul_assoc, MulOpposite.op_mul, mul_smul, cellLeftSMul_comm_right]

private lemma cellArrowLift_mem (n : ℤ) (z : CellCarrier T R_L R_R)
    (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n) (i : CellIdx T R_L R_R)
    (hf : ∀ g α β j, f g α β j ∈ (cellPiece T R_L R_R j).grading (T.deg g)) :
    cellArrowLift R_L R_R f z i ∈ (cellPiece T R_L R_R i).grading (n + 1) := by
  let V := ((cellPiece T R_L R_R i).grading (n + 1)).comap
    (LinearMap.proj i : CellCarrier T R_L R_R →ₗ[k] _)
  change cellArrowLift R_L R_R f z ∈ V
  apply cellLift_mem _ _ _ _ _ _ _ hz
  · intros; exact V.zero_mem
  · intro g α β r s a b ha hb hrs
    have hrb (j) : (MulOpposite.op b • f g α β) j ∈ (cellPiece T R_L R_R j).grading (T.deg g + s) :=
      (cellPiece T R_L R_R j).smul_mem _ _ _ b (hf g α β j) hb
    have h := cellLeftSMul_mem R_L R_R (dgaSignTwist_mem 1 0 r ha) _ hrb i
    rw [show r + (T.deg g + s) = n + 1 by omega] at h
    exact h

end

/-- The cone map `φ` on `CellCarrier T R_L R_R` mapping `cell1 g α β a b` (with `deg a = p`) to
`(-1)^p (∑_{α'} cell0 (tgt g) α' β (a * R_L.matGen g α α') b - ∑_{β'} cell0 (src g) α β' a (R_R.matGen g β' β * b))`. -/
def cellPhi {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    CellCarrier T R_L R_R →ₗ[k] CellCarrier T R_L R_R :=
  cellArrowLift R_L R_R fun g α β ↦
      ((∑ α' : R_L.Idx (T.tgt g), cell0 (T.tgt g) α' β (R_L.matGen g α α') (R_R.idem β).val) -
       (∑ β' : R_R.Idx (T.src g), cell0 (T.src g) α β' (R_L.idem α).val (R_R.matGen g β' β)))

/-- The internal differential twist `d_twist` on `CellCarrier T R_L R_R` mapping `cell1 g α β a b`
(with `deg a = p`) to `- (-1)^p (a · cellDeriv (T.dGen g) · b)`. -/
def cellTwist {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    CellCarrier T R_L R_R →ₗ[k] CellCarrier T R_L R_R :=
  cellArrowLift R_L R_R fun g α β ↦ -cellDeriv R_L R_R (T.src g) (T.tgt g) α β (T.dGen g)

/-- The diagonal differential `d_diag` on `CellCarrier T R_L R_R`. -/
def cellDiagD {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    CellCarrier T R_L R_R →ₗ[k] CellCarrier T R_L R_R where
  toFun z i := (cellPiece T R_L R_R i).d (z i)
  map_add' z₁ z₂ := funext fun i ↦ map_add (cellPiece T R_L R_R i).d (z₁ i) (z₂ i)
  map_smul' c z := funext fun i ↦ map_smul (cellPiece T R_L R_R i).d c (z i)

/-- The total differential `d_tot = d_diag + d_twist + φ` on `CellCarrier T R_L R_R`. -/
def cellTotalD {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    CellCarrier T R_L R_R →ₗ[k] CellCarrier T R_L R_R :=
  cellDiagD R_L R_R + cellTwist R_L R_R + cellPhi R_L R_R

lemma cellPhi_cell0 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v)
    (a : B_L.A) (b : B_R.A) :
    cellPhi R_L R_R (cell0 v α β a b) = 0 := by
  simp [cellPhi, cellArrowLift, cellLift_cell0]

lemma cellTwist_cell0 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v)
    (a : B_L.A) (b : B_R.A) :
    cellTwist R_L R_R (cell0 v α β a b) = 0 := by
  simp [cellTwist, cellArrowLift, cellLift_cell0]

lemma cellPhi_cell1 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (g : T.G) (α : R_L.Idx (T.src g))
    (β : R_R.Idx (T.tgt g)) {r : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r) (b : B_R.A) :
    cellPhi R_L R_R (cell1 g α β a b) =
      (r.negOnePow : ℤ) •
        ((∑ α' : R_L.Idx (T.tgt g), cell0 (T.tgt g) α' β (a * R_L.matGen g α α') b) -
         (∑ β' : R_R.Idx (T.src g), cell0 (T.src g) α β' a (R_R.matGen g β' β * b))) := by
  rw [cellPhi, cellArrowLift, cellLift_cell1]
  simp only [cellSignedBilinear, LinearMap.mk₂_apply]
  have hap : a * (R_L.idem α).val ∈ B_L.grading r := by
    simpa using SetLike.mul_mem_graded ha (R_L.idem α).mem_zero
  rw [dgaSignTwist_of_mem 1 0 r hap, mul_one, add_zero, cellLeftSMul_zsmul_left,
    smul_sub, cellLeftSMul_sub, Finset.smul_sum, Finset.smul_sum,
    cellLeftSMul_sum, cellLeftSMul_sum]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun α' _ ↦ ?_
    rw [cellRightSMul_cell0, cellLeftSMul_cell0, mul_assoc, R_L.matGen_idem_left,
      ← mul_assoc, (R_R.idem β).idem, cell0_idem_right]
  · refine Finset.sum_congr rfl fun β' _ ↦ ?_
    rw [cellRightSMul_cell0, cellLeftSMul_cell0, mul_assoc, (R_L.idem α).idem,
      ← mul_assoc, R_R.matGen_idem_right, cell0_idem_left]

lemma cellTwist_cell1 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (g : T.G) (α : R_L.Idx (T.src g))
    (β : R_R.Idx (T.tgt g)) {r : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r) (b : B_R.A) :
    cellTwist R_L R_R (cell1 g α β a b) =
      - (r.negOnePow : ℤ) • cellLeftSMul (a * (R_L.idem α).val)
          (MulOpposite.op ((R_R.idem β).val * b) • cellDeriv R_L R_R (T.src g) (T.tgt g) α β (T.dGen g)) := by
  rw [cellTwist, cellArrowLift, cellLift_cell1]
  simp only [cellSignedBilinear, LinearMap.mk₂_apply]
  have hap : a * (R_L.idem α).val ∈ B_L.grading r := by
    simpa using SetLike.mul_mem_graded ha (R_L.idem α).mem_zero
  rw [dgaSignTwist_of_mem 1 0 r hap, mul_one, add_zero, cellLeftSMul_zsmul_left, smul_neg, cellLeftSMul_neg, neg_smul, smul_neg]

lemma cellPhi_leftSMul {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) {r : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r)
    (z : CellCarrier T R_L R_R) :
    cellPhi R_L R_R (cellLeftSMul a z) = (r.negOnePow : ℤ) • cellLeftSMul a (cellPhi R_L R_R z) := by
  unfold cellPhi
  exact cellArrowLift_leftSMul R_L R_R _ ha z

lemma cellTwist_leftSMul {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) {r : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r)
    (z : CellCarrier T R_L R_R) :
    cellTwist R_L R_R (cellLeftSMul a z) = (r.negOnePow : ℤ) • cellLeftSMul a (cellTwist R_L R_R z) := by
  unfold cellTwist
  exact cellArrowLift_leftSMul R_L R_R _ ha z

lemma cellPhi_rightSMul {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (z : CellCarrier T R_L R_R) (b : B_R.A) :
    cellPhi R_L R_R (MulOpposite.op b • z) = MulOpposite.op b • cellPhi R_L R_R z := by
  unfold cellPhi
  exact cellArrowLift_rightSMul R_L R_R _ z b

lemma cellTwist_rightSMul {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (z : CellCarrier T R_L R_R) (b : B_R.A) :
    cellTwist R_L R_R (MulOpposite.op b • z) = MulOpposite.op b • cellTwist R_L R_R z := by
  unfold cellTwist
  exact cellArrowLift_rightSMul R_L R_R _ z b

lemma cellPhi_cellDerivPath {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) {u v : T.V}
    (p : GPath T.toFreeGradedQuiver u v) (α : R_L.Idx u) (β : R_R.Idx v) :
    cellPhi R_L R_R (cellDerivPath R_L R_R p α β) =
      (∑ α' : R_L.Idx v, cell0 v α' β (R_L.evalPath p α α') (R_R.idem β).val) -
      (∑ β' : R_R.Idx u, cell0 u α β' (R_L.idem α).val (R_R.evalPath p β' β)) := by
  induction p with
  | nil v =>
    simp only [cellDerivPath, map_zero, MatrixRep.evalPath_nil]
    have h1 : ∀ α' : R_L.Idx v,
        cell0 (R_L := R_L) (R_R := R_R) v α' β (if α = α' then (R_L.idem α).val else 0) (R_R.idem β).val =
        if α' = α then cell0 v α β (R_L.idem α).val (R_R.idem β).val else 0 := fun α' ↦ by
      by_cases h : α' = α
      · subst h; simp
      · simp [Ne.symm h, h]
    have h2 : ∀ β' : R_R.Idx v,
        cell0 (R_L := R_L) (R_R := R_R) v α β' (R_L.idem α).val (if β' = β then (R_R.idem β').val else 0) =
        if β' = β then cell0 v α β (R_L.idem α).val (R_R.idem β).val else 0 := fun β' ↦ by
      by_cases h : β' = β
      · subst h; simp
      · simp [h]
    simp_rw [h1, h2]
    simp
  | cons g q ih =>
    simp only [cellDerivPath, map_add, map_sum, map_zsmul, MatrixRep.evalPath_cons]
    have h1 : ∀ γ : R_R.Idx (T.tgt g),
        cellPhi R_L R_R (cell1 g α γ (R_L.idem α).val (R_R.evalPath q γ β)) =
          (∑ α' : R_L.Idx (T.tgt g), cell0 (T.tgt g) α' γ (R_L.matGen g α α') (R_R.evalPath q γ β)) -
          (∑ β' : R_R.Idx (T.src g), cell0 (T.src g) α β' (R_L.idem α).val (R_R.matGen g β' γ * R_R.evalPath q γ β)) := fun γ ↦ by
      rw [cellPhi_cell1 R_L R_R g α γ (R_L.idem α).mem_zero (R_R.evalPath q γ β),
        Int.negOnePow_zero, Units.val_one, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [R_L.matGen_idem_left]
    have h2 : ∀ α' : R_L.Idx (T.tgt g),
        cellPhi R_L R_R (cellLeftSMul (R_L.matGen g α α') (cellDerivPath R_L R_R q α' β)) =
          ((T.deg g).negOnePow : ℤ) •
            ((∑ α'' : R_L.Idx _, cell0 _ α'' β (R_L.matGen g α α' * R_L.evalPath q α' α'') (R_R.idem β).val) -
             (∑ γ : R_R.Idx (T.tgt g), cell0 (T.tgt g) α' γ (R_L.matGen g α α') (R_R.evalPath q γ β))) := fun α' ↦ by
      rw [cellPhi_leftSMul R_L R_R (R_L.matGen_mem g α α'), ih α' β]
      congr 1
      rw [cellLeftSMul_sub, cellLeftSMul_sum, cellLeftSMul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun α'' _ ↦ cellLeftSMul_cell0 _ α'' β _ _ _
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [cellLeftSMul_cell0, R_L.matGen_idem_right]
    simp_rw [h1, h2, ← Finset.smul_sum, smul_smul]
    have hsq : ((T.deg g).negOnePow : ℤ) * ((T.deg g).negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self]; rfl
    rw [hsq, one_smul, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hmid : (∑ γ : R_R.Idx (T.tgt g), ∑ α' : R_L.Idx (T.tgt g),
          cell0 (T.tgt g) α' γ (R_L.matGen g α α') (R_R.evalPath q γ β)) =
        ∑ α' : R_L.Idx (T.tgt g), ∑ γ : R_R.Idx (T.tgt g),
          cell0 (T.tgt g) α' γ (R_L.matGen g α α') (R_R.evalPath q γ β) := Finset.sum_comm
    have hL : (∑ α' : R_L.Idx (T.tgt g), ∑ α'' : R_L.Idx _,
          cell0 _ α'' β (R_L.matGen g α α' * R_L.evalPath q α' α'') (R_R.idem β).val) =
        ∑ α'' : R_L.Idx _, cell0 _ α'' β (∑ α' : R_L.Idx (T.tgt g),
          R_L.matGen g α α' * R_L.evalPath q α' α'') (R_R.idem β).val := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α'' _ ↦ (cell0_sum_left _ _ α'' β _ _).symm
    have hR : (∑ γ : R_R.Idx (T.tgt g), ∑ β' : R_R.Idx (T.src g),
          cell0 (T.src g) α β' (R_L.idem α).val (R_R.matGen g β' γ * R_R.evalPath q γ β)) =
        ∑ β' : R_R.Idx (T.src g), cell0 (T.src g) α β' (R_L.idem α).val
          (∑ γ : R_R.Idx (T.tgt g), R_R.matGen g β' γ * R_R.evalPath q γ β) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β' _ ↦ (cell0_sum_right _ (T.src g) α β' _ _).symm
    rw [hmid, hL, hR]
    abel

lemma cellPhi_cellDeriv {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (u v : T.V) (α : R_L.Idx u) (β : R_R.Idx v)
    (x : PathAlg k T.toFreeGradedQuiver) :
    cellPhi R_L R_R (cellDeriv R_L R_R u v α β x) =
      (∑ α' : R_L.Idx v, cell0 v α' β (R_L.evalEntry u v α α' x) (R_R.idem β).val) -
      (∑ β' : R_R.Idx u, cell0 u α β' (R_L.idem α).val (R_R.evalEntry u v β' β x)) := by
  induction x using PathAlg.induction_word with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂]
    simp only [map_add, cell0_add_left, cell0_add_right, Finset.sum_add_distrib]
    abel
  | smul c x hx =>
    rw [map_smul, map_smul, hx, smul_sub, Finset.smul_sum, Finset.smul_sum]
    simp only [map_smul, cell0_smul_left, cell0_smul_right]
  | ofWord w =>
    rcases w with ⟨u', v', p⟩
    simp only [cellDeriv, PathAlg.liftWord_ofWord, MatrixRep.evalEntry_ofWord]
    by_cases hu : u' = u
    · subst hu
      by_cases hv : v' = v
      · subst hv
        simpa using cellPhi_cellDerivPath R_L R_R p α β
      · simp only [hv, ↓reduceDIte, map_zero, cell0_zero_left, cell0_zero_right,
          Finset.sum_const_zero, sub_self]
    · simp only [hu, ↓reduceDIte, map_zero, cell0_zero_left, cell0_zero_right,
        Finset.sum_const_zero, sub_self]

lemma cellDiagD_cell0 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (v : T.V) (α : R_L.Idx v) (β : R_R.Idx v)
    {r : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r) (b : B_R.A) :
    cellDiagD R_L R_R (cell0 v α β a b) =
      cell0 v α β (B_L.d a) b + (r.negOnePow : ℤ) • cell0 v α β a (B_R.d b) := by
  funext i
  by_cases h : i = Sum.inl ⟨v, α, β⟩
  · subst h
    dsimp only [cellDiagD, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.add_apply, Pi.smul_apply, cell0_apply_eq, cell0_apply_eq, cell0_apply_eq]
    apply Subtype.ext
    have hap : a * (R_L.idem α).val ∈ B_L.grading r := by
      simpa using SetLike.mul_mem_graded ha (R_L.idem α).mem_zero
    have hdap : B_L.d (a * (R_L.idem α).val) = B_L.d a * (R_L.idem α).val := by
      have := B_L.leibniz r 0 a (R_L.idem α).val ha (R_L.idem α).mem_zero
      rw [(R_L.idem α).d_eq_zero, mul_zero, smul_zero, add_zero] at this
      exact this
    have hdqb : B_R.d ((R_R.idem β).val * b) = (R_R.idem β).val * B_R.d b := by
      induction b using DirectSum.Decomposition.inductionOn B_R.grading with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ => rw [mul_add, map_add, map_add, mul_add, hb₁, hb₂]
      | @homogeneous s b =>
        have := B_R.leibniz 0 s (R_R.idem β).val b.1 (R_R.idem β).mem_zero b.2
        rw [(R_R.idem β).d_eq_zero, zero_mul, zero_add] at this
        simpa using this
    change baseChangeShiftedD B_L B_R 0 (bcTmul (a * (R_L.idem α).val) ((R_R.idem β).val * b)) = _
    rw [baseChangeShiftedD_tmul 0 ⟨a * (R_L.idem α).val, hap⟩ ((R_R.idem β).val * b),
      add_zero, hdap, hdqb]
    rfl
  · dsimp only [cellDiagD, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.add_apply, Pi.smul_apply, cell0_apply_ne _ _ _ _ _ h, cell0_apply_ne _ _ _ _ _ h,
      cell0_apply_ne _ _ _ _ _ h, map_zero, smul_zero, add_zero]

lemma cellDiagD_cell1 {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (g : T.G) (α : R_L.Idx (T.src g))
    (β : R_R.Idx (T.tgt g)) {r : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r) (b : B_R.A) :
    cellDiagD R_L R_R (cell1 g α β a b) =
      cell1 g α β (B_L.d a) b + ((r + (T.deg g - 1)).negOnePow : ℤ) • cell1 g α β a (B_R.d b) := by
  funext i
  by_cases h : i = Sum.inr ⟨g, α, β⟩
  · subst h
    dsimp only [cellDiagD, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.add_apply, Pi.smul_apply, cell1_apply_eq, cell1_apply_eq, cell1_apply_eq]
    apply Subtype.ext
    have hap : a * (R_L.idem α).val ∈ B_L.grading r := by
      simpa using SetLike.mul_mem_graded ha (R_L.idem α).mem_zero
    have hdap : B_L.d (a * (R_L.idem α).val) = B_L.d a * (R_L.idem α).val := by
      have := B_L.leibniz r 0 a (R_L.idem α).val ha (R_L.idem α).mem_zero
      rw [(R_L.idem α).d_eq_zero, mul_zero, smul_zero, add_zero] at this
      exact this
    have hdqb : B_R.d ((R_R.idem β).val * b) = (R_R.idem β).val * B_R.d b := by
      induction b using DirectSum.Decomposition.inductionOn B_R.grading with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ => rw [mul_add, map_add, map_add, mul_add, hb₁, hb₂]
      | @homogeneous s b =>
        have := B_R.leibniz 0 s (R_R.idem β).val b.1 (R_R.idem β).mem_zero b.2
        rw [(R_R.idem β).d_eq_zero, zero_mul, zero_add] at this
        simpa using this
    change baseChangeShiftedD B_L B_R (T.deg g - 1)
        (bcTmul (a * (R_L.idem α).val) ((R_R.idem β).val * b)) = _
    rw [baseChangeShiftedD_tmul (T.deg g - 1) ⟨a * (R_L.idem α).val, hap⟩ ((R_R.idem β).val * b),
      hdap, hdqb]
    rfl
  · dsimp only [cellDiagD, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.add_apply, Pi.smul_apply, cell1_apply_ne _ _ _ _ _ h, cell1_apply_ne _ _ _ _ _ h,
      cell1_apply_ne _ _ _ _ _ h, map_zero, smul_zero, add_zero]

lemma cellDiagD_leftLeibniz {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) {r n : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r)
    (z : CellCarrier T R_L R_R) (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n) :
    cellDiagD R_L R_R (cellLeftSMul a z) =
      cellLeftSMul (B_L.d a) z + (r.negOnePow : ℤ) • cellLeftSMul a (cellDiagD R_L R_R z) := by
  funext i
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) 0).leibniz r n a _ ha
      (hz (Sum.inl ⟨v, α, β⟩))
  · exact (shiftedCornerLeftMod (R_L.idem α) (R_R.idem β) (T.deg g - 1)).leibniz r n a _ ha
      (hz (Sum.inr ⟨g, α, β⟩))

lemma cellDiagD_rightLeibniz {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) {n s : ℤ} (z : CellCarrier T R_L R_R)
    (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n) {b : B_R.A} (hb : b ∈ B_R.grading s) :
    cellDiagD R_L R_R (MulOpposite.op b • z) =
      MulOpposite.op b • cellDiagD R_L R_R z + (n.negOnePow : ℤ) • (MulOpposite.op (B_R.d b) • z) := by
  funext i
  exact (cellPiece T R_L R_R i).leibniz n s (z i) b (hz i) hb

lemma cellIntD_cellDerivPath {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) {u v : T.V}
    (p : GPath T.toFreeGradedQuiver u v) (α : R_L.Idx u) (β : R_R.Idx v) :
    (cellDiagD R_L R_R + cellTwist R_L R_R) (cellDerivPath R_L R_R p α β) =
      - cellDeriv R_L R_R u v α β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath p)) := by
  induction p with
  | nil v =>
    simp [cellDerivPath, PathAlg.ofPath, PathAlg.dPath]
  | cons g q ih =>
    have hpath : PathAlg.ofPath (k := k) (GPath.cons g q) = PathAlg.gen g * PathAlg.ofPath q := by
      simpa [PathAlg.gen, PathAlg.ofPath, PathWord.genWord, GPath.single, GPath.append] using
        (PathAlg.ofPath_mul_ofPath (k := k) (GPath.single g) q).symm
    have hleib := PathAlg.gradedLeibnizExtend_leibniz T.dGen T.dGen_corner (T.deg g) q.deg
      (PathAlg.gen g) (PathAlg.ofPath q) (PathAlg.gen_mem_grading g) (PathAlg.ofPath_mem_grading q)
    rw [hpath, hleib, map_add, map_zsmul]
    have hdg : PathAlg.gradedLeibnizExtend T.dGen (PathAlg.gen g) = T.dGen g :=
      PathAlg.gradedLeibnizExtend_gen T.dGen g T.dGen_corner
    have hd_rhs1 : cellDeriv R_L R_R (T.src g) _ α β
        (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.gen g) * PathAlg.ofPath q) =
        (∑ γ : R_R.Idx (T.tgt g), MulOpposite.op (R_R.evalPath q γ β) •
            cellDeriv R_L R_R (T.src g) (T.tgt g) α γ (T.dGen g)) +
          (((T.deg g + 1).negOnePow : ℤ) • ∑ γ : R_L.Idx (T.tgt g),
            cellLeftSMul (B_L.d (R_L.matGen g α γ)) (cellDerivPath R_L R_R q γ β)) := by
      rw [hdg, cellDeriv_mul R_L R_R (T.src g) _ α β (T.dGen_deg g)]
      congr 1
      · rw [Finset.sum_eq_single (T.tgt g)]
        · refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [MatrixRep.evalEntry_ofPath]
        · intro w _ hw
          refine Finset.sum_eq_zero fun γ _ ↦ ?_
          have h0 : R_R.evalEntry w _ γ β (PathAlg.ofPath q) = 0 := by
            simp [PathAlg.ofPath, MatrixRep.evalEntry_ofWord, Ne.symm hw]
          rw [h0, MulOpposite.op_zero, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · congr 1
        rw [Finset.sum_eq_single (T.tgt g)]
        · refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [R_L.matGen_d g α γ, cellDeriv_ofPath]; rfl
        · intro w _ hw
          refine Finset.sum_eq_zero fun γ _ ↦ ?_
          have h0 : cellDeriv R_L R_R w _ γ β (PathAlg.ofPath q) = 0 := by
            simp [PathAlg.ofPath, cellDeriv, PathAlg.liftWord_ofWord, Ne.symm hw]
          rw [h0, cellLeftSMul_zero_right]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hd_rhs2 : cellDeriv R_L R_R (T.src g) _ α β
        (PathAlg.gen g * PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath q)) =
        (∑ γ : R_R.Idx (T.tgt g), MulOpposite.op (B_R.d (R_R.evalPath q γ β)) •
            cell1 g α γ (R_L.idem α).val (R_R.idem γ).val) +
          ((T.deg g).negOnePow : ℤ) • ∑ γ : R_L.Idx (T.tgt g),
            cellLeftSMul (R_L.matGen g α γ)
              (cellDeriv R_L R_R (T.tgt g) _ γ β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath q))) := by
      rw [cellDeriv_mul R_L R_R (T.src g) _ α β (PathAlg.gen_mem_grading g)]
      congr 1
      · rw [Finset.sum_eq_single (T.tgt g)]
        · refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [R_R.evalPath_d q γ β]
          congr 1
          exact cellDeriv_gen _ _ _ _ _
        · intro w _ hw
          refine Finset.sum_eq_zero fun γ _ ↦ ?_
          have h0 : cellDeriv R_L R_R (T.src g) w α γ (PathAlg.gen g) = 0 := by
            simp [PathAlg.gen, PathWord.genWord, cellDeriv, PathAlg.liftWord_ofWord, Ne.symm hw]
          rw [h0, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · congr 1
        rw [Finset.sum_eq_single (T.tgt g)]
        · refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [MatrixRep.evalEntry_gen]
        · intro w _ hw
          refine Finset.sum_eq_zero fun γ _ ↦ ?_
          have h0 : R_L.evalEntry (T.src g) w α γ (PathAlg.gen g) = 0 := by
            simp [PathAlg.gen, PathWord.genWord, MatrixRep.evalEntry_ofWord, Ne.symm hw]
          rw [h0, cellLeftSMul_zero_left]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hd_rhs1, hd_rhs2]
    change (cellDiagD R_L R_R + cellTwist R_L R_R)
      ((∑ γ : R_R.Idx (T.tgt g), cell1 g α γ (R_L.idem α).val (R_R.evalPath q γ β)) +
       ((T.deg g).negOnePow : ℤ) •
         (∑ γ : R_L.Idx (T.tgt g), cellLeftSMul (R_L.matGen g α γ) (cellDerivPath R_L R_R q γ β))) = _
    rw [map_add, map_sum, map_zsmul, map_sum]
    have hL1 : ∀ γ : R_R.Idx (T.tgt g),
        (cellDiagD R_L R_R + cellTwist R_L R_R) (cell1 g α γ (R_L.idem α).val (R_R.evalPath q γ β)) =
          ((T.deg g - 1).negOnePow : ℤ) • cell1 g α γ (R_L.idem α).val (B_R.d (R_R.evalPath q γ β)) -
          MulOpposite.op (R_R.evalPath q γ β) • cellDeriv R_L R_R (T.src g) (T.tgt g) α γ (T.dGen g) := fun γ ↦ by
      rw [LinearMap.add_apply, cellDiagD_cell1 R_L R_R g α γ (R_L.idem α).mem_zero,
        cellTwist_cell1 R_L R_R g α γ (R_L.idem α).mem_zero, (R_L.idem α).d_eq_zero,
        (R_L.idem α).idem, R_R.evalPath_idem_left, Int.negOnePow_zero, Units.val_one, neg_one_smul,
        zero_add, cell1_zero_left, zero_add]
      have hidem_deriv : cellLeftSMul (R_L.idem α).val
          (MulOpposite.op (R_R.evalPath q γ β) • cellDeriv R_L R_R (T.src g) (T.tgt g) α γ (T.dGen g)) =
          MulOpposite.op (R_R.evalPath q γ β) • cellDeriv R_L R_R (T.src g) (T.tgt g) α γ (T.dGen g) := by
        rw [cellLeftSMul_comm_right]
        congr 1
        have hstep : ∀ (x : PathAlg k T.toFreeGradedQuiver),
            cellLeftSMul (R_L.idem α).val (cellDeriv R_L R_R (T.src g) (T.tgt g) α γ x) =
              cellDeriv R_L R_R (T.src g) (T.tgt g) α γ x := fun x ↦ by
          induction x using PathAlg.induction_word with
          | zero => simp
          | add x₁ x₂ h₁ h₂ => rw [map_add, cellLeftSMul_add, h₁, h₂]
          | smul c x hx => rw [map_smul, cellLeftSMul_smul_right, hx]
          | ofWord w =>
            rcases w with ⟨u', v', r⟩
            simp only [cellDeriv, PathAlg.liftWord_ofWord]
            split_ifs with hu hv
            · subst hu; subst hv
              have hidem_p : ∀ {u'' v''} (p₀ : GPath T.toFreeGradedQuiver u'' v'')
                  (α₀ : R_L.Idx u'') (β₀ : R_R.Idx v''),
                  cellLeftSMul (R_L.idem α₀).val (cellDerivPath R_L R_R p₀ α₀ β₀) =
                    cellDerivPath R_L R_R p₀ α₀ β₀ := fun p₀ α₀ β₀ ↦ by
                cases p₀ with
                | nil _ => simp [cellDerivPath]
                | cons g' r' =>
                  simp only [cellDerivPath, cellLeftSMul_add, cellLeftSMul_sum, cellLeftSMul_zsmul_right]
                  congr 1
                  · refine Finset.sum_congr rfl fun δ _ ↦ ?_
                    rw [cellLeftSMul_cell1, (R_L.idem α₀).idem]
                  · congr 1
                    refine Finset.sum_congr rfl fun δ _ ↦ ?_
                    rw [← cellLeftSMul_mul, R_L.matGen_idem_left]
              exact hidem_p r α γ
            · simp
            · simp
        exact hstep (T.dGen g)
      rw [hidem_deriv, ← sub_eq_add_neg]
    have hL2 : ∀ γ : R_L.Idx (T.tgt g),
        (cellDiagD R_L R_R + cellTwist R_L R_R)
            (cellLeftSMul (R_L.matGen g α γ) (cellDerivPath R_L R_R q γ β)) =
          cellLeftSMul (B_L.d (R_L.matGen g α γ)) (cellDerivPath R_L R_R q γ β) -
          ((T.deg g).negOnePow : ℤ) •
            cellLeftSMul (R_L.matGen g α γ)
              (cellDeriv R_L R_R (T.tgt g) _ γ β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath q))) := fun γ ↦ by
      rw [LinearMap.add_apply,
        cellDiagD_leftLeibniz R_L R_R (R_L.matGen_mem g α γ) _ (cellDerivPath_mem R_L R_R q γ β).1,
        cellTwist_leftSMul R_L R_R (R_L.matGen_mem g α γ), add_assoc, ← smul_add,
        ← cellLeftSMul_add]
      have := ih γ β
      rw [LinearMap.add_apply] at this
      rw [this, cellLeftSMul_neg, smul_neg, sub_eq_add_neg]
    simp_rw [hL1, hL2, Finset.sum_sub_distrib, smul_sub, ← Finset.smul_sum, smul_smul]
    have hsq : ((T.deg g).negOnePow : ℤ) * ((T.deg g).negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self]; rfl
    have hsign1 : ((T.deg g - 1).negOnePow : ℤ) = - ((T.deg g).negOnePow : ℤ) := by
      have hrel : T.deg g = (T.deg g - 1) + 1 := by omega
      conv_rhs => rw [hrel, Int.negOnePow_succ, Units.val_neg]
      omega
    have hsign2 : ((T.deg g + 1).negOnePow : ℤ) = - ((T.deg g).negOnePow : ℤ) := by
      rw [Int.negOnePow_succ, Units.val_neg]
    have hcell_eq : ∀ γ : R_R.Idx (T.tgt g),
        MulOpposite.op (B_R.d (R_R.evalPath q γ β)) • cell1 (R_L := R_L) (R_R := R_R) g α γ
          (R_L.idem α).val (R_R.idem γ).val =
        cell1 g α γ (R_L.idem α).val (B_R.d (R_R.evalPath q γ β)) := fun γ ↦ by
      rw [cellRightSMul_cell1]
      congr 1
      have hdq : B_R.d ((R_R.idem γ).val * R_R.evalPath q γ β) =
          (R_R.idem γ).val * B_R.d (R_R.evalPath q γ β) := by
        have := B_R.leibniz 0 q.deg (R_R.idem γ).val (R_R.evalPath q γ β)
          (R_R.idem γ).mem_zero (R_R.evalPath_mem q γ β)
        rw [(R_R.idem γ).d_eq_zero, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul] at this
        exact this
      rw [← hdq, R_R.evalPath_idem_left]
    simp_rw [hcell_eq]
    rw [hsq, one_smul, hsign1, hsign2, smul_add, smul_smul, hsq, one_smul,
      neg_smul, neg_smul, neg_add, neg_add, neg_add, neg_neg]
    abel

lemma cellIntD_cellDeriv {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (u v : T.V) (α : R_L.Idx u) (β : R_R.Idx v)
    (x : PathAlg k T.toFreeGradedQuiver) :
    (cellDiagD R_L R_R + cellTwist R_L R_R) (cellDeriv R_L R_R u v α β x) =
      - cellDeriv R_L R_R u v α β (PathAlg.gradedLeibnizExtend T.dGen x) := by
  induction x using PathAlg.induction_word with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂, neg_add]
  | smul c x hx => simp only [map_smul, hx, smul_neg]
  | ofWord w =>
    rcases w with ⟨u', v', p⟩
    change (cellDiagD R_L R_R + cellTwist R_L R_R)
      (cellDeriv R_L R_R u v α β (PathAlg.ofPath p)) =
      - cellDeriv R_L R_R u v α β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath p))
    by_cases hu : u' = u
    · subst hu
      by_cases hv : v' = v
      · subst hv
        rw [cellDeriv_ofPath, cellIntD_cellDerivPath]
      · have h0L : cellDeriv R_L R_R u' v α β (PathAlg.ofPath p) = 0 := by
          simp [PathAlg.ofPath, cellDeriv, PathAlg.liftWord_ofWord, hv]
        have hmem : PathAlg.dPath T.dGen p ∈ PathAlg.corner (k := k) u' v' :=
          PathAlg.dPath_mem_corner T.dGen T.dGen_corner p
        have h0R : cellDeriv R_L R_R u' v α β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath p)) = 0 := by
          rw [PathAlg.gradedLeibnizExtend_ofPath, ← PathAlg.sum_coeff_smul_ofWord (PathAlg.dPath T.dGen p),
            map_sum]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hwt := hmem w (Finsupp.mem_support_iff.mp hw)
          simp [cellDeriv, PathAlg.liftWord_ofWord, hwt.1, hwt.2, hv]
        rw [h0L, map_zero, h0R, neg_zero]
    · have h0L : cellDeriv R_L R_R u v α β (PathAlg.ofPath p) = 0 := by
        simp [PathAlg.ofPath, cellDeriv, PathAlg.liftWord_ofWord, hu]
      have hmem : PathAlg.dPath T.dGen p ∈ PathAlg.corner (k := k) u' v' :=
        PathAlg.dPath_mem_corner T.dGen T.dGen_corner p
      have h0R : cellDeriv R_L R_R u v α β (PathAlg.gradedLeibnizExtend T.dGen (PathAlg.ofPath p)) = 0 := by
        rw [PathAlg.gradedLeibnizExtend_ofPath, ← PathAlg.sum_coeff_smul_ofWord (PathAlg.dPath T.dGen p),
          map_sum]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hwt := hmem w (Finsupp.mem_support_iff.mp hw)
        simp [cellDeriv, PathAlg.liftWord_ofWord, hwt.1, hu]
      rw [h0L, map_zero, h0R, neg_zero]

lemma cellTotalD_mem {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (n : ℤ) (z : CellCarrier T R_L R_R)
    (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n) (i : CellIdx T R_L R_R) :
    cellTotalD R_L R_R z i ∈ (cellPiece T R_L R_R i).grading (n + 1) := by
  have hphi_mem : cellPhi R_L R_R z i ∈ (cellPiece T R_L R_R i).grading (n + 1) := by
    unfold cellPhi
    apply cellArrowLift_mem _ _ _ _ _ hz
    intro g α β j
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun α' _ ↦ ?_) (Submodule.sum_mem _ fun β' _ ↦ ?_)
    · exact cell0_mem R_L R_R _ _ _ (R_L.matGen_mem g α α') (R_R.idem β).mem_zero (by omega) j
    · exact cell0_mem R_L R_R _ _ _ (R_L.idem α).mem_zero (R_R.matGen_mem g β' β) (by omega) j
  have htw_mem : cellTwist R_L R_R z i ∈ (cellPiece T R_L R_R i).grading (n + 1) := by
    unfold cellTwist
    apply cellArrowLift_mem _ _ _ _ _ hz
    intro g α β j
    rw [Pi.neg_apply]
    apply Submodule.neg_mem
    simpa using (cellDeriv_mem R_L R_R (T.src g) (T.tgt g) α β (T.dGen_deg g)).1 j
  exact Submodule.add_mem _ (Submodule.add_mem _ ((cellPiece T R_L R_R i).d_mem n (z i) (hz i)) htw_mem) hphi_mem

lemma cellTotalD_rightLeibniz {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (n s : ℤ) (z : CellCarrier T R_L R_R) (b : B_R.A)
    (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n) (hb : b ∈ B_R.grading s) :
    cellTotalD R_L R_R (MulOpposite.op b • z) =
      MulOpposite.op b • cellTotalD R_L R_R z + (n.negOnePow : ℤ) • (MulOpposite.op (B_R.d b) • z) := by
  simp only [cellTotalD, LinearMap.add_apply, cellDiagD_rightLeibniz R_L R_R z hz hb,
    cellTwist_rightSMul, cellPhi_rightSMul, smul_add]
  abel

section
variable {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R)

lemma cellTotalD_leftLeibniz {r n : ℤ} {a : B_L.A} (ha : a ∈ B_L.grading r)
    (z : CellCarrier T R_L R_R) (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n) :
    cellTotalD R_L R_R (cellLeftSMul a z) =
      cellLeftSMul (B_L.d a) z + (r.negOnePow : ℤ) • cellLeftSMul a (cellTotalD R_L R_R z) := by
  simp only [cellTotalD, LinearMap.add_apply, cellDiagD_leftLeibniz R_L R_R ha z hz,
    cellTwist_leftSMul R_L R_R ha z, cellPhi_leftSMul R_L R_R ha z]
  rw [cellLeftSMul_add, cellLeftSMul_add, smul_add, smul_add]
  abel

local notation "D" => cellTotalD R_L R_R

/-- The square is bilinear over both coefficient algebras. -/
private lemma cellTotalD_sq_coeff {n : ℤ} (z : CellCarrier T R_L R_R)
    (hz : ∀ i, z i ∈ (cellPiece T R_L R_R i).grading n) (h : D (D z) = 0) (a : B_L.A) (b : B_R.A) :
    D (D (cellLeftSMul a (MulOpposite.op b • z))) = 0 := by
  induction b using DirectSum.Decomposition.inductionOn B_R.grading with
  | zero => simp
  | add b c hb hc => rw [MulOpposite.op_add, add_smul, cellLeftSMul_add, map_add, map_add, hb, hc, add_zero]
  | @homogeneous s b =>
    have hd : D (D (MulOpposite.op b.1 • z)) = 0 := by
      have hbb : B_R.d (B_R.d b.1) = 0 := LinearMap.congr_fun B_R.d_comp_d _
      rw [cellTotalD_rightLeibniz R_L R_R n s z _ hz b.2, map_add, map_zsmul,
        cellTotalD_rightLeibniz R_L R_R (n + 1) s _ _ (cellTotalD_mem R_L R_R n z hz) b.2,
        cellTotalD_rightLeibniz R_L R_R n (s + 1) z _ hz (B_R.d_mem s _ b.2), h, hbb,
        Int.negOnePow_succ, Units.val_neg]
      simp
    have hm (i) : (MulOpposite.op b.1 • z) i ∈ (cellPiece T R_L R_R i).grading (n + s) :=
      (cellPiece T R_L R_R i).smul_mem n s _ _ (hz i) b.2
    induction a using DirectSum.Decomposition.inductionOn B_L.grading with
    | zero => simp
    | add a c ha hc => rw [cellLeftSMul_add_left, map_add, map_add, ha, hc, add_zero]
    | @homogeneous r a =>
      have haa : B_L.d (B_L.d a.1) = 0 := LinearMap.congr_fun B_L.d_comp_d _
      rw [cellTotalD_leftLeibniz R_L R_R a.2 _ hm, map_add, map_zsmul,
        cellTotalD_leftLeibniz R_L R_R (B_L.d_mem r _ a.2) _ hm,
        cellTotalD_leftLeibniz R_L R_R a.2 _ (cellTotalD_mem R_L R_R (n + s) _ hm),
        hd, haa, Int.negOnePow_succ, Units.val_neg]
      simp

/-- On the universal derivative of a generator the two boundary terms
cancel because matrix evaluation commutes with the differential. -/
private lemma cellTotalD_sq_gen (g : T.G) (α : R_L.Idx (T.src g)) (β : R_R.Idx (T.tgt g)) :
    D (D (cell1 g α β (R_L.idem α).val (R_R.idem β).val)) = 0 := by
  have dder (x : PathAlg k T.toFreeGradedQuiver) :
      D (cellDeriv R_L R_R (T.src g) (T.tgt g) α β x) =
        - cellDeriv R_L R_R (T.src g) (T.tgt g) α β (PathAlg.gradedLeibnizExtend T.dGen x) +
        cellPhi R_L R_R (cellDeriv R_L R_R (T.src g) (T.tgt g) α β x) :=
    congrArg (· + _) (cellIntD_cellDeriv R_L R_R (T.src g) (T.tgt g) α β x)
  rw [← cellDeriv_gen, dder, PathAlg.gradedLeibnizExtend_gen T.dGen g T.dGen_corner,
    map_add, map_neg, dder, T.d_dGen, map_zero, neg_zero, zero_add,
    cellPhi_cellDeriv, cellPhi_cellDeriv, map_sub, map_sum, map_sum]
  simp only [MatrixRep.evalEntry_gen, cellTotalD, LinearMap.add_apply, cellTwist_cell0,
    cellPhi_cell0, add_zero]
  have hL (γ : R_L.Idx (T.tgt g)) :
      cellDiagD R_L R_R (cell0 (T.tgt g) γ β (R_L.matGen g α γ) (R_R.idem β).val) =
        cell0 (T.tgt g) γ β (R_L.evalEntry _ _ α γ (T.dGen g)) (R_R.idem β).val := by
    rw [cellDiagD_cell0 R_L R_R _ _ _ (R_L.matGen_mem g α γ), (R_R.idem β).d_eq_zero,
      cell0_zero_right, smul_zero, add_zero, R_L.matGen_d]
    rfl
  have hR (γ : R_R.Idx (T.src g)) :
      cellDiagD R_L R_R (cell0 (T.src g) α γ (R_L.idem α).val (R_R.matGen g γ β)) =
        cell0 (T.src g) α γ (R_L.idem α).val (R_R.evalEntry _ _ γ β (T.dGen g)) := by
    rw [cellDiagD_cell0 R_L R_R _ _ _ (R_L.idem α).mem_zero, (R_L.idem α).d_eq_zero,
      cell0_zero_left, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, R_R.matGen_d]
    rfl
  simp only [hL, hR, neg_add_cancel]

lemma cellTotalD_sq : D ∘ₗ D = 0 := by
  apply LinearMap.ext
  intro z
  change D (D z) = 0
  induction z using cellCarrier_induction with
  | h0 => simp
  | hadd z w hz hw => rw [map_add, map_add, hz, hw, add_zero]
  | hc0 v α β a b =>
    let z := cell0 (R_L := R_L) (R_R := R_R) v α β (R_L.idem α).val (R_R.idem β).val
    have hz (i) : z i ∈ (cellPiece T R_L R_R i).grading 0 :=
      cell0_mem R_L R_R v α β (R_L.idem α).mem_zero (R_R.idem β).mem_zero (by omega) i
    have hd : D z = 0 := by
      simp [z, cellTotalD, cellDiagD_cell0 R_L R_R v α β (R_L.idem α).mem_zero,
        cellTwist_cell0, cellPhi_cell0, (R_L.idem α).d_eq_zero, (R_R.idem β).d_eq_zero]
    simpa only [z, cellRightSMul_cell0, cellLeftSMul_cell0, cell0_idem_left, cell0_idem_right] using
      cellTotalD_sq_coeff R_L R_R z hz (by rw [hd, map_zero]) a b
  | hc1 g α β a b =>
    have hz := (cellDeriv_mem R_L R_R (T.src g) (T.tgt g) α β (PathAlg.gen_mem_grading g)).1
    rw [cellDeriv_gen] at hz
    simpa only [cellRightSMul_cell1, cellLeftSMul_cell1, cell1_idem_left, cell1_idem_right] using
      cellTotalD_sq_coeff R_L R_R _ hz (cellTotalD_sq_gen R_L R_R g α β) a b

end

/-- The right dg `B_R`-module underlying `CellBimodule T R_L R_R`. -/
def cellRightModule (T : FreeGradedQuiverDGA k) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) : DifferentialGradedModule.{u, u, u} B_R :=
  twistedFinitePi (cellPiece T R_L R_R) (cellTotalD R_L R_R)
    (cellTotalD_sq R_L R_R) (cellTotalD_mem R_L R_R) (cellTotalD_rightLeibniz R_L R_R)

/-- Left dg `B_L`-module underlying `CellBimodule T R_L R_R`. -/
def cellLeftModule {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) : DifferentialGraded.LeftModule B_L where
  M := CellCarrier T R_L R_R
  addCommGroup := inferInstance
  module := inferInstance
  amodule := cellCarrierLeftModule T R_L R_R
  isScalarTower := @IsScalarTower.mk k B_L.A (CellCarrier T R_L R_R) _
    (cellCarrierLeftModule T R_L R_R).toSMul _
    cellLeftSMul_smul_left
  grading := (cellRightModule T R_L R_R).grading
  decomposition := (cellRightModule T R_L R_R).decomposition
  smul_mem := fun _ _ _ z ha hz ↦ cellLeftSMul_mem R_L R_R ha z hz
  d := cellTotalD R_L R_R
  d_mem := cellTotalD_mem R_L R_R
  d_comp_d := cellTotalD_sq R_L R_R
  leibniz := fun _ _ _ z ha hz ↦ cellTotalD_leftLeibniz R_L R_R ha z hz

/-- The `(B_L, B_R)`-bimodule `CellBimodule T R_L R_R`. -/
def CellBimodule (T : FreeGradedQuiverDGA k) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) : DifferentialGraded.Bimodule B_L B_R :=
  mkBimoduleOfLeftModule (cellRightModule T R_L R_R)
    (cellLeftModule R_L R_R).amodule (cellLeftModule R_L R_R).isScalarTower
    (cellLeftModule R_L R_R).smul_mem (cellLeftModule R_L R_R).leibniz
    (fun a z b ↦ cellLeftSMul_comm_right a z b)

/-- The parameterized diagonal bimodule `DiagBimodule T φ_L φ_R`. -/
abbrev DiagBimodule (T : FreeGradedQuiverDGA k) {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (φ_L : T.toDGA.Hom B_L) (φ_R : T.toDGA.Hom B_R) : DifferentialGraded.Bimodule B_L B_R :=
  CellBimodule T (MatrixRep.ofHom T φ_L) (MatrixRep.ofHom T φ_R)

/-- The explicit finite cell resolution `DiagRes T` of the diagonal `(T, T)`-bimodule `T`. -/
abbrev DiagRes (T : FreeGradedQuiverDGA k) : DifferentialGraded.Bimodule T.toDGA T.toDGA :=
  DiagBimodule T (DifferentialGradedAlgebra.idHom T.toDGA) (DifferentialGradedAlgebra.idHom T.toDGA)

/-- The reduced diagonal `(H⁰(T), H⁰(T))`-bimodule `Δ_T = A₀ ⊗_T^L A₀`. -/
abbrev reducedDiag (T : FreeGradedQuiverDGA k) :
    DifferentialGraded.Bimodule
      (DifferentialGradedAlgebra.degreeZero k (H0Alg T.toDGA (isConnective_freeQuiver T)))
      (DifferentialGradedAlgebra.degreeZero k (H0Alg T.toDGA (isConnective_freeQuiver T))) :=
  DiagBimodule T (H0Alg.quotHom T.toDGA (isConnective_freeQuiver T))
    (H0Alg.quotHom T.toDGA (isConnective_freeQuiver T))

/-- When `B_L` and `B_R` are connective, `cellRightModule T R_L R_R` is concentrated in degrees `≤ 0`,
hence exact at every degree `> 0`. -/
lemma cellRightModule_exactAt_pos {T : FreeGradedQuiverDGA k}
    {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (hL : IsConnective B_L) (hR : IsConnective B_R)
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (n : ℤ) (hn : 0 < n) :
    (cellRightModule T R_L R_R).toCochainComplex.ExactAt n := by
  refine exactAt_of_grading_eq_zero _ n fun z hz ↦ funext fun i ↦ ?_
  have hbc : ∀ {m : ℤ}, 0 < m → ∀ w : (DifferentialGraded.baseChangeModule B_L B_R).M,
      w ∈ (DifferentialGraded.baseChangeModule B_L B_R).grading m → w = 0 := fun {m} hm w hw ↦ by
    have hsub : (DifferentialGraded.baseChangeModule B_L B_R).grading m ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨r, s, a, b, ha, hb, hrs, rfl⟩
      show bcTmul a b = 0
      by_cases hr : 0 < r
      · rw [hL.eq_zero_of_pos hr ha, bcTmul_zero_left]
      · rw [hR.eq_zero_of_pos (by omega) hb, bcTmul_zero_right]
    exact hsub hw
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact Subtype.ext (hbc (by omega) (z (Sum.inl ⟨v, α, β⟩)).1 (hz (Sum.inl ⟨v, α, β⟩)))
  · have hdeg := T.deg_nonpos g
    exact Subtype.ext (hbc (by omega) (z (Sum.inr ⟨g, α, β⟩)).1 (hz (Sum.inr ⟨g, α, β⟩)))

/-- Triangular rank on `CellIdx`: vertices have rank `0`, generators `g` have rank `1 + (-T.deg g).toNat`. -/
def cellRank {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    {R_L : MatrixRep T B_L} {R_R : MatrixRep T B_R} : CellIdx T R_L R_R → ℕ
  | Sum.inl _ => 0
  | Sum.inr ⟨g, _, _⟩ => 1 + (-T.deg g).toNat

/-- The total differential of `CellBimodule` is triangular with respect to `cellRank`, with the
piece differentials on the diagonal. -/
lemma cellTotalD_triangular {T : FreeGradedQuiverDGA k} {B_L B_R : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) :
    (∀ (i j : CellIdx T R_L R_R) (y : (cellPiece T R_L R_R i).M), cellRank i < cellRank j →
      cellTotalD R_L R_R (Pi.single i y) j = 0) ∧
    (∀ (i j : CellIdx T R_L R_R) (y : (cellPiece T R_L R_R i).M), cellRank i = cellRank j → i ≠ j →
      cellTotalD R_L R_R (Pi.single i y) j = 0) ∧
    (∀ (i : CellIdx T R_L R_R) (y : (cellPiece T R_L R_R i).M),
      cellTotalD R_L R_R (Pi.single i y) i = (cellPiece T R_L R_R i).d y) := by
  -- The off-diagonal terms strictly lower rank. One calculation gives
  -- all three entries of the triangularity criterion.
  have h (i j : CellIdx T R_L R_R) (y : (cellPiece T R_L R_R i).M) (hij : cellRank i ≤ cellRank j) :
      cellTotalD R_L R_R (Pi.single i y) j = cellDiagD R_L R_R (Pi.single i y) j := by
    let P (t : (cellPiece T R_L R_R i).M) :=
      cellTotalD R_L R_R (Pi.single i t) j = cellDiagD R_L R_R (Pi.single i t) j
    have ha : ∀ x y, P x → P y → P (x + y) := by
      unfold P; intro x y hx hy
      rw [Pi.single_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]
    rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
    · refine corner_induction (R_L.idem α) (R_R.idem β) P ha ?_ y
      intro a b
      change cellTotalD R_L R_R (cell0 v α β a b) j = cellDiagD R_L R_R (cell0 v α β a b) j
      simp only [cellTotalD, LinearMap.add_apply, cellPhi_cell0, cellTwist_cell0, add_zero]
    · rcases j with ⟨v', α', β'⟩ | ⟨g', α', β'⟩
      · simp [cellRank] at hij
      have hlt : T.deg g' < T.deg g + 1 := by
        simp only [cellRank] at hij
        have := T.deg_nonpos g'
        omega
      have hd := (cellDeriv_mem R_L R_R (T.src g) (T.tgt g) α β (T.dGen_deg g)).2.2 g' α' β' hlt
      refine corner_induction (R_L.idem α) (R_R.idem β) P ha ?_ y
      intro a b
      change cellTotalD R_L R_R (cell1 g α β a b) (.inr ⟨g', α', β'⟩) =
        cellDiagD R_L R_R (cell1 g α β a b) (.inr ⟨g', α', β'⟩)
      induction a using DirectSum.Decomposition.inductionOn B_L.grading with
      | zero => simp
      | add a c h₁ h₂ => rw [cell1_add_left, map_add, map_add, Pi.add_apply, Pi.add_apply, h₁, h₂]
      | @homogeneous r a =>
        simp only [cellTotalD, LinearMap.add_apply, cellPhi_cell1 R_L R_R g α β a.2,
          cellTwist_cell1 R_L R_R g α β a.2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          Finset.sum_apply, cell0_apply_inr, Finset.sum_const_zero, sub_self, smul_zero,
          cellLeftSMul, hd, add_zero]
        apply add_eq_left.mpr
        refine (congrArg (fun t ↦ (-(r.negOnePow : ℤ)) • t) ?_).trans (smul_zero _)
        exact (cornerLeftModule (R_L.idem α') (R_R.idem β')).smul_zero _
  refine ⟨fun i j y hij ↦ ?_, fun i j y hij hne ↦ ?_, fun i y ↦ ?_⟩
  · rw [h i j y hij.le]; simp [cellDiagD, Pi.single_eq_of_ne (ne_of_gt hij ∘ congrArg cellRank)]
  · rw [h i j y hij.le]; simp [cellDiagD, Pi.single_eq_of_ne hne.symm]
  · rw [h i i y le_rfl]; simp [cellDiagD]

/-- **Right dévissage for `CellBimodule`:** `derivedTensorFunctorCounit N` is invertible at
`(CellBimodule T R_L R_R).rightModule` for EVERY `(B_R, C)`-bimodule `N`. -/
theorem isIso_derivedTensorFunctorCounit_cellBimodule
    {T : FreeGradedQuiverDGA k} {B_L B_R C : DifferentialGradedAlgebra.{u, u} k}
    (R_L : MatrixRep T B_L) (R_R : MatrixRep T B_R) (N : DifferentialGraded.Bimodule B_R C) :
    IsIso ((derivedTensorFunctorCounit N).app
      ((toHomotopyCategory B_R).obj (CellBimodule T R_L R_R).rightModule)) := by
  obtain ⟨h₁, h₂, h₃⟩ := cellTotalD_triangular R_L R_R
  refine isIso_derivedTensorFunctorCounit_twistedFinitePi N (cellPiece T R_L R_R)
    (cellTotalD R_L R_R) (cellTotalD_sq R_L R_R) (cellTotalD_mem R_L R_R)
    (cellTotalD_rightLeibniz R_L R_R) cellRank h₁ h₂ h₃ ?_
  intro i
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact isIso_derivedTensorFunctorCounit_shiftedCornerMod (R_L.idem α) (R_R.idem β) 0 N
  · exact isIso_derivedTensorFunctorCounit_shiftedCornerMod (R_L.idem α) (R_R.idem β) (T.deg g - 1) N

end CellBimoduleSection

end GorensteinSymmetry.Part23
