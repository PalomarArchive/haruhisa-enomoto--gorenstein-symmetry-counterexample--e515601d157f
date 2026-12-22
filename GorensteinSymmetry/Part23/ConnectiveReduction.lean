module

public import GorensteinSymmetry.DG.Grading
public import GorensteinSymmetry.Part23.GradedPaths
public import GorensteinSymmetry.Part23.ElementwiseQuasiIso

/-! # Degree-zero quotient and connective detection -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace GorensteinSymmetry.Part23

universe u

/-! ### Section 2: Degree-`0` cohomology algebra `H0Alg` and connective bounded-above detection -/

section ConnectiveReduction

variable {k : Type u} [Field k]

/-- A differential graded `k`-algebra is *connective* if its strictly positive homogeneous parts
vanish. -/
def IsConnective (T : DifferentialGradedAlgebra.{u, u} k) : Prop :=
  ∀ n : ℤ, 0 < n → T.grading n = ⊥

lemma IsConnective.eq_zero_of_pos {T : DifferentialGradedAlgebra.{u, u} k} (hT : IsConnective T)
    {n : ℤ} (hn : 0 < n) {x : T.A} (hx : x ∈ T.grading n) : x = 0 := by
  rw [hT n hn] at hx
  exact hx

lemma IsConnective.d_eq_zero_of_mem_zero {T : DifferentialGradedAlgebra.{u, u} k}
    (hT : IsConnective T) {x : T.A} (hx : x ∈ T.grading 0) : T.d x = 0 :=
  hT.eq_zero_of_pos (by omega) (T.d_mem 0 x hx)

lemma isConnective_freeQuiver (T : FreeGradedQuiverDGA k) : IsConnective T.toDGA :=
  T.toDGA_connective

/-- Degree-`0` subalgebra of a differential graded `k`-algebra `T`. -/
def degZeroSubalgebra (T : DifferentialGradedAlgebra.{u, u} k) : Subalgebra k T.A where
  carrier := T.grading 0
  mul_mem' {a b} ha hb := by
    change a * b ∈ T.grading 0
    simpa only [add_zero] using SetLike.mul_mem_graded ha hb
  one_mem' := SetLike.one_mem_graded T.grading
  add_mem' {a b} ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    change algebraMap k T.A c ∈ T.grading 0
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (SetLike.one_mem_graded T.grading)

lemma mem_degZeroSubalgebra_iff (T : DifferentialGradedAlgebra.{u, u} k) (x : T.A) :
    x ∈ degZeroSubalgebra T ↔ x ∈ T.grading 0 := Iff.rfl

/-- For a connective dg `k`-algebra `T`, `d(T^{-1})` is a two-sided ideal of `T^0`. -/
def degZeroBoundaries (T : DifferentialGradedAlgebra.{u, u} k) (hT : IsConnective T) :
    TwoSidedIdeal (degZeroSubalgebra T) :=
  TwoSidedIdeal.mk'
    { y : degZeroSubalgebra T | ∃ x ∈ T.grading (-1), T.d x = y.1 }
    ⟨0, Submodule.zero_mem _, map_zero T.d⟩
    (fun {a b} ⟨x, hx, hdx⟩ ⟨y, hy, hdy⟩ ↦
      ⟨x + y, Submodule.add_mem _ hx hy, by rw [map_add, hdx, hdy]; rfl⟩)
    (fun {a} ⟨x, hx, hdx⟩ ↦
      ⟨-x, Submodule.neg_mem _ hx, by rw [map_neg, hdx]; rfl⟩)
    (fun {a b} ⟨y, hy, hdy⟩ ↦
      ⟨a.1 * y, by simpa using SetLike.mul_mem_graded ((mem_degZeroSubalgebra_iff T _).mp a.2) hy, by
        have ha0 : a.1 ∈ T.grading 0 := (mem_degZeroSubalgebra_iff T _).mp a.2
        have h := T.leibniz 0 (-1) a.1 y ha0 hy
        rw [hT.d_eq_zero_of_mem_zero ha0, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one,
          one_zsmul, hdy] at h
        exact h⟩)
    (fun {a b} ⟨x, hx, hdx⟩ ↦
      ⟨x * b.1, by simpa using SetLike.mul_mem_graded hx ((mem_degZeroSubalgebra_iff T _).mp b.2), by
        have hb0 : b.1 ∈ T.grading 0 := (mem_degZeroSubalgebra_iff T _).mp b.2
        have h := T.leibniz (-1) 0 x b.1 hx hb0
        rw [hT.d_eq_zero_of_mem_zero hb0, mul_zero, smul_zero, add_zero, hdx] at h
        exact h⟩)

/-- The degree-`0` cohomology algebra `H⁰(T) = T^0 / d(T^{-1})` of a connective dg `k`-algebra. -/
def H0Alg (T : DifferentialGradedAlgebra.{u, u} k) (hT : IsConnective T) : Type u :=
  (degZeroBoundaries T hT).ringCon.Quotient

namespace H0Alg

instance instRing {T : DifferentialGradedAlgebra.{u, u} k} {hT : IsConnective T} :
    Ring (H0Alg T hT) :=
  inferInstanceAs (Ring (degZeroBoundaries T hT).ringCon.Quotient)

/-- Canonical quotient ring homomorphism `T^0 →+* H0Alg T hT`. -/
def mkRingHom (T : DifferentialGradedAlgebra.{u, u} k) (hT : IsConnective T) :
    degZeroSubalgebra T →+* H0Alg T hT :=
  (degZeroBoundaries T hT).ringCon.mk'

instance instAlgebra {T : DifferentialGradedAlgebra.{u, u} k} {hT : IsConnective T} :
    Algebra k (H0Alg T hT) where
  algebraMap := (mkRingHom T hT).comp (algebraMap k (degZeroSubalgebra T))
  smul c x := Quotient.liftOn x (fun a ↦ mkRingHom T hT (c • a)) fun a b hab ↦ by
    change Quotient.mk (degZeroBoundaries T hT).ringCon.toSetoid (c • a) =
      Quotient.mk (degZeroBoundaries T hT).ringCon.toSetoid (c • b)
    apply Quotient.sound
    change (degZeroBoundaries T hT).ringCon (c • a) (c • b)
    have hab' : (degZeroBoundaries T hT).ringCon a b := hab
    obtain ⟨y, hy, hdy⟩ := (TwoSidedIdeal.rel_iff _ a b).mp hab'
    rw [TwoSidedIdeal.rel_iff]
    refine ⟨c • y, Submodule.smul_mem _ c hy, ?_⟩
    rw [map_smul, hdy]
    simp only [sub_zero, AddSubgroupClass.coe_sub, smul_sub]
    rfl
  commutes' c x := by
    induction x using Quotient.inductionOn with
    | h a =>
      change mkRingHom T hT (algebraMap k (degZeroSubalgebra T) c) * mkRingHom T hT a =
        mkRingHom T hT a * mkRingHom T hT (algebraMap k (degZeroSubalgebra T) c)
      rw [← map_mul, ← map_mul, Algebra.commutes]
  smul_def' c x := by
    induction x using Quotient.inductionOn with
    | h a =>
      change mkRingHom T hT (c • a) =
        mkRingHom T hT (algebraMap k (degZeroSubalgebra T) c) * mkRingHom T hT a
      rw [← map_mul, ← Algebra.smul_def]

variable (T : DifferentialGradedAlgebra.{u, u} k) (hT : IsConnective T)

/-- Canonical quotient `k`-algebra homomorphism `T^0 →ₐ[k] H0Alg T hT`. -/
def mkAlgHom : degZeroSubalgebra T →ₐ[k] H0Alg T hT :=
  { mkRingHom T hT with commutes' := fun _ ↦ rfl }

lemma mkAlgHom_surjective : Function.Surjective (mkAlgHom T hT) :=
  Quotient.mk_surjective

lemma mkAlgHom_eq_zero_iff (a : degZeroSubalgebra T) :
    mkAlgHom T hT a = 0 ↔ ∃ x ∈ T.grading (-1), T.d x = a.1 := by
  change Quotient.mk (degZeroBoundaries T hT).ringCon.toSetoid a =
      Quotient.mk (degZeroBoundaries T hT).ringCon.toSetoid 0 ↔ _
  rw [Quotient.eq]
  change (degZeroBoundaries T hT).ringCon a 0 ↔ _
  rw [TwoSidedIdeal.rel_iff]
  simp only [sub_zero]
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

instance [FiniteDimensional k (T.grading 0)] : FiniteDimensional k (H0Alg T hT) := by
  let e : T.grading 0 ≃ₗ[k] degZeroSubalgebra T :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional k (degZeroSubalgebra T) := e.finiteDimensional
  exact FiniteDimensional.of_surjective (mkAlgHom T hT).toLinearMap (mkAlgHom_surjective T hT)

/-- Degree-`0` projection `T.A →ₗ[k] degZeroSubalgebra T`. -/
def projZero : T.A →ₗ[k] degZeroSubalgebra T where
  toFun a := ⟨(DirectSum.decompose T.grading a 0).1, (DirectSum.decompose T.grading a 0).2⟩
  map_add' a b := Subtype.ext <| by
    change ((DirectSum.decompose T.grading (a + b) 0 : T.grading 0) : T.A) = _
    rw [DirectSum.decompose_add]; rfl
  map_smul' c a := Subtype.ext <| by
    change ((DirectSum.decompose T.grading (c • a) 0 : T.grading 0) : T.A) = _
    rw [DirectSum.decompose_smul]; rfl

lemma projZero_of_mem_zero {a : T.A} (ha : a ∈ T.grading 0) :
    projZero T a = ⟨a, ha⟩ := Subtype.ext <| by
  change ((DirectSum.decompose T.grading a 0 : T.grading 0) : T.A) = a
  rw [DirectSum.decompose_of_mem T.grading ha, DirectSum.of_eq_same]

lemma projZero_of_mem_ne {n : ℤ} (hn : n ≠ 0) {a : T.A} (ha : a ∈ T.grading n) :
    projZero T a = 0 := Subtype.ext <| by
  change ((DirectSum.decompose T.grading a 0 : T.grading 0) : T.A) = 0
  rw [DirectSum.decompose_of_mem T.grading ha, DirectSum.of_eq_of_ne _ _ _ hn.symm]; rfl

lemma projZero_mul (hT : IsConnective T) (a b : T.A) :
    projZero T (a * b) = projZero T a * projZero T b := by
  induction a using DirectSum.Decomposition.inductionOn T.grading with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
  | @homogeneous p a =>
    induction b using DirectSum.Decomposition.inductionOn T.grading with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
    | @homogeneous q b =>
      have hp : p ≤ 0 ∨ a.1 = 0 := by
        by_cases h : 0 < p
        · exact Or.inr (hT.eq_zero_of_pos h a.2)
        · exact Or.inl (by omega)
      have hq : q ≤ 0 ∨ b.1 = 0 := by
        by_cases h : 0 < q
        · exact Or.inr (hT.eq_zero_of_pos h b.2)
        · exact Or.inl (by omega)
      rcases hp with hp | ha0
      · rcases hq with hq | hb0
        · by_cases hp0 : p = 0
          · subst hp0
            by_cases hq0 : q = 0
            · subst hq0
              rw [projZero_of_mem_zero T a.2, projZero_of_mem_zero T b.2,
                projZero_of_mem_zero T (by simpa using SetLike.mul_mem_graded a.2 b.2)]
              rfl
            · rw [projZero_of_mem_ne T hq0 b.2, mul_zero,
                projZero_of_mem_ne T (by omega : 0 + q ≠ 0) (SetLike.mul_mem_graded a.2 b.2)]
          · rw [projZero_of_mem_ne T hp0 a.2, zero_mul,
              projZero_of_mem_ne T (by omega : p + q ≠ 0) (SetLike.mul_mem_graded a.2 b.2)]
        · simp [hb0]
      · simp [ha0]

/-- The canonical DGA quotient map `T ⟶ degreeZero k (H0Alg T hT)`. -/
def quotHom : T.Hom (DifferentialGradedAlgebra.degreeZero k (H0Alg T hT)) where
  toAlgebraHom :=
    { toFun := fun a ↦ mkAlgHom T hT (projZero T a)
      map_one' := by
        change mkAlgHom T hT (projZero T 1) = 1
        rw [projZero_of_mem_zero T (SetLike.one_mem_graded T.grading)]
        exact map_one (mkAlgHom T hT)
      map_mul' := fun a b ↦ by
        change mkAlgHom T hT (projZero T (a * b)) = _
        rw [projZero_mul T hT a b, map_mul]
      map_zero' := by simp
      map_add' := fun a b ↦ by simp
      commutes' := fun c ↦ by
        change mkAlgHom T hT (projZero T (algebraMap k T.A c)) = algebraMap k (H0Alg T hT) c
        rw [Algebra.algebraMap_eq_smul_one, map_smul,
          projZero_of_mem_zero T (SetLike.one_mem_graded T.grading), map_smul]
        change c • mkAlgHom T hT 1 = algebraMap k (H0Alg T hT) c
        rw [map_one, Algebra.algebraMap_eq_smul_one] }
  map_grading := fun n a ha ↦ by
    by_cases hn : n = 0
    · subst hn; simp [degreeZero, degreeZeroGrading]
    · change mkAlgHom T hT (projZero T a) ∈ degreeZeroGrading k (H0Alg T hT) n
      rw [projZero_of_mem_ne T hn ha, map_zero]
      exact Submodule.zero_mem _
  map_d := fun a ↦ by
    change mkAlgHom T hT (projZero T (T.d a)) = 0
    induction a using DirectSum.Decomposition.inductionOn T.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | @homogeneous n a =>
      by_cases hn : n = -1
      · subst hn
        have hdmem : T.d a.1 ∈ T.grading 0 := by
          simpa using T.d_mem (-1) a.1 a.2
        rw [projZero_of_mem_zero T hdmem, mkAlgHom_eq_zero_iff]
        exact ⟨a.1, a.2, rfl⟩
      · rw [projZero_of_mem_ne T (by omega : n + 1 ≠ 0) (T.d_mem n a.1 a.2), map_zero]

end H0Alg

/-- A DGA homomorphism `π : T ⟶ degreeZero k A₀` is an `H⁰`-quotient if it maps `T^0` surjectively
onto `A₀` with kernel `d(T^{-1})`. -/
structure IsH0Quotient {T : DifferentialGradedAlgebra.{u, u} k} {A₀ : Type u} [Ring A₀] [Algebra k A₀]
    (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) : Prop where
  surj_zero : ∀ a : A₀, ∃ t ∈ T.grading 0, π.toAlgebraHom t = a
  ker_zero : ∀ t ∈ T.grading 0, π.toAlgebraHom t = 0 → ∃ s ∈ T.grading (-1), T.d s = t

lemma isH0Quotient_h0QuotHom (T : DifferentialGradedAlgebra.{u, u} k) (hT : IsConnective T) :
    IsH0Quotient (H0Alg.quotHom T hT) where
  surj_zero a := by
    obtain ⟨t, rfl⟩ := H0Alg.mkAlgHom_surjective T hT a
    refine ⟨t.1, t.2, ?_⟩
    change H0Alg.mkAlgHom T hT (H0Alg.projZero T t.1) = H0Alg.mkAlgHom T hT t
    rw [H0Alg.projZero_of_mem_zero T t.2]
  ker_zero t ht h0 := by
    change H0Alg.mkAlgHom T hT (H0Alg.projZero T t) = 0 at h0
    rw [H0Alg.projZero_of_mem_zero T ht, H0Alg.mkAlgHom_eq_zero_iff] at h0
    exact h0

/-! #### Smart truncation of a right dg module over a connective DGA -/

section SmartTrunc

variable {T : DifferentialGradedAlgebra.{u, u} k}
variable (M : DifferentialGradedModule.{u, u, u} T) (N : ℤ)

/-- The degree-`i` piece of the smart truncation `τ_{≤ N} M` inside `M.M`. -/
def smartTruncPiece (i : ℤ) : Submodule k M.M :=
  if i < N then M.grading i
  else if i = N then
    { carrier := { x | x ∈ M.grading N ∧ M.d x = 0 }
      add_mem' := fun hx hy ↦ ⟨Submodule.add_mem _ hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, map_zero M.d⟩
      smul_mem' := fun c _ hx ↦ ⟨Submodule.smul_mem _ c hx.1, by rw [map_smul, hx.2, smul_zero]⟩ }
  else ⊥

lemma smartTruncPiece_le_grading (i : ℤ) : smartTruncPiece M N i ≤ M.grading i := by
  unfold smartTruncPiece
  split_ifs with h1 h2
  · exact le_rfl
  · subst h2; intro x hx; exact hx.1
  · exact bot_le

/-- The carrier submodule `τ_{≤ N} M ⊆ M` (elements whose homogeneous components lie in
`smartTruncPiece M N i`). -/
def smartTruncSubmodule : Submodule k M.M where
  carrier := { x | ∀ i : ℤ, ((DirectSum.decompose M.grading x i : M.grading i) : M.M) ∈
    smartTruncPiece M N i }
  add_mem' {x y} hx hy i := by
    have hadd : ((DirectSum.decompose M.grading (x + y) i : M.grading i) : M.M) =
        ((DirectSum.decompose M.grading x i : M.grading i) : M.M) +
        ((DirectSum.decompose M.grading y i : M.grading i) : M.M) := by
      rw [DirectSum.decompose_add]; rfl
    rw [hadd]
    exact Submodule.add_mem _ (hx i) (hy i)
  zero_mem' i := by
    have hz : ((DirectSum.decompose M.grading (0 : M.M) i : M.grading i) : M.M) = 0 := by
      rw [DirectSum.decompose_zero]; rfl
    rw [hz]
    exact Submodule.zero_mem _
  smul_mem' c x hx i := by
    have hsm : ((DirectSum.decompose M.grading (c • x) i : M.grading i) : M.M) =
        c • ((DirectSum.decompose M.grading x i : M.grading i) : M.M) := by
      rw [DirectSum.decompose_smul]; rfl
    rw [hsm]
    exact Submodule.smul_mem _ c (hx i)

lemma mem_smartTruncSubmodule_of_mem_piece {i : ℤ} {x : M.M} (hx : x ∈ smartTruncPiece M N i) :
    x ∈ smartTruncSubmodule M N := by
  intro j
  have hmem : x ∈ M.grading i := smartTruncPiece_le_grading M N i hx
  rw [DirectSum.decompose_of_mem M.grading hmem]
  by_cases hj : j = i
  · subst hj; simpa using hx
  · simp [DirectSum.of_eq_of_ne _ _ _ hj]

private lemma decompose_op_smul (x : M.M) {r : ℤ} {t : T.A} (ht : t ∈ T.grading r) :
    (DirectSum.decompose M.grading (MulOpposite.op t • x) N : M.M) =
      MulOpposite.op t • (DirectSum.decompose M.grading x (N-r) : M.M) := by
  have h := decompose_map (𝒱 := M.grading) (𝒲 := M.grading) (m := r)
    (DistribSMul.toLinearMap k M.M (MulOpposite.op t))
    (fun i x hx ↦ M.smul_mem i r x t hx ht) x (N-r)
  rw [sub_add_cancel] at h
  exact h

private lemma decompose_d (x : M.M) :
    (DirectSum.decompose M.grading (M.d x) N : M.M) =
      M.d (DirectSum.decompose M.grading x (N-1)) := by
  have h := decompose_map (𝒱 := M.grading) (𝒲 := M.grading) (m := 1) M.d M.d_mem x (N-1)
  rw [sub_add_cancel] at h
  exact h

lemma smartTruncPiece_smul_mem (hT : IsConnective T) {i r : ℤ} {x : M.M} {t : T.A}
    (hx : x ∈ smartTruncPiece M N i) (ht : t ∈ T.grading r) :
    MulOpposite.op t • x ∈ smartTruncPiece M N (i+r) := by
  by_cases hr : 0 < r
  · simp [hT.eq_zero_of_pos hr ht]
  have hsm := M.smul_mem i r x t (smartTruncPiece_le_grading M N i hx) ht
  by_cases hi : i+r < N
  · simpa only [smartTruncPiece, hi, ↓reduceIte] using hsm
  by_cases hg : N < i
  · have h0 : x = 0 := by simpa [smartTruncPiece, hg.ne', not_lt.mpr hg.le] using hx
    simp [h0]
  have : r = 0 := by omega
  subst r
  have : i = N := by omega
  subst i
  rw [add_zero] at hsm ⊢
  simp only [smartTruncPiece, lt_irrefl, ↓reduceIte] at hx ⊢
  refine ⟨hsm, ?_⟩
  simpa [hx.2, hT.d_eq_zero_of_mem_zero ht] using M.leibniz N 0 x t hx.1 ht

lemma smartTruncPiece_d_mem {i : ℤ} {x : M.M} (hx : x ∈ smartTruncPiece M N i) :
    M.d x ∈ smartTruncPiece M N (i+1) := by
  have hd := M.d_mem i x (smartTruncPiece_le_grading M N i hx)
  by_cases hi : i+1 < N
  · simpa only [smartTruncPiece, hi, ↓reduceIte] using hd
  by_cases he : i+1 = N
  · rw [he] at hd ⊢
    simp only [smartTruncPiece, lt_irrefl, ↓reduceIte]
    exact ⟨hd, LinearMap.congr_fun M.d_comp_d x⟩
  have h0 : M.d x = 0 := by
    by_cases h : i = N
    · subst i; simp only [smartTruncPiece, lt_irrefl, ↓reduceIte] at hx
      exact hx.2
    · have : x = 0 := by simpa [smartTruncPiece, h, show ¬ i < N by omega] using hx
      simp [this]
  simp [h0]

lemma smartTruncSubmodule_smul_mem (hT : IsConnective T) (a : T.Aᵐᵒᵖ) {x : M.M}
    (hx : x ∈ smartTruncSubmodule M N) : a • x ∈ smartTruncSubmodule M N := by
  rw [← MulOpposite.op_unop a]
  set t := a.unop
  induction t using DirectSum.Decomposition.inductionOn T.grading with
  | zero => simp
  | add t₁ t₂ h₁ h₂ =>
    rw [MulOpposite.op_add, add_smul]
    exact Submodule.add_mem _ h₁ h₂
  | @homogeneous r t =>
    intro n
    rw [decompose_op_smul M n _ t.2]
    simpa only [sub_add_cancel] using smartTruncPiece_smul_mem M N hT (hx (n-r)) t.2

lemma smartTruncSubmodule_d_mem {x : M.M} (hx : x ∈ smartTruncSubmodule M N) :
    M.d x ∈ smartTruncSubmodule M N := by
  intro n
  rw [decompose_d]
  simpa only [sub_add_cancel] using smartTruncPiece_d_mem M N (hx (n-1))

lemma smartTrunc_spanned :
    smartTruncSubmodule M N ≤ ⨆ i, smartTruncSubmodule M N ⊓ smartTruncPiece M N i := by
  classical
  intro x hx
  rw [← DirectSum.Decomposition.left_inv (ℳ := M.grading) x,
    DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i
    ⟨mem_smartTruncSubmodule_of_mem_piece M N (hx i), hx i⟩

/-- The smart truncation `τ_{≤ N} M` as a right differential graded `T`-module. -/
def smartTrunc (hT : IsConnective T) : DifferentialGradedModule.{u, u, u} T :=
  letI : Module T.Aᵐᵒᵖ (smartTruncSubmodule M N) :=
    { smul := fun a x ↦ ⟨a • x.1, smartTruncSubmodule_smul_mem M N hT a x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul _ x.1)
      mul_smul := fun a b x ↦ Subtype.ext (mul_smul a b x.1)
      smul_zero := fun a ↦ Subtype.ext (smul_zero a)
      smul_add := fun a x y ↦ Subtype.ext (smul_add a x.1 y.1)
      add_smul := fun a b x ↦ Subtype.ext (add_smul a b x.1)
      zero_smul := fun x ↦ Subtype.ext (zero_smul _ x.1) }
  let g : ℤ → Submodule k (smartTruncSubmodule M N) :=
    fun i ↦ (smartTruncPiece M N i).comap (smartTruncSubmodule M N).subtype
  { M := smartTruncSubmodule M N
    rmodule := inferInstance
    isScalarTower :=
      { smul_assoc := fun r a x ↦ Subtype.ext (smul_assoc r a x.1) }
    grading := g
    decomposition := Grading.induced M.grading (smartTruncPiece M N)
      (smartTruncPiece_le_grading M N) _ (smartTrunc_spanned M N)
    smul_mem := fun _ _ _ _ hx ha ↦ smartTruncPiece_smul_mem M N hT hx ha
    d :=
      { toFun := fun x ↦ ⟨M.d x.1, smartTruncSubmodule_d_mem M N x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add M.d x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul M.d c x.1) }
    d_mem := fun _ _ hx ↦ smartTruncPiece_d_mem M N hx
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun M.d_comp_d x.1)
    leibniz := fun n m x a hx ha ↦ Subtype.ext
      (M.leibniz n m x.1 a (smartTruncPiece_le_grading M N n hx) ha) }

/-- The canonical DG inclusion `τ_{≤ N} M ⟶ M`. -/
def smartTruncIncl (hT : IsConnective T) : smartTrunc M N hT ⟶ M where
  toFun := (smartTruncSubmodule M N).subtype
  map_smul := fun _ _ ↦ rfl
  map_grading := fun i _ hx ↦ smartTruncPiece_le_grading M N i hx
  map_d := rfl

/-- The truncation `τ_{≤ N} M` is exact in every degree `i > N`. -/
theorem exactAt_smartTrunc_of_lt (hT : IsConnective T) {i : ℤ} (hgt : N < i) :
    (smartTrunc M N hT).toCochainComplex.ExactAt i := by
  rw [exactAt_toCochainComplex_iff]
  intro x hx _
  have hbot : smartTruncPiece M N i = ⊥ := by
    unfold smartTruncPiece
    simp only [show ¬ i < N by omega, show i ≠ N by omega, ↓reduceIte]
  have hx0 : x.1 = 0 := by
    change x.1 ∈ smartTruncPiece M N i at hx
    rw [hbot] at hx
    exact hx
  exact ⟨0, Submodule.zero_mem _, Subtype.ext (by change M.d 0 = x.1; rw [map_zero, hx0])⟩

/-- The inclusion `τ_{≤ N} M ⟶ M` is a quasi-isomorphism in every degree `i ≤ N`. -/
theorem quasiIsoAt_smartTruncIncl_of_le (hT : IsConnective T) {i : ℤ} (hle : i ≤ N) :
    QuasiIsoAt ((forgetToCochainComplex T).map (smartTruncIncl M N hT)) i := by
  apply quasiIsoAt_of_elementwise
  · intro y hy hdy
    have hp : y ∈ smartTruncPiece M N i := by
      rcases hle.eq_or_lt with rfl | h
      · unfold smartTruncPiece
        simp only [lt_self_iff_false, ↓reduceIte]
        exact ⟨hy, hdy⟩
      · simpa only [smartTruncPiece, h, ↓reduceIte] using hy
    refine ⟨⟨y, mem_smartTruncSubmodule_of_mem_piece M N hp⟩, hp, Subtype.ext hdy, 0,
      Submodule.zero_mem _, ?_⟩
    change M.d 0 = y - y
    rw [map_zero, sub_self]
  · intro x _ _ w hw hdw
    have hp : w ∈ smartTruncPiece M N (i - 1) := by
      rwa [smartTruncPiece, ite_eq_left (by omega)]
    exact ⟨⟨w, mem_smartTruncSubmodule_of_mem_piece M N hp⟩, hp, Subtype.ext hdw⟩

/-- If `M` is exact in all degrees `i > N`, then `smartTruncIncl : τ_{≤ N} M ⟶ M` is a
quasi-isomorphism. -/
theorem quasiIso_smartTruncIncl (hT : IsConnective T)
    (hvan : ∀ i : ℤ, N < i → M.toCochainComplex.ExactAt i) :
    QuasiIso ((forgetToCochainComplex T).map (smartTruncIncl M N hT)) := by
  rw [quasiIso_iff]
  intro i
  by_cases hgt : N < i
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ⟨⟨0, ((exactAt_smartTrunc_of_lt M N hT hgt).isZero_homology).eq_of_src _ _,
      ((hvan i hgt).isZero_homology).eq_of_src _ _⟩⟩
  · exact quasiIsoAt_smartTruncIncl_of_le M N hT (by omega)

end SmartTrunc

/-! #### Connective bounded-above acyclicity and quasi-isomorphism detection -/

section ConnectiveDetection

variable {T : DifferentialGradedAlgebra.{u, u} k} {A₀ : Type u} [Ring A₀] [Algebra k A₀]

/-- Top cohomology `H^N(M)` as a `k`-vector space, constructed explicitly as `Z^N(M) ⧸ B^N(M)`. -/
def topCohomZ (M : DifferentialGradedModule.{u, u, u} T) (N : ℤ) : Submodule k (M.grading N) where
  carrier := { x | M.d x.1 = 0 }
  add_mem' {x y} hx hy := by
    change M.d (x.1 + y.1) = 0; rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero M.d
  smul_mem' c x hx := by
    change M.d (c • x.1) = 0; rw [map_smul, hx, smul_zero]

/-- Degree-`N` coboundaries inside `topCohomZ M N`. -/
def topCohomB (M : DifferentialGradedModule.{u, u, u} T) (N : ℤ) :
    Submodule k (topCohomZ M N) where
  carrier := { x | ∃ y ∈ M.grading (N - 1), M.d y = x.1.1 }
  add_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ by
    rcases hx₁ with ⟨y₁, hy₁, h₁⟩
    rcases hx₂ with ⟨y₂, hy₂, h₂⟩
    exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, h₁, h₂]; rfl⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero M.d⟩
  smul_mem' := fun c _ hx ↦ by
    rcases hx with ⟨y, hy, h⟩
    exact ⟨c • y, Submodule.smul_mem _ c hy, by rw [map_smul, h]; rfl⟩

/-- Explicit degree-`N` cohomology `k`-vector space `Z^N(M) ⧸ B^N(M)`. -/
abbrev topCohom (M : DifferentialGradedModule.{u, u, u} T) (N : ℤ) : Type u :=
  topCohomZ M N ⧸ topCohomB M N

/-- Right `A₀`-action on `topCohom M N` when `T` is connective and `π : T → A₀` is an
`H⁰`-quotient. -/
def topCohomSMul (hT : IsConnective T)
    (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (M : DifferentialGradedModule.{u, u, u} T) (N : ℤ)
    (a : A₀ᵐᵒᵖ) (q : topCohom M N) : topCohom M N :=
  let t : T.A := (hπ.surj_zero a.unop).choose
  let ht : t ∈ T.grading 0 := (hπ.surj_zero a.unop).choose_spec.1
  let f : topCohomZ M N →ₗ[k] topCohom M N :=
    { toFun := fun z ↦ Submodule.Quotient.mk ⟨⟨MulOpposite.op t • z.1.1,
        by simpa using M.smul_mem N 0 z.1.1 t z.1.2 ht⟩, by
          change M.d (MulOpposite.op t • z.1.1) = 0
          have h := M.leibniz N 0 z.1.1 t z.1.2 ht
          rw [z.2, smul_zero, zero_add, hT.d_eq_zero_of_mem_zero ht,
            MulOpposite.op_zero, zero_smul, smul_zero] at h
          exact h⟩
      map_add' := fun z₁ z₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; apply Subtype.ext
        exact smul_add (MulOpposite.op t) z₁.1.1 z₂.1.1
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; apply Subtype.ext
        exact smul_comm (MulOpposite.op t) c z.1.1 }
  Submodule.liftQ (topCohomB M N) f
    (fun z ⟨y, hy, hdy⟩ ↦ by
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨MulOpposite.op t • y, by simpa using M.smul_mem (N - 1) 0 y t hy ht, ?_⟩
      have h := M.leibniz (N - 1) 0 y t hy ht
      rw [hT.d_eq_zero_of_mem_zero ht, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hdy] at h
      exact h) q

lemma topCohomSMul_mk (hT : IsConnective T)
    (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (M : DifferentialGradedModule.{u, u, u} T) (N : ℤ)
    (t : T.A) (ht : t ∈ T.grading 0) (z : topCohomZ M N) :
    topCohomSMul hT π hπ M N (MulOpposite.op (π.toAlgebraHom t)) (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨⟨MulOpposite.op t • z.1.1,
        by simpa using M.smul_mem N 0 z.1.1 t z.1.2 ht⟩, by
          change M.d (MulOpposite.op t • z.1.1) = 0
          have h := M.leibniz N 0 z.1.1 t z.1.2 ht
          rw [z.2, smul_zero, zero_add, hT.d_eq_zero_of_mem_zero ht,
            MulOpposite.op_zero, zero_smul, smul_zero] at h
          exact h⟩ := by
  simp only [topCohomSMul, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Submodule.Quotient.eq]
  set t₀ := (hπ.surj_zero (π.toAlgebraHom t)).choose
  have ht₀ : t₀ ∈ T.grading 0 := (hπ.surj_zero (π.toAlgebraHom t)).choose_spec.1
  have hπt₀ : π.toAlgebraHom t₀ = π.toAlgebraHom t :=
    (hπ.surj_zero (π.toAlgebraHom t)).choose_spec.2
  have hdiff : π.toAlgebraHom (t₀ - t) = 0 := by rw [map_sub, hπt₀, sub_self]
  obtain ⟨s, hs, hds⟩ := hπ.ker_zero (t₀ - t) (Submodule.sub_mem _ ht₀ ht) hdiff
  refine ⟨(N.negOnePow : ℤ) • (MulOpposite.op s • z.1.1), ?_, ?_⟩
  · rw [← Int.cast_smul_eq_zsmul k]
    exact Submodule.smul_mem _ _ (by simpa [sub_eq_add_neg] using M.smul_mem N (-1) z.1.1 s z.1.2 hs)
  · rw [map_zsmul, M.leibniz N (-1) z.1.1 s z.1.2 hs, z.2, smul_zero, zero_add, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even (N + N) ⟨N, rfl⟩,
      Units.val_one, one_zsmul, hds, MulOpposite.op_sub, sub_smul]
    rfl

/-- Right `A₀`-module structure on `topCohom M N`. -/
@[instance_reducible]
def topCohomModule (hT : IsConnective T)
    (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (M : DifferentialGradedModule.{u, u, u} T) (N : ℤ) :
    Module A₀ᵐᵒᵖ (topCohom M N) where
  smul := topCohomSMul hT π hπ M N
  one_smul q := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change topCohomSMul hT π hπ M N 1 (Submodule.Quotient.mk z) = _
    have h1 : (1 : A₀ᵐᵒᵖ) = MulOpposite.op (π.toAlgebraHom 1) := by simp
    rw [h1, topCohomSMul_mk hT π hπ M N 1 (SetLike.one_mem_graded T.grading) z]
    congr 1; apply Subtype.ext; apply Subtype.ext; simp
  mul_smul a b q := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨ta, hta, hπa⟩ := hπ.surj_zero a.unop
    obtain ⟨tb, htb, hπb⟩ := hπ.surj_zero b.unop
    have ha : a = MulOpposite.op (π.toAlgebraHom ta) := by
      rw [← MulOpposite.op_unop a, hπa]
    have hb : b = MulOpposite.op (π.toAlgebraHom tb) := by
      rw [← MulOpposite.op_unop b, hπb]
    have hab : a * b = MulOpposite.op (π.toAlgebraHom (tb * ta)) := by
      rw [ha, hb, ← MulOpposite.op_mul, map_mul]
    change topCohomSMul hT π hπ M N (a * b) _ =
      topCohomSMul hT π hπ M N a (topCohomSMul hT π hπ M N b _)
    rw [hab, ha, hb,
      topCohomSMul_mk hT π hπ M N (tb * ta) (by simpa using SetLike.mul_mem_graded htb hta) z,
      topCohomSMul_mk hT π hπ M N tb htb z,
      topCohomSMul_mk hT π hπ M N ta hta _]
    congr 1; apply Subtype.ext; apply Subtype.ext
    change MulOpposite.op (tb * ta) • z.1.1 = MulOpposite.op ta • (MulOpposite.op tb • z.1.1)
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero a := by
    change topCohomSMul hT π hπ M N a 0 = 0
    exact map_zero _
  smul_add a q₁ q₂ := by
    change topCohomSMul hT π hπ M N a (q₁ + q₂) =
      topCohomSMul hT π hπ M N a q₁ + topCohomSMul hT π hπ M N a q₂
    exact map_add _ q₁ q₂
  add_smul a b q := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨ta, hta, hπa⟩ := hπ.surj_zero a.unop
    obtain ⟨tb, htb, hπb⟩ := hπ.surj_zero b.unop
    have ha : a = MulOpposite.op (π.toAlgebraHom ta) := by
      rw [← MulOpposite.op_unop a, hπa]
    have hb : b = MulOpposite.op (π.toAlgebraHom tb) := by
      rw [← MulOpposite.op_unop b, hπb]
    have hab : a + b = MulOpposite.op (π.toAlgebraHom (ta + tb)) := by
      rw [ha, hb, ← MulOpposite.op_add, map_add]
    change topCohomSMul hT π hπ M N (a + b) _ =
      topCohomSMul hT π hπ M N a _ + topCohomSMul hT π hπ M N b _
    rw [hab, ha, hb,
      topCohomSMul_mk hT π hπ M N (ta + tb) (Submodule.add_mem _ hta htb) z,
      topCohomSMul_mk hT π hπ M N ta hta z,
      topCohomSMul_mk hT π hπ M N tb htb z, ← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext; apply Subtype.ext
    change MulOpposite.op (ta + tb) • z.1.1 = MulOpposite.op ta • z.1.1 + MulOpposite.op tb • z.1.1
    rw [MulOpposite.op_add, add_smul]
  zero_smul q := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change topCohomSMul hT π hπ M N 0 (Submodule.Quotient.mk z) = 0
    have h0 : (0 : A₀ᵐᵒᵖ) = MulOpposite.op (π.toAlgebraHom 0) := by simp
    rw [h0, topCohomSMul_mk hT π hπ M N 0 (Submodule.zero_mem _) z]
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨0, Submodule.zero_mem _, by simp⟩

/-- Place `topCohom M N` in degree `N` as a right dg `degreeZero k A₀`-module with zero
differential. -/
def topCohomDGModule (hT : IsConnective T)
    (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (M : DifferentialGradedModule.{u, u, u} T) (N : ℤ) :
    DifferentialGradedModule.{u, u, u} (DifferentialGradedAlgebra.degreeZero k A₀) :=
  letI : Module A₀ᵐᵒᵖ (topCohom M N) := topCohomModule hT π hπ M N
  let gr : ℤ → Submodule k (topCohom M N) := fun i ↦ if i = N then ⊤ else ⊥
  { M := topCohom M N
    rmodule := inferInstance
    isScalarTower :=
      { smul_assoc := fun r a q ↦ by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          obtain ⟨t, ht, hπt⟩ := hπ.surj_zero a.unop
          have ha : a = MulOpposite.op (π.toAlgebraHom t) := by
            rw [← MulOpposite.op_unop a, hπt]
          have hra : r • a = MulOpposite.op (π.toAlgebraHom (r • t)) := by
            rw [ha, ← MulOpposite.op_smul, map_smul]
          change topCohomSMul hT π hπ M N (r • a) (Submodule.Quotient.mk z) =
            r • topCohomSMul hT π hπ M N a (Submodule.Quotient.mk z)
          rw [hra, ha, topCohomSMul_mk hT π hπ M N (r • t) (Submodule.smul_mem _ r ht) z,
            topCohomSMul_mk hT π hπ M N t ht z, ← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext; apply Subtype.ext
          change MulOpposite.op (r • t) • z.1.1 = r • (MulOpposite.op t • z.1.1)
          rw [MulOpposite.op_smul, smul_assoc] }
    grading := gr
    decomposition :=
      { decompose' := fun q ↦ DirectSum.of (fun i ↦ gr i) N ⟨q, by simp [gr]⟩
        left_inv := fun q ↦ by simp
        right_inv := fun z ↦ by
          induction z using DirectSum.induction_on with
          | zero =>
            change DirectSum.of (fun i ↦ gr i) N 0 = 0
            exact map_zero _
          | of i y =>
            by_cases hi : i = N
            · subst hi; simp
            · have hy0 : y = 0 := Subtype.ext (by simpa [gr, hi] using y.2)
              subst hy0
              change DirectSum.of (fun i ↦ gr i) N
                ⟨DirectSum.coeAddMonoidHom gr (DirectSum.of (fun i ↦ gr i) i 0), by simp [gr]⟩ =
                DirectSum.of (fun i ↦ gr i) i 0
              simp only [map_zero]
              exact map_zero (DirectSum.of (fun i ↦ gr i) N)
          | add z₁ z₂ hz₁ hz₂ =>
            have hadd : (⟨DirectSum.coeAddMonoidHom gr (z₁ + z₂), by simp [gr]⟩ : gr N) =
                ⟨DirectSum.coeAddMonoidHom gr z₁, by simp [gr]⟩ +
                ⟨DirectSum.coeAddMonoidHom gr z₂, by simp [gr]⟩ :=
              Subtype.ext (map_add (DirectSum.coeAddMonoidHom gr) z₁ z₂)
            change DirectSum.of (fun i ↦ gr i) N ⟨DirectSum.coeAddMonoidHom gr (z₁ + z₂), _⟩ = z₁ + z₂
            rw [hadd, map_add]
            exact congrArg₂ (· + ·) hz₁ hz₂ }
    smul_mem := fun n₁ n₂ q a hq ha ↦ by
      by_cases hn2 : n₂ = 0
      · subst hn2
        rw [add_zero]
        by_cases hn1 : n₁ = N
        · simp [gr, hn1]
        · have hq0 : q = 0 := by simpa [gr, hn1] using hq
          subst hq0; simp
      · have ha0 : a = 0 := by simpa [degreeZero, degreeZeroGrading, hn2] using ha
        subst ha0; simp
    d := 0
    d_mem := fun _ _ _ ↦ Submodule.zero_mem _
    d_comp_d := rfl
    leibniz := fun _ _ _ _ _ _ ↦ by simp }

/-- Underlying `k`-linear map of `smartTruncProj`. -/
def smartTruncProjLin (hT : IsConnective T) (M : DifferentialGradedModule.{u, u, u} T) (N : ℤ) :
    (smartTrunc M N hT).M →ₗ[k] topCohom M N where
  toFun x := Submodule.Quotient.mk (p := topCohomB M N) ⟨DirectSum.decompose M.grading x.1 N, by
    have hN := x.2 N
    unfold smartTruncPiece at hN
    simp only [lt_irrefl N, ↓reduceIte] at hN
    exact hN.2⟩
  map_add' x y := by
    rw [← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext; apply Subtype.ext
    change ((DirectSum.decompose M.grading (x.1 + y.1) N : M.grading N) : M.M) =
      ((DirectSum.decompose M.grading x.1 N : M.grading N) : M.M) +
      ((DirectSum.decompose M.grading y.1 N : M.grading N) : M.M)
    rw [DirectSum.decompose_add]; rfl
  map_smul' c x := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1; apply Subtype.ext; apply Subtype.ext
    change ((DirectSum.decompose M.grading (c • x.1) N : M.grading N) : M.M) =
      c • ((DirectSum.decompose M.grading x.1 N : M.grading N) : M.M)
    rw [DirectSum.decompose_smul]; rfl

/-- The canonical projection `τ_{≤ N} M ⟶ (H^N(M)|_T)` concentrated in degree `N`. -/
def smartTruncProj (hT : IsConnective T)
    (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (M : DifferentialGradedModule.{u, u, u} T) (N : ℤ) :
    smartTrunc M N hT ⟶
      restrictScalars π (topCohomDGModule hT π hπ M N) where
  toFun := smartTruncProjLin hT M N
  map_smul := fun x t ↦ by
    classical
    change smartTruncProjLin hT M N (MulOpposite.op t • x) =
      topCohomSMul hT π hπ M N (MulOpposite.op (π.toAlgebraHom t)) (smartTruncProjLin hT M N x)
    induction t using DirectSum.Decomposition.inductionOn T.grading with
    | zero =>
      simp only [map_zero, MulOpposite.op_zero, zero_smul]
      let _ : Module A₀ᵐᵒᵖ (topCohom M N) := topCohomModule hT π hπ M N
      exact (zero_smul A₀ᵐᵒᵖ (smartTruncProjLin hT M N x)).symm
    | add t₁ t₂ h₁ h₂ =>
      rw [MulOpposite.op_add, add_smul, map_add, map_add, MulOpposite.op_add]
      let _ : Module A₀ᵐᵒᵖ (topCohom M N) := topCohomModule hT π hπ M N
      change smartTruncProjLin hT M N _ + smartTruncProjLin hT M N _ =
        (MulOpposite.op (π.toAlgebraHom t₁) + MulOpposite.op (π.toAlgebraHom t₂)) •
          smartTruncProjLin hT M N x
      rw [add_smul, h₁, h₂]; rfl
    | @homogeneous r t =>
      by_cases hr : r = 0
      · subst hr
        dsimp only [smartTruncProjLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [topCohomSMul_mk hT π hπ M N t.1 t.2]
        congr 1; apply Subtype.ext
        apply Subtype.ext
        exact (show (DirectSum.decompose M.grading (MulOpposite.op t.1 • x.1) N : M.M) =
            MulOpposite.op t.1 • (DirectSum.decompose M.grading x.1 N : M.M) from
          by
            have h := decompose_op_smul M N x.1 t.2
            rw [show N - (0 : ℤ) = N by omega] at h
            exact h)
      · have hπ0 : π.toAlgebraHom t.1 = 0 := by
          have hmem : π.toAlgebraHom t.1 ∈ degreeZeroGrading k A₀ r := π.map_grading r t.1 t.2
          simpa [degreeZeroGrading, hr] using hmem
        rw [hπ0, MulOpposite.op_zero]
        have hrhs : topCohomSMul hT π hπ M N 0 (smartTruncProjLin hT M N x) = 0 :=
          (topCohomModule hT π hπ M N).zero_smul (smartTruncProjLin hT M N x)
        rw [hrhs]
        dsimp only [smartTruncProjLin, LinearMap.coe_mk, AddHom.coe_mk]
        suffices h0 : DirectSum.decompose M.grading (MulOpposite.op t.1 • x.1) N = 0 by
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact (congrArg Subtype.val h0).symm⟩
        by_cases hrpos : 0 < r
        · rw [hT.eq_zero_of_pos hrpos t.2, MulOpposite.op_zero, zero_smul,
            DirectSum.decompose_zero]; rfl
        · have hxi := x.2 (N-r)
          have h0 : (DirectSum.decompose M.grading x.1 (N-r) : M.M) = 0 := by
            simpa [smartTruncPiece, show ¬ N-r < N by omega, show N-r ≠ N by omega] using hxi
          apply Subtype.ext
          rw [decompose_op_smul M N _ t.2, h0, smul_zero]
          rfl
  map_grading := fun i x hx ↦ by
    change _ ∈ if i = N then (⊤ : Submodule k (topCohom M N)) else ⊥
    by_cases hi : i = N
    · simp only [hi, ↓reduceIte]; exact Submodule.mem_top
    · simp only [hi, ↓reduceIte]
      have hmem : x.1 ∈ M.grading i := smartTruncPiece_le_grading M N i hx
      have h0 : DirectSum.decompose M.grading x.1 N = 0 := by
        rw [DirectSum.decompose_of_mem M.grading hmem, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)]
      change Submodule.Quotient.mk (p := topCohomB M N) _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨0, Submodule.zero_mem _, by simp [h0]⟩
  map_d := LinearMap.ext fun x ↦ by
    classical
    change Submodule.Quotient.mk (p := topCohomB M N)
      ⟨DirectSum.decompose M.grading (M.d x.1) N, _⟩ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨((DirectSum.decompose M.grading x.1 (N - 1) : M.grading (N - 1)) : M.M),
      (DirectSum.decompose M.grading x.1 (N - 1)).2, ?_⟩
    change M.d _ = ((DirectSum.decompose M.grading (M.d x.1) N : M.grading N) : M.M)
    exact (decompose_d M N x.1).symm

/-- **Connective bounded-above acyclicity detection (Part 2):**
If `T` is connective, `π : T ⟶ degreeZero k A₀` is an `H⁰`-quotient, and `M` is a right dg
`T`-module bounded above in cohomology whose derived base change `M ⊗_T^L A₀` is zero in
`D(degreeZero k A₀)`, then `M` is acyclic (i.e. zero in `D(T)`). -/
theorem isZero_of_derivedTensor_regular_isZero (hT : IsConnective T)
    (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    (M : DifferentialGradedModule.{u, u, u} T)
    (hbdd : ∃ B : ℤ, ∀ i : ℤ, B < i → M.toCochainComplex.ExactAt i)
    (hzero : IsZero ((derivedTensorFunctor (regular π)).obj
      ((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj M))) :
    IsZero ((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj M) := by
  by_contra hnz
  have hnotacyc : ¬ M.toCochainComplex.Acyclic := fun hacyc ↦ hnz <| by
    have hmem : (acyclic' T) ((toHomotopyCategory T).obj M) := hacyc
    rw [← localization_kernel_eq_acyclic' T] at hmem
    exact hmem
  have hex_nz : ∃ i : ℤ, ¬ M.toCochainComplex.ExactAt i := by
    by_contra hall
    push Not at hall
    exact hnotacyc hall
  obtain ⟨B, hB⟩ := hbdd
  have hleB : ∀ i : ℤ, ¬ M.toCochainComplex.ExactAt i → i ≤ B := by
    intro i hi
    by_contra hgt
    exact hi (hB i (by omega))
  obtain ⟨N, hN_nz, hN_max⟩ := Int.exists_greatest_of_bdd ⟨B, hleB⟩ hex_nz
  have hvan : ∀ i : ℤ, N < i → M.toCochainComplex.ExactAt i := by
    intro i hi
    by_contra hnot
    have := hN_max i hnot
    omega
  have hqi : QuasiIso ((forgetToCochainComplex T).map (smartTruncIncl M N hT)) :=
    quasiIso_smartTruncIncl M N hT hvan
  have hqi_iso : IsIso ((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).map
      (smartTruncIncl M N hT)) :=
    (isIso_q_map_toHomotopyCategory_map_iff T (smartTruncIncl M N hT)).2 hqi
  let E := topCohomDGModule hT π hπ M N
  let q := smartTruncProj hT π hπ M N
  have hnext_rel : N + 1 = (ComplexShape.up ℤ).next N := (ComplexShape.next_eq' _ rfl).symm
  have hprev_rel : (ComplexShape.up ℤ).prev N + 1 = N := by
    rw [ComplexShape.prev_eq' _ (show (N - 1) + 1 = N by omega)]; omega
  have hq_nz_hom : HomologicalComplex.homologyMap ((forgetToCochainComplex T).map q) N ≠ 0 := by
    intro h0
    rw [exactAt_toCochainComplex_iff] at hN_nz
    push Not at hN_nz
    obtain ⟨x, hx, hdx, hnotB⟩ := hN_nz
    let S₁ := (smartTrunc M N hT).toCochainComplex.sc N
    let S₂ := (restrictScalars π E).toCochainComplex.sc N
    have hx_piece : x ∈ smartTruncPiece M N N := by
      unfold smartTruncPiece
      simp only [lt_irrefl N, ↓reduceIte]
      exact ⟨hx, hdx⟩
    let z₁ : LinearMap.ker S₁.g.hom :=
      ⟨(⟨⟨x, mem_smartTruncSubmodule_of_mem_piece M N hx_piece⟩, hx_piece⟩ :
          (smartTrunc M N hT).grading N), by
        change ((smartTrunc M N hT).toCochainComplex.d N ((ComplexShape.up ℤ).next N) _ :
          (smartTrunc M N hT).grading ((ComplexShape.up ℤ).next N)) = 0
        apply Subtype.ext; apply Subtype.ext
        have hval := toCochainComplex_d_val (smartTrunc M N hT) hnext_rel
          (⟨⟨x, mem_smartTruncSubmodule_of_mem_piece M N hx_piece⟩, hx_piece⟩ :
            (smartTrunc M N hT).grading N)
        exact (congrArg Subtype.val hval).trans hdx⟩
    let f : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) _ N).map
      ((forgetToCochainComplex T).map q)
    have hmap0 : ShortComplex.homologyMap f (S₁.homologyπ (S₁.moduleCatCyclesIso.inv z₁)) = 0 := by
      change (HomologicalComplex.homologyMap ((forgetToCochainComplex T).map q) N) _ = 0
      rw [h0]; rfl
    have h2 : S₂.moduleCatHomologyIso.hom
        (ShortComplex.homologyMap f (S₁.homologyπ (S₁.moduleCatCyclesIso.inv z₁))) = 0 := by
      rw [hmap0, map_zero]
    rw [moduleCat_homologyMap_homologyπ f, ShortComplex.π_moduleCatCyclesIso_hom_apply] at h2
    have h4 : cochainElemVal (restrictScalars π E) N
        (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap f (S₁.moduleCatCyclesIso.inv z₁))).1 =
        (Submodule.Quotient.mk (p := topCohomB M N) ⟨⟨x, hx⟩, hdx⟩ : topCohom M N) := by
      rw [moduleCatCyclesIso_cyclesMap_val f z₁]
      change Submodule.Quotient.mk (p := topCohomB M N)
        ⟨DirectSum.decompose M.grading x N, _⟩ = _
      congr 1; apply Subtype.ext; apply Subtype.ext
      change ((DirectSum.decompose M.grading x N : M.grading N) : M.M) = x
      rw [DirectSum.decompose_of_mem M.grading hx, DirectSum.of_eq_same]
    change Submodule.Quotient.mk _ = 0 at h2
    rw [Submodule.Quotient.mk_eq_zero] at h2
    obtain ⟨y, hy⟩ := h2
    have hy0 : cochainElemVal (restrictScalars π E) N
        (S₂.moduleCatCyclesIso.hom (ShortComplex.cyclesMap f (S₁.moduleCatCyclesIso.inv z₁))).1 =
        (0 : topCohom M N) := by
      have hval := congrArg (fun u : LinearMap.ker S₂.g.hom ↦
        cochainElemVal (restrictScalars π E) N u.1) hy
      have hd0 : cochainElemVal (restrictScalars π E) N
          ((restrictScalars π E).toCochainComplex.d ((ComplexShape.up ℤ).prev N) N y) =
          (0 : topCohom M N) := by
        rw [toCochainComplex_d_val (restrictScalars π E) hprev_rel]
        rfl
      exact hval.symm.trans hd0
    have hmk0 : Submodule.Quotient.mk (p := topCohomB M N) ⟨⟨x, hx⟩, hdx⟩ = 0 :=
      h4.symm.trans hy0
    rw [Submodule.Quotient.mk_eq_zero] at hmk0
    obtain ⟨w, hw, hdw⟩ := hmk0
    exact hnotB w hw hdw
  have hq_nz_D : (toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).map q ≠ 0 := by
    intro hq0
    apply hq_nz_hom
    have : (degreeZeroCohomologyOnLocalization' T).IsHomological := by
      have : (quasiIsomorphisms' T).Q.mapArrow.EssSurj :=
        Localization.essSurj_mapArrow (quasiIsomorphisms' T).Q (quasiIsomorphisms' T)
      have : (degreeZeroCohomologyOnHomotopy' T).IsHomological :=
        degreeZeroHomologyOnHomotopy_isHomological T
      exact Functor.isHomological_of_localization (quasiIsomorphisms' T).Q
        (degreeZeroCohomologyOnLocalization' T)
        (degreeZeroCohomologyOnHomotopy' T) (degreeZeroCohomologyOnLocalizationIso' T)
    have hshift0 : ((degreeZeroCohomologyOnLocalization' T).map
        (((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).map q)⟦N⟧')) = 0 := by
      rw [hq0, Functor.map_zero, Functor.map_zero]
    let eQ := (quasiIsomorphisms' T).Q.commShiftIso N
    let eLoc := degreeZeroCohomologyOnLocalizationIso' T
    let eH := homologyShiftFactorsIso T N
    have h1 : (degreeZeroCohomologyOnLocalization' T).map
        ((quasiIsomorphisms' T).Q.map (((toHomotopyCategory T).map q)⟦N⟧')) = 0 := by
      have hnat := eQ.hom.naturality ((toHomotopyCategory T).map q)
      have h2 := congrArg (degreeZeroCohomologyOnLocalization' T).map hnat
      simp only [Functor.map_comp, Functor.comp_map] at h2
      have h3 : (degreeZeroCohomologyOnLocalization' T).map
          (((quasiIsomorphisms' T).Q.map ((toHomotopyCategory T).map q))⟦N⟧') = 0 := hshift0
      rw [h3, comp_zero] at h2
      exact (cancel_mono ((degreeZeroCohomologyOnLocalization' T).map
        (eQ.hom.app ((toHomotopyCategory T).obj (restrictScalars π E))))).mp (by simpa using h2)
    have h2 : (degreeZeroHomologyOnHomotopy T).map (((toHomotopyCategory T).map q)⟦N⟧') = 0 := by
      have hnat := eLoc.hom.naturality (((toHomotopyCategory T).map q)⟦N⟧')
      simp only [Functor.comp_map, h1, zero_comp] at hnat
      have hnat' : eLoc.hom.app (((toHomotopyCategory T).obj (smartTrunc M N hT))⟦N⟧) ≫
          (degreeZeroHomologyOnHomotopy T).map (((toHomotopyCategory T).map q)⟦N⟧') =
          eLoc.hom.app (((toHomotopyCategory T).obj (smartTrunc M N hT))⟦N⟧) ≫ 0 := by
        rw [comp_zero]; exact hnat.symm
      exact (cancel_epi (eLoc.hom.app (((toHomotopyCategory T).obj (smartTrunc M N hT))⟦N⟧))).mp hnat'
    have hnat := eH.hom.naturality q
    simp only [Functor.comp_map, h2, zero_comp] at hnat
    have hnat' : eH.hom.app (smartTrunc M N hT) ≫
        HomologicalComplex.homologyMap ((forgetToCochainComplex T).map q) N =
        eH.hom.app (smartTrunc M N hT) ≫ 0 := by
      rw [comp_zero]; exact hnat.symm
    exact (cancel_epi (eH.hom.app (smartTrunc M N hT))).mp hnat'
  let D_M := (toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj M
  let D_E := (toHomotopyCategory (degreeZero k A₀) ⋙ (quasiIsomorphisms' (degreeZero k A₀)).Q).obj E
  let eRes : (derivedRestriction π).obj D_E ≅
      (toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj (restrictScalars π E) :=
    ((derivedRestrictionFactorization π).app ((toHomotopyCategory (degreeZero k A₀)).obj E)) ≪≫
      (quasiIsomorphisms' T).Q.mapIso ((restrictScalarsHomotopyFunctorIso π).app E)
  let φ : D_M ⟶ (derivedRestriction π).obj D_E :=
    inv ((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).map (smartTruncIncl M N hT)) ≫
      (toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).map q ≫ eRes.inv
  have hφ_nz : φ ≠ 0 := by
    intro h0
    apply hq_nz_D
    have h1 := congrArg (fun f ↦
      (toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).map (smartTruncIncl M N hT) ≫ f ≫ eRes.hom) h0
    simpa [φ] using h1
  have hzero_hom : φ = 0 := by
    let eAdj := (derivedTensorFunctor_adj_derivedRestriction π).homEquiv D_M D_E
    have hleft : eAdj.symm φ = 0 := hzero.eq_of_src _ _
    have h0 : eAdj.symm 0 = 0 := by
      change (derivedTensorFunctor (regular π)).map (0 : D_M ⟶ (derivedRestriction π).obj D_E) ≫
        (derivedTensorFunctor_adj_derivedRestriction π).counit.app D_E = 0
      simp
    exact eAdj.symm.injective (hleft.trans h0.symm)
  exact hφ_nz hzero_hom

/-- **Connective bounded-above quasi-isomorphism detection (Part 2):**
A morphism `f : M₁ ⟶ M₂` between bounded-above right dg `T`-modules is a quasi-isomorphism if
`(derivedTensorFunctor (regular π)).map (Q f)` is an isomorphism in `D(degreeZero k A₀)`. -/
theorem quasiIso_of_derivedTensor_regular_isIso (hT : IsConnective T)
    (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π)
    {M₁ M₂ : DifferentialGradedModule.{u, u, u} T} (f : M₁ ⟶ M₂)
    (hbdd₁ : ∃ B₁ : ℤ, ∀ i : ℤ, B₁ < i → M₁.toCochainComplex.ExactAt i)
    (hbdd₂ : ∃ B₂ : ℤ, ∀ i : ℤ, B₂ < i → M₂.toCochainComplex.ExactAt i)
    (hiso : IsIso ((derivedTensorFunctor (regular π)).map
      ((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).map f))) :
    QuasiIso ((forgetToCochainComplex T).map f) := by
  rw [← isIso_q_map_toHomotopyCategory_map_iff T f]
  obtain ⟨Z, g, k_mor, hdist⟩ :=
    distinguished_cocone_triangle ((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).map f)
  have : ((quasiIsomorphisms' T).Q).EssSurj :=
    Localization.essSurj (quasiIsomorphisms' T).Q (quasiIsomorphisms' T)
  let X := ((quasiIsomorphisms' T).Q).objPreimage Z
  let C : DifferentialGradedModule.{u, u, u} T := X.as
  let eC : (toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj C ≅ Z :=
    ((quasiIsomorphisms' T).Q).objObjPreimageIso Z
  obtain ⟨B₁, hB₁⟩ := hbdd₁
  obtain ⟨B₂, hB₂⟩ := hbdd₂
  have hbddC : ∃ B : ℤ, ∀ i : ℤ, B < i → C.toCochainComplex.ExactAt i := by
    refine ⟨max B₁ B₂, fun i hi ↦ ?_⟩
    let H := degreeZeroCohomologyOnLocalization' T
    have hM₂ : IsZero (H.obj (((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj M₂)⟦i⟧)) := by
      have h1 := (hB₂ i (by omega)).isZero_homology
      exact h1.of_iso ((H.mapIso
        (((quasiIsomorphisms' T).Q.commShiftIso i).app ((toHomotopyCategory T).obj M₂))).symm ≪≫
        ((degreeZeroCohomologyOnLocalizationIso' T).app (((toHomotopyCategory T).obj M₂)⟦i⟧)) ≪≫
        ((homologyShiftFactorsIso T i).app M₂))
    have hM₁ : IsZero (H.obj ((((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj M₁)⟦(1 : ℤ)⟧)⟦i⟧)) := by
      have h1 := (hB₁ (i + 1) (by omega)).isZero_homology
      let eShift : (((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj M₁)⟦(1 : ℤ)⟧)⟦i⟧ ≅
          ((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj M₁)⟦i + 1⟧ :=
        (shiftFunctorAdd' (derivedCategory' T) 1 i (i + 1) (by omega)).symm.app _
      exact h1.of_iso ((H.mapIso eShift) ≪≫
        (H.mapIso (((quasiIsomorphisms' T).Q.commShiftIso (i + 1)).app
          ((toHomotopyCategory T).obj M₁))).symm ≪≫
        ((degreeZeroCohomologyOnLocalizationIso' T).app (((toHomotopyCategory T).obj M₁)⟦i + 1⟧)) ≪≫
        ((homologyShiftFactorsIso T (i + 1)).app M₁))
    have hrot := rot_of_distTriang _ hdist
    have : H.IsHomological := by
      have : (quasiIsomorphisms' T).Q.mapArrow.EssSurj :=
        Localization.essSurj_mapArrow (quasiIsomorphisms' T).Q (quasiIsomorphisms' T)
      have : (degreeZeroCohomologyOnHomotopy' T).IsHomological :=
        degreeZeroHomologyOnHomotopy_isHomological T
      exact Functor.isHomological_of_localization (quasiIsomorphisms' T).Q H
        (degreeZeroCohomologyOnHomotopy' T) (degreeZeroCohomologyOnLocalizationIso' T)
    have : (CategoryTheory.shiftFunctor (derivedCategory' T) i ⋙ H).IsHomological :=
      Functor.isHomological_shiftFunctor_comp H i
    have hex := (CategoryTheory.shiftFunctor (derivedCategory' T) i ⋙ H).map_distinguished_exact
      _ hrot
    have hZ0 : IsZero (H.obj (Z⟦i⟧)) :=
      hex.isZero_X₂ (hM₂.eq_of_src _ _) (hM₁.eq_of_tgt _ _)
    have hC0 : IsZero (H.obj (((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj C)⟦i⟧)) :=
      hZ0.of_iso (H.mapIso ((CategoryTheory.shiftFunctor (derivedCategory' T) i).mapIso eC))
    have hChom : IsZero (C.toCochainComplex.homology i) :=
      hC0.of_iso (((homologyShiftFactorsIso T i).app C).symm ≪≫
        ((degreeZeroCohomologyOnLocalizationIso' T).app (((toHomotopyCategory T).obj C)⟦i⟧)).symm ≪≫
        (H.mapIso (((quasiIsomorphisms' T).Q.commShiftIso i).app ((toHomotopyCategory T).obj C))))
    exact (HomologicalComplex.exactAt_iff_isZero_homology C.toCochainComplex i).2 hChom
  have hdistF := (derivedTensorFunctor (regular π)).map_distinguished _ hdist
  have hZF : IsZero ((derivedTensorFunctor (regular π)).obj Z) :=
    ((derivedTensorFunctor (regular π)).mapTriangle.obj _).isZero₃_of_isIso₁ hdistF hiso
  have hCF : IsZero ((derivedTensorFunctor (regular π)).obj
      ((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj C)) :=
    hZF.of_iso ((derivedTensorFunctor (regular π)).mapIso eC)
  have hC0 : IsZero ((toHomotopyCategory T ⋙ (quasiIsomorphisms' T).Q).obj C) :=
    isZero_of_derivedTensor_regular_isZero hT π hπ C hbddC hCF
  have hZ0 : IsZero Z := hC0.of_iso eC.symm
  exact (Triangle.isZero₃_iff_isIso₁ _ hdist).1 hZ0

/-! #### Opposite algebra connectivity and `H⁰`-quotient -/

/-- The graded opposite of a connective dg `k`-algebra is connective. -/
lemma isConnective_oppAlgebra {T : DifferentialGradedAlgebra.{u, u} k} (hT : IsConnective T) :
    IsConnective (oppAlgebra T) := by
  intro n hn
  rw [Submodule.eq_bot_iff]
  intro a ha
  have hmem : (DifferentialGradedAlgebra.opposite k T).equiv a ∈ T.grading n :=
    ((DifferentialGradedAlgebra.opposite k T).mem_grading_iff n a).mp ha
  have h0 : (DifferentialGradedAlgebra.opposite k T).equiv a = 0 := hT.eq_zero_of_pos hn hmem
  exact (DifferentialGradedAlgebra.opposite k T).equiv.injective (h0.trans (map_zero _).symm)

/-- The opposite DGA homomorphism `π^{opp} : oppAlgebra T ⟶ degreeZero k A₀ᵐᵒᵖ` induced by
`π : T ⟶ degreeZero k A₀`. -/
def oppH0QuotHom (_ : IsConnective T)
    (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) :
    (oppAlgebra T).Hom (DifferentialGradedAlgebra.degreeZero k A₀ᵐᵒᵖ) where
  toAlgebraHom :=
    { toFun := fun a ↦ MulOpposite.op (π.toAlgebraHom ((DifferentialGradedAlgebra.opposite k T).equiv a))
      map_one' := by
        have h1 : (DifferentialGradedAlgebra.opposite k T).equiv (1 : (oppAlgebra T).A) = 1 :=
          (DifferentialGradedAlgebra.opposite k T).map_one
        rw [h1, map_one, MulOpposite.op_one]
      map_mul' := fun a b ↦ by
        induction a using DirectSum.Decomposition.inductionOn (oppAlgebra T).grading with
        | zero => simp
        | add a₁ a₂ h₁ h₂ =>
          simp only [add_mul, map_add, MulOpposite.op_add] at h₁ h₂ ⊢
          rw [h₁, h₂]
        | @homogeneous p a =>
          induction b using DirectSum.Decomposition.inductionOn (oppAlgebra T).grading with
          | zero => simp
          | add b₁ b₂ h₁ h₂ =>
            simp only [mul_add, map_add, MulOpposite.op_add] at h₁ h₂ ⊢
            rw [h₁, h₂]
          | @homogeneous q b =>
            have hmul := (DifferentialGradedAlgebra.opposite k T).map_mul_of_mem p q a.1 b.1 a.2 b.2
            have haT : (DifferentialGradedAlgebra.opposite k T).equiv a.1 ∈ T.grading p :=
              ((DifferentialGradedAlgebra.opposite k T).mem_grading_iff p a.1).mp a.2
            have hbT : (DifferentialGradedAlgebra.opposite k T).equiv b.1 ∈ T.grading q :=
              ((DifferentialGradedAlgebra.opposite k T).mem_grading_iff q b.1).mp b.2
            by_cases hp : p = 0
            · subst hp
              by_cases hq : q = 0
              · subst hq
                rw [hmul]
                simp [map_mul, MulOpposite.op_mul]
              · have hb0 : π.toAlgebraHom ((DifferentialGradedAlgebra.opposite k T).equiv b.1) = 0 := by
                  have h := π.map_grading q _ hbT
                  simpa [degreeZeroGrading, hq] using h
                simp [hmul, map_mul, hb0]
            · have ha0 : π.toAlgebraHom ((DifferentialGradedAlgebra.opposite k T).equiv a.1) = 0 := by
                have h := π.map_grading p _ haT
                simpa [degreeZeroGrading, hp] using h
              simp [hmul, Units.smul_def, map_mul, ha0]
      map_zero' := by simp
      map_add' := fun a b ↦ by simp
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul,
          (DifferentialGradedAlgebra.opposite k T).map_one, map_smul, map_one, MulOpposite.op_smul,
          MulOpposite.op_one, Algebra.algebraMap_eq_smul_one] }
  map_grading := fun n a ha ↦ by
    by_cases hn : n = 0
    · subst hn; simp [degreeZero, degreeZeroGrading]
    · have haT : (DifferentialGradedAlgebra.opposite k T).equiv a ∈ T.grading n :=
        ((DifferentialGradedAlgebra.opposite k T).mem_grading_iff n a).mp ha
      have h0 : π.toAlgebraHom ((DifferentialGradedAlgebra.opposite k T).equiv a) = 0 := by
        have h := π.map_grading n _ haT
        simpa [degreeZeroGrading, hn] using h
      change MulOpposite.op (π.toAlgebraHom ((DifferentialGradedAlgebra.opposite k T).equiv a)) ∈
        degreeZeroGrading k A₀ᵐᵒᵖ n
      rw [h0, MulOpposite.op_zero]
      exact Submodule.zero_mem _
  map_d := fun a ↦ by
    change MulOpposite.op (π.toAlgebraHom
      ((DifferentialGradedAlgebra.opposite k T).equiv ((oppAlgebra T).d a))) = 0
    rw [(DifferentialGradedAlgebra.opposite k T).map_d a, π.map_d]
    rfl

lemma isH0Quotient_oppH0QuotHom (hT : IsConnective T)
    (π : T.Hom (DifferentialGradedAlgebra.degreeZero k A₀)) (hπ : IsH0Quotient π) :
    IsH0Quotient (oppH0QuotHom hT π) where
  surj_zero a := by
    obtain ⟨t, ht, hπt⟩ := hπ.surj_zero a.unop
    refine ⟨(DifferentialGradedAlgebra.opposite k T).equiv.symm t,
      ((DifferentialGradedAlgebra.opposite k T).mem_grading_iff 0 _).mpr (by simpa using ht), ?_⟩
    change MulOpposite.op (π.toAlgebraHom ((DifferentialGradedAlgebra.opposite k T).equiv
      ((DifferentialGradedAlgebra.opposite k T).equiv.symm t))) = a
    rw [LinearEquiv.apply_symm_apply, hπt, MulOpposite.op_unop]
  ker_zero a ha h0 := by
    have h0' : π.toAlgebraHom ((DifferentialGradedAlgebra.opposite k T).equiv a) = 0 :=
      MulOpposite.op_injective (by simpa [oppH0QuotHom] using h0)
    have haT : (DifferentialGradedAlgebra.opposite k T).equiv a ∈ T.grading 0 :=
      ((DifferentialGradedAlgebra.opposite k T).mem_grading_iff 0 a).mp ha
    obtain ⟨s, hs, hds⟩ := hπ.ker_zero _ haT h0'
    refine ⟨(DifferentialGradedAlgebra.opposite k T).equiv.symm s,
      ((DifferentialGradedAlgebra.opposite k T).mem_grading_iff (-1) _).mpr (by simpa using hs), ?_⟩
    apply (DifferentialGradedAlgebra.opposite k T).equiv.injective
    rw [(DifferentialGradedAlgebra.opposite k T).map_d, LinearEquiv.apply_symm_apply, hds]

end ConnectiveDetection

end ConnectiveReduction


end GorensteinSymmetry.Part23
