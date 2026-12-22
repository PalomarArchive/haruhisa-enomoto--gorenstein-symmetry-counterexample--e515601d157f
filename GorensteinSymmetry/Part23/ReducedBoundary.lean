module

public import GorensteinSymmetry.Part23.ReducedFoxDerivative
public import GorensteinSymmetry.Part23.PathRightIdeals

/-! # Degree minus one cycles with zero reduced derivative

Let `π` be an `H⁰` quotient of a free graded quiver dg algebra and write `I`
for the degree-zero part of its kernel and `M` for the degree minus one part.
A degree minus one cycle with zero reduced derivative is a boundary.

The reduced derivative vanishes exactly when the element lies in `IM + MI`.
The relation `m i = (dm) m' - d(m m')` for `i = dm'` moves the second part into
the first up to boundaries. A right basis of `I` from `PathRightIdeals` then
writes a cycle of `IM` as `∑ x_j N_j` with cycles `N_j`, which is the
differential of `∑ m_j N_j` for `dm_j = x_j`. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra DifferentialGradedModule
open scoped TensorProduct

universe u

namespace FoxReduction

section Words

variable {k : Type u} [Field k] {T : FreeGradedQuiverDGA k}

lemma cut_deg : ∀ {u w : T.V} (p : GPath T.toFreeGradedQuiver u w),
    ∀ c ∈ CellPathCut.ofPath p, c.leftPath.deg + T.deg c.g + c.rightPath.deg = p.deg := by
  intro u w p
  induction p with
  | nil v => intro c hc; simp [CellPathCut.ofPath] at hc
  | cons g p ih =>
    intro c hc
    simp only [CellPathCut.ofPath, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨c', hc', rfl⟩
    · simp
    · have := ih c' hc'
      simp only [CellPathCut.prepend, GPath.deg_cons]
      linarith

/-- Multiplication with a generator placed in the middle. -/
def foxMul (g : T.G) :
    PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver →ₗ[k]
      PathAlg k T.toFreeGradedQuiver :=
  (LinearMap.mul' k _).comp (TensorProduct.map (LinearMap.mulRight k (PathAlg.gen g)) LinearMap.id)

lemma foxMul_tmul (g : T.G) (a b : PathAlg k T.toFreeGradedQuiver) :
    foxMul g (a ⊗ₜ b) = a * PathAlg.gen g * b := by
  simp [foxMul]

lemma foxMul_mulLeft (g : T.G) (x : PathAlg k T.toFreeGradedQuiver)
    (t : PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver) :
    foxMul g (TensorProduct.map (LinearMap.mulLeft k x) LinearMap.id t) = x * foxMul g t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [foxMul_tmul, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]

/-- The generators of degree minus one. -/
def negOneGens : Finset T.G := Finset.univ.filter fun g ↦ T.deg g = -1

lemma cutTensor_prepend (g g' : T.G) {w : T.V}
    (c : CellPathCut T.toFreeGradedQuiver (T.tgt g) w) :
    cutTensor (k := k) g' (c.prepend g) =
      TensorProduct.map (LinearMap.mulLeft k (PathAlg.gen g)) LinearMap.id (cutTensor g' c) := by
  unfold cutTensor
  simp only [CellPathCut.prepend]
  by_cases h : c.g = g'
  · simp [h, PathAlg.gen_mul_ofPath]
  · simp [h]

lemma sum_foxMul_cuts : ∀ {u w : T.V} (p : GPath T.toFreeGradedQuiver u w), -1 ≤ p.deg →
    ∑ g ∈ negOneGens (T := T), foxMul (k := k) g (((CellPathCut.ofPath p).map (cutTensor g)).sum) =
      if p.deg = 0 then 0 else PathAlg.ofPath p := by
  intro u w p
  induction p with
  | nil v =>
    intro _
    simp [CellPathCut.ofPath]
  | cons g p ih =>
    intro hdeg
    simp only [GPath.deg_cons] at hdeg
    have hg := T.deg_nonpos g
    have hp := p.deg_nonpos
    have hfirst : ∀ g' : T.G, cutTensor (k := k) g' (⟨g, .nil _, p⟩ :
        CellPathCut T.toFreeGradedQuiver (T.src g) _) =
        if g = g' then PathAlg.e (T.src g) ⊗ₜ PathAlg.ofPath p else 0 := fun g' ↦ by
      unfold cutTensor; rfl
    simp only [CellPathCut.ofPath, List.map_cons, List.sum_cons, List.map_map, map_add,
      Finset.sum_add_distrib]
    have hrest : ∀ g' : T.G, ((CellPathCut.ofPath p).map (cutTensor (k := k) g' ∘ CellPathCut.prepend g)).sum =
        TensorProduct.map (LinearMap.mulLeft k (PathAlg.gen g)) LinearMap.id
          (((CellPathCut.ofPath p).map (cutTensor g')).sum) := fun g' ↦ by
      rw [map_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun c _ ↦ cutTensor_prepend g g' c)
    simp only [hrest, foxMul_mulLeft, ← Finset.mul_sum, hfirst]
    by_cases hg1 : T.deg g = -1
    · have hp0 : p.deg = 0 := by omega
      rw [ih (by omega), ite_eq_left hp0, mul_zero, add_zero,
        ite_eq_right (by simp only [GPath.deg_cons]; omega)]
      have hmem : g ∈ negOneGens (T := T) := by simp [negOneGens, hg1]
      simp only [apply_ite (foxMul (k := k) _), map_zero]
      rw [Finset.sum_ite_eq negOneGens g, ite_eq_left hmem, foxMul_tmul,
        PathAlg.e_mul_of_mem_corner (PathAlg.gen_mem_corner g), PathAlg.gen_mul_ofPath]
    · have hg0 : T.deg g = 0 := by omega
      have hz : ∑ g' ∈ negOneGens (T := T),
          foxMul (k := k) g' (if g = g' then PathAlg.e (T.src g) ⊗ₜ PathAlg.ofPath p else 0) = 0 := by
        refine Finset.sum_eq_zero fun g' hg' ↦ ?_
        have : g ≠ g' := by
          rintro rfl
          simp [negOneGens] at hg'
          exact hg1 hg'
        rw [ite_eq_right this, map_zero]
      rw [hz, zero_add, ih (by omega)]
      by_cases hp0 : p.deg = 0
      · rw [ite_eq_left hp0, ite_eq_left (by simp only [GPath.deg_cons]; omega), mul_zero]
      · rw [ite_eq_right hp0, ite_eq_right (by simp only [GPath.deg_cons]; omega), PathAlg.gen_mul_ofPath]

/-- A degree minus one element is recovered from its Fox derivatives at the
generators of degree minus one. -/
lemma eq_sum_foxMul {z : PathAlg k T.toFreeGradedQuiver} (hz : z ∈ PathAlg.grading (-1)) :
    z = ∑ g ∈ negOneGens (T := T), foxMul g (fox g z) := by
  conv_lhs => rw [← PathAlg.sum_coeff_smul_ofWord z]
  conv_rhs => rw [← PathAlg.sum_coeff_smul_ofWord z]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [← Finset.smul_sum]
  congr 1
  have hdeg := hz w (Finsupp.mem_support_iff.mp hw)
  rcases w with ⟨u, v, p⟩
  simp only [fox, PathAlg.liftWord_ofWord]
  rw [sum_foxMul_cuts p (by simp only at hdeg; omega), ite_eq_right (by simp only at hdeg; omega)]
  rfl

/-- Projecting both factors to degree zero and to the generator corners. -/
def cutProj (g : T.G) :
    PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver →ₗ[k]
      PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver :=
  TensorProduct.map ((LinearMap.mulRight k (PathAlg.e (T.src g))).comp proj0)
    ((LinearMap.mulLeft k (PathAlg.e (T.tgt g))).comp proj0)

lemma cutProj_tmul (g : T.G) (a b : PathAlg k T.toFreeGradedQuiver) :
    cutProj g (a ⊗ₜ b) = (proj0 a * PathAlg.e (T.src g)) ⊗ₜ (PathAlg.e (T.tgt g) * proj0 b) := by
  simp [cutProj]

lemma cutProj_fox {z : PathAlg k T.toFreeGradedQuiver} (hz : z ∈ PathAlg.grading (-1))
    {g : T.G} (hg : T.deg g = -1) : cutProj g (fox g z) = fox g z := by
  conv_lhs => rw [← PathAlg.sum_coeff_smul_ofWord z]
  conv_rhs => rw [← PathAlg.sum_coeff_smul_ofWord z]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  congr 1
  have hdeg := hz w (Finsupp.mem_support_iff.mp hw)
  rcases w with ⟨u, v, p⟩
  simp only [fox, PathAlg.liftWord_ofWord, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun c hc ↦ ?_)
  simp only [Function.comp_apply, cutTensor]
  split_ifs with h
  · subst h
    have hcd := cut_deg p c hc
    simp only at hdeg
    have hl := c.leftPath.deg_nonpos
    have hr := c.rightPath.deg_nonpos
    rw [cutProj_tmul, proj0_of_mem_zero, proj0_of_mem_zero,
      PathAlg.mul_e_of_mem_corner (PathAlg.ofPath_mem_corner _),
      PathAlg.e_mul_of_mem_corner (PathAlg.ofPath_mem_corner _)]
    · have := PathAlg.ofPath_mem_grading (k := k) c.rightPath
      rwa [show c.rightPath.deg = 0 by omega] at this
    · have := PathAlg.ofPath_mem_grading (k := k) c.leftPath
      rwa [show c.leftPath.deg = 0 by omega] at this
  · rw [map_zero]

end Words

variable {k : Type u} [Field k] {T : FreeGradedQuiverDGA k} {A : Type u} [Ring A] [Algebra k A]
variable {π : T.toDGA.Hom (degreeZero k A)}

lemma envCoeff_foxDelta_foxMul {g : T.G} (hg : T.deg g = -1) (g₀ : T.G)
    (t : PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver) :
    cellEnvelopeCoefficient k (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)
      (Sum.inr ⟨g₀, PUnit.unit, PUnit.unit⟩) (foxDelta π (foxMul g (cutProj g t))) =
      if g = g₀ then envReduce π (cutProj g t) else 0 := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]
    split_ifs <;> simp
  | tmul a b =>
    have ha : proj0 a * PathAlg.e (T.src g) ∈ PathAlg.grading (k := k) 0 := by
      have := SetLike.mul_mem_graded (proj0_mem a) (PathAlg.e_mem_grading_zero (k := k) (T.src g))
      rwa [add_zero] at this
    have hb : PathAlg.e (T.tgt g) * proj0 b ∈ PathAlg.grading (k := k) 0 := by
      have := SetLike.mul_mem_graded (PathAlg.e_mem_grading_zero (k := k) (T.tgt g)) (proj0_mem b)
      rwa [add_zero] at this
    rw [cutProj_tmul, foxMul_tmul, foxDelta_mul_gen_mul (by omega) ha hb]
    by_cases h : g = g₀
    · subst h
      rw [ite_eq_left rfl, cellEnvelopeCoefficient_cell1]
      simp only [envReduce, TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, MulOpposite.coe_opLinearEquiv, AlgHom.toLinearMap_apply]
      congr 2
      · change πA π (proj0 a * PathAlg.e (T.src g)) * πA π (PathAlg.e (T.src g)) = _
        rw [← map_mul, mul_assoc, PathAlg.e_mul_e, ite_eq_left rfl]
      · change πA π (PathAlg.e (T.tgt g)) * πA π (PathAlg.e (T.tgt g) * proj0 b) = _
        rw [← map_mul, ← mul_assoc, PathAlg.e_mul_e, ite_eq_left rfl]
    · rw [ite_eq_right h, cellEnvelopeCoefficient_cell1_ne]
      intro he
      apply h
      have := congrArg (fun i : CellIdx T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) ↦
        (Sum.elim (fun _ ↦ g₀) (fun x ↦ x.1) i : T.G)) he
      exact this.symm

/-- A degree minus one element with zero reduced derivative has Fox
derivatives vanishing after reduction at every generator of degree minus one. -/
theorem envReduce_fox_eq_zero {z : PathAlg k T.toFreeGradedQuiver}
    (hz : z ∈ PathAlg.grading (-1)) (hδ : foxDelta π z = 0) {g₀ : T.G} (hg₀ : T.deg g₀ = -1) :
    envReduce π (fox g₀ z) = 0 := by
  have h := congrArg (cellEnvelopeCoefficient k (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)
    (Sum.inr ⟨g₀, PUnit.unit, PUnit.unit⟩)) hδ
  rw [map_zero, eq_sum_foxMul hz, map_sum, map_sum] at h
  have hterm : ∀ g ∈ negOneGens (T := T),
      cellEnvelopeCoefficient k (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)
        (Sum.inr ⟨g₀, PUnit.unit, PUnit.unit⟩) (foxDelta π (foxMul g (fox g z))) =
      if g = g₀ then envReduce π (fox g z) else 0 := fun g hg ↦ by
    have hg' : T.deg g = -1 := by simpa [negOneGens] using hg
    conv_lhs => rw [← cutProj_fox hz hg']
    rw [envCoeff_foxDelta_foxMul hg', cutProj_fox hz hg']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h
  have hmem : g₀ ∈ negOneGens (T := T) := by simp [negOneGens, hg₀]
  rwa [ite_eq_left hmem] at h

/-! ### From zero reduced derivative to a boundary -/

omit [Ring A] [Algebra k A] in
lemma d_of_mem_zero {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading 0) :
    T.d x = 0 := by
  have h : T.d x ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (0 + 1) :=
    T.toDGA.d_mem 0 x hx
  rw [zero_add, PathAlg.grading_eq_bot_of_pos (by decide)] at h
  exact h

omit [Ring A] [Algebra k A] in
lemma d_mul_of_mem_zero {x y : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading 0) {n : ℤ}
    (hy : y ∈ PathAlg.grading n) : T.d (x * y) = x * T.d y := by
  have hl : T.d (x * y) = T.d x * y + ((0 : ℤ).negOnePow : ℤ) • (x * T.d y) :=
    T.toDGA.leibniz 0 n x y hx hy
  rw [hl, d_of_mem_zero hx, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

omit [Ring A] [Algebra k A] in
lemma d_mul_of_mem_negOne {x y : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading (-1))
    {n : ℤ} (hy : y ∈ PathAlg.grading n) : T.d (x * y) = T.d x * y - x * T.d y := by
  have hl : T.d (x * y) = T.d x * y + ((-1 : ℤ).negOnePow : ℤ) • (x * T.d y) :=
    T.toDGA.leibniz (-1) n x y hx hy
  rw [hl, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
    sub_eq_add_neg]

variable (π) in
/-- Products of a degree-zero kernel element with a degree minus one element. -/
def kerTimesM : Submodule k (PathAlg k T.toFreeGradedQuiver) :=
  Submodule.span k {z | ∃ i ∈ kerZero π, ∃ m ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-1),
    z = i * m}

variable (π) in
/-- Products of a degree minus one element with a degree-zero kernel element. -/
def mTimesKer : Submodule k (PathAlg k T.toFreeGradedQuiver) :=
  Submodule.span k {z | ∃ m ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-1),
    ∃ i ∈ kerZero π, z = m * i}

variable (T) in
/-- The boundaries of degree minus two elements. -/
def boundaries2 : Submodule k (PathAlg k T.toFreeGradedQuiver) :=
  (PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-2)).map T.d

variable (hπ : IsH0Quotient π)
include hπ

/-- Zero reduced derivative places a degree minus one element in `IM + MI`. -/
theorem mem_sup_of_foxDelta {z : PathAlg k T.toFreeGradedQuiver} (hz : z ∈ PathAlg.grading (-1))
    (hδ : foxDelta π z = 0) : z ∈ kerTimesM π ⊔ mTimesKer π := by
  classical
  let πL : PathAlg k T.toFreeGradedQuiver →ₗ[k] A := (πA π).toLinearMap
  let q : PathAlg k T.toFreeGradedQuiver →ₗ[k] PathAlg k T.toFreeGradedQuiver := proj0
  let P' : PathAlg k T.toFreeGradedQuiver →ₗ[k] PathAlg k T.toFreeGradedQuiver :=
    (sec hπ).comp (πL.comp q)
  let r' : PathAlg k T.toFreeGradedQuiver →ₗ[k] PathAlg k T.toFreeGradedQuiver := q - P'
  have hr' : ∀ x, r' x ∈ kerZero π := fun x ↦ by
    refine ⟨Submodule.sub_mem _ (proj0_mem x) (sec_mem hπ _), ?_⟩
    change πA π (proj0 x - sec hπ (πA π (proj0 x))) = 0
    rw [map_sub, πA_sec, sub_self]
  have hP' : ∀ x, P' x ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) 0 :=
    fun x ↦ sec_mem hπ _
  have hq : ∀ x, q x ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) 0 := proj0_mem
  rw [eq_sum_foxMul hz]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  have hg' : T.deg g = -1 := by simpa [negOneGens] using hg
  have hqX : TensorProduct.map q q (fox g z) = fox g z := by
    have hc : ∀ t, TensorProduct.map q q (cutProj g t) = cutProj g t := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        rw [cutProj_tmul, TensorProduct.map_tmul]
        change proj0 (proj0 a * PathAlg.e (T.src g)) ⊗ₜ[k] proj0 (PathAlg.e (T.tgt g) * proj0 b) = _
        rw [proj0_mul, proj0_mul, proj0_of_mem_zero (proj0_mem a), proj0_of_mem_zero (proj0_mem b),
          proj0_of_mem_zero (PathAlg.e_mem_grading_zero _), proj0_of_mem_zero (PathAlg.e_mem_grading_zero _)]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    rw [← cutProj_fox hz hg', hc]
  have hπX : TensorProduct.map πL πL (fox g z) = 0 := by
    have h : TensorProduct.map πL πL =
        (TensorProduct.map LinearMap.id (MulOpposite.opLinearEquiv k).symm.toLinearMap).comp
          (envReduce π) := TensorProduct.ext' fun a b ↦ by simp [envReduce, πL]
    rw [h, LinearMap.comp_apply, envReduce_fox_eq_zero hz hδ hg', map_zero]
  have hsplit : fox g z = TensorProduct.map r' q (fox g z) + TensorProduct.map P' r' (fox g z) := by
    have h1 : TensorProduct.map q q = TensorProduct.map r' q + TensorProduct.map P' q := by
      rw [← TensorProduct.map_add_left]
      congr 1
      exact (sub_add_cancel q P').symm
    have h2 : TensorProduct.map P' q = TensorProduct.map P' r' + TensorProduct.map P' P' := by
      rw [← TensorProduct.map_add_right]
      congr 1
      exact (sub_add_cancel q P').symm
    have h3 : TensorProduct.map P' P' (fox g z) = 0 := by
      have : TensorProduct.map P' P' = (TensorProduct.map (sec hπ) (sec hπ)).comp
          ((TensorProduct.map πL πL).comp (TensorProduct.map q q)) := by
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
      rw [this, LinearMap.comp_apply, LinearMap.comp_apply, hqX, hπX, map_zero]
    conv_lhs => rw [← hqX, h1, LinearMap.add_apply, h2, LinearMap.add_apply, h3, add_zero]
  rw [hsplit, map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · generalize fox g z = t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul, foxMul_tmul, mul_assoc]
      refine Submodule.subset_span ⟨r' a, hr' a, PathAlg.gen g * q b, ?_, rfl⟩
      have := SetLike.mul_mem_graded (PathAlg.gen_mem_grading (k := k) g) (hq b)
      rwa [hg', add_zero] at this
    | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  · generalize fox g z = t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul, foxMul_tmul]
      refine Submodule.subset_span ⟨P' a * PathAlg.gen g, ?_, r' b, hr' b, rfl⟩
      have := SetLike.mul_mem_graded (hP' a) (PathAlg.gen_mem_grading (k := k) g)
      rwa [hg', zero_add] at this
    | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb

/-- Up to boundaries, `MI` lies in `IM`. -/
theorem mTimesKer_le : mTimesKer π ≤ kerTimesM π ⊔ boundaries2 T := by
  refine Submodule.span_le.mpr ?_
  rintro z ⟨m, hm, i, hi, rfl⟩
  obtain ⟨m', hm', hdm'⟩ : ∃ m' : PathAlg k T.toFreeGradedQuiver,
      m' ∈ PathAlg.grading (-1) ∧ T.d m' = i := hπ.ker_zero i hi.1 hi.2
  have hdm : T.d m ∈ kerZero π := by
    refine ⟨?_, π.map_d m⟩
    have h : T.d m ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-1 + 1) :=
      T.toDGA.d_mem (-1) m hm
    simpa using h
  have hmm : m * m' ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-2) := by
    have := SetLike.mul_mem_graded hm hm'
    simpa using this
  have heq : m * i = T.d m * m' - T.d (m * m') := by
    rw [d_mul_of_mem_negOne hm hm', hdm']
    abel
  rw [SetLike.mem_coe, heq]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨_, hdm, m', hm', rfl⟩))
    (Submodule.mem_sup_right ⟨_, hmm, rfl⟩)

/-- A cycle in `IM` is a boundary. -/
theorem mem_boundaries2_of_kerTimesM {y : PathAlg k T.toFreeGradedQuiver} (hy : y ∈ kerTimesM π)
    (hd : T.d y = 0) : y ∈ boundaries2 T := by
  classical
  obtain ⟨J, _, w, x, hx, hspan, hindep⟩ := PathAlg.exists_rightIdealBasis (kerZero π)
    (fun x hx ↦ hx.1) (fun x hx a ha ↦ ⟨by simpa using SetLike.mul_mem_graded hx.1 ha,
      by rw [map_mul, hx.2, zero_mul]⟩)
  have hrep : ∀ y ∈ kerTimesM π, ∃ N : J → PathAlg k T.toFreeGradedQuiver,
      (∀ j, N j ∈ PathAlg.grading (-1) ∧ PathAlg.e (w j) * N j = N j) ∧ y = ∑ j, x j * N j := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, m, hm, rfl⟩ := hy
      obtain ⟨a, ha, rfl⟩ := hspan i hi
      refine ⟨fun j ↦ a j * m, fun j ↦ ⟨by simpa using SetLike.mul_mem_graded (ha j).1 hm, ?_⟩, ?_⟩
      · rw [← mul_assoc, (ha j).2]
      · rw [Finset.sum_mul]
        simp only [mul_assoc]
    | zero => exact ⟨0, fun j ↦ ⟨Submodule.zero_mem _, mul_zero _⟩, by simp⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨N₁, hN₁, rfl⟩ := h₁
      obtain ⟨N₂, hN₂, rfl⟩ := h₂
      refine ⟨N₁ + N₂, fun j ↦ ⟨Submodule.add_mem _ (hN₁ j).1 (hN₂ j).1, ?_⟩, ?_⟩
      · rw [Pi.add_apply, mul_add, (hN₁ j).2, (hN₂ j).2]
      · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    | smul c y _ h =>
      obtain ⟨N, hN, rfl⟩ := h
      refine ⟨c • N, fun j ↦ ⟨Submodule.smul_mem _ c (hN j).1, ?_⟩, ?_⟩
      · rw [Pi.smul_apply, mul_smul_comm, (hN j).2]
      · simp only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
  obtain ⟨N, hN, rfl⟩ := hrep y hy
  have hdN : ∀ j, T.d (N j) = 0 := by
    refine hindep (fun j ↦ T.d (N j)) (fun j ↦ ⟨?_, ?_⟩) ?_
    · have h : T.d (N j) ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-1 + 1) :=
        T.toDGA.d_mem (-1) (N j) (hN j).1
      simpa using h
    · rw [← d_mul_of_mem_zero (PathAlg.e_mem_grading_zero (w j)) (hN j).1, (hN j).2]
    · rw [map_sum] at hd
      rw [← hd]
      exact Finset.sum_congr rfl fun j _ ↦ (d_mul_of_mem_zero (hx j).1.1 (hN j).1).symm
  have hm : ∀ j, ∃ m : PathAlg k T.toFreeGradedQuiver, m ∈ PathAlg.grading (-1) ∧ T.d m = x j :=
    fun j ↦ hπ.ker_zero (x j) (hx j).1.1 (hx j).1.2
  choose m hm hdm using hm
  refine ⟨∑ j, m j * N j, Submodule.sum_mem _ fun j _ ↦ ?_, ?_⟩
  · simpa using SetLike.mul_mem_graded (hm j) (hN j).1
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [d_mul_of_mem_negOne (hm j) (hN j).1, hdN j, mul_zero, sub_zero, hdm j]

/-- A degree minus one cycle with zero reduced derivative is a boundary. -/
theorem exists_boundary_of_foxDelta {z : PathAlg k T.toFreeGradedQuiver}
    (hz : z ∈ PathAlg.grading (-1)) (hd : T.d z = 0) (hδ : foxDelta π z = 0) :
    ∃ w ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-2), T.d w = z := by
  have h := mem_sup_of_foxDelta hπ hz hδ
  have h' : z ∈ kerTimesM π ⊔ boundaries2 T :=
    (sup_le le_sup_left (mTimesKer_le hπ)) h
  obtain ⟨y, hy, b, hb, rfl⟩ := Submodule.mem_sup.mp h'
  obtain ⟨w₀, hw₀, rfl⟩ := hb
  have hdy : T.d y = 0 := by
    have hdd : T.d (T.d w₀) = 0 := LinearMap.congr_fun T.toDGA.d_comp_d w₀
    rw [map_add, hdd, add_zero] at hd
    exact hd
  obtain ⟨w₁, hw₁, rfl⟩ := mem_boundaries2_of_kerTimesM hπ hy hdy
  exact ⟨w₁ + w₀, Submodule.add_mem _ hw₁ hw₀, map_add _ _ _⟩

end FoxReduction

end GorensteinSymmetry.Part23
