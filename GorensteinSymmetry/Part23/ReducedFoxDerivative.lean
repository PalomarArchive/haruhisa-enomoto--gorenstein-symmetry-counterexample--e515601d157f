module

public import GorensteinSymmetry.Part23.ReducedCutCoefficients

/-! # The reduced derivative of a degree-zero element

Let `π` be an `H⁰` quotient of a free graded quiver dg algebra and write
`I` for the degree-zero part of its kernel. If an element of `I` has zero
reduced derivative, then it lies in the span of the products of two elements
of `I`. The proof reads the derivative with one side reduced through a
telescoping sum. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra DifferentialGradedModule
open scoped TensorProduct

universe u

namespace FoxReduction

section Fox

variable {k : Type u} [Field k] {T : FreeGradedQuiverDGA k}

/-- The degree-zero projection of the path algebra. -/
def proj0 : PathAlg k T.toFreeGradedQuiver →ₗ[k] PathAlg k T.toFreeGradedQuiver :=
  (Submodule.subtype _).comp (H0Alg.projZero (k := k) T.toDGA)

lemma proj0_mem (x : PathAlg k T.toFreeGradedQuiver) : proj0 x ∈ PathAlg.grading (k := k) 0 :=
  (H0Alg.projZero (k := k) T.toDGA x).2

lemma proj0_of_mem_zero {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading 0) :
    proj0 x = x :=
  congrArg Subtype.val (H0Alg.projZero_of_mem_zero (k := k) T.toDGA hx)

lemma proj0_mul (a b : PathAlg k T.toFreeGradedQuiver) :
    proj0 (a * b) = proj0 a * proj0 b :=
  congrArg Subtype.val (H0Alg.projZero_mul (k := k) T.toDGA (isConnective_freeQuiver T) a b)

/-! ### Fox derivatives in the tensor square -/

/-- The left and right outside paths of a cut, recorded at one generator. -/
def cutTensor (g : T.G) {u w : T.V} (c : CellPathCut T.toFreeGradedQuiver u w) :
    PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver :=
  if c.g = g then PathAlg.ofPath c.leftPath ⊗ₜ PathAlg.ofPath c.rightPath else 0

/-- The Fox derivative at one generator, with values in the tensor square. -/
def fox (g : T.G) :
    PathAlg k T.toFreeGradedQuiver →ₗ[k] PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver :=
  PathAlg.liftWord fun w ↦ ((CellPathCut.ofPath w.path).map (cutTensor (k := k) g)).sum

/-- Moving the generator to either side. -/
def foxMu (g : T.G) :
    PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver →ₗ[k]
      PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver :=
  TensorProduct.map (LinearMap.mulRight k (PathAlg.gen g)) LinearMap.id -
    TensorProduct.map LinearMap.id (LinearMap.mulLeft k (PathAlg.gen g))

/-- The telescoping term of one cut. -/
def cutTerm {u w : T.V} (c : CellPathCut T.toFreeGradedQuiver u w) :
    PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver :=
  (PathAlg.ofPath c.leftPath * PathAlg.gen c.g) ⊗ₜ PathAlg.ofPath c.rightPath -
    PathAlg.ofPath c.leftPath ⊗ₜ (PathAlg.gen c.g * PathAlg.ofPath c.rightPath)

lemma sum_foxMu_cutTensor {u w : T.V} (c : CellPathCut T.toFreeGradedQuiver u w) :
    ∑ g : T.G, foxMu g (cutTensor (k := k) g c) = cutTerm c := by
  rw [Finset.sum_eq_single c.g]
  · simp [cutTensor, foxMu, cutTerm]
  · intro g _ hg
    simp [cutTensor, Ne.symm hg]
  · simp

lemma sum_cutTerm : ∀ {u w : T.V} (p : GPath T.toFreeGradedQuiver u w),
    ((CellPathCut.ofPath p).map (cutTerm (k := k))).sum =
      PathAlg.ofPath p ⊗ₜ PathAlg.e w - PathAlg.e u ⊗ₜ PathAlg.ofPath p := by
  intro u w p
  induction p with
  | nil v =>
    change (0 : PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver) = PathAlg.e v ⊗ₜ PathAlg.e v - PathAlg.e v ⊗ₜ PathAlg.e v
    rw [sub_self]
  | @cons w g p ih =>
    simp only [CellPathCut.ofPath, List.map_cons, List.sum_cons, List.map_map]
    have hpre : ∀ c : CellPathCut T.toFreeGradedQuiver (T.tgt g) w,
        cutTerm (k := k) (c.prepend g) =
          TensorProduct.map (LinearMap.mulLeft k (PathAlg.gen g)) LinearMap.id (cutTerm c) := by
      intro c
      simp only [cutTerm, CellPathCut.prepend, map_sub, TensorProduct.map_tmul,
        LinearMap.mulLeft_apply, LinearMap.id_apply, ← PathAlg.gen_mul_ofPath, mul_assoc]
    have hmap : ((CellPathCut.ofPath p).map (cutTerm (k := k) ∘ CellPathCut.prepend g)).sum =
        TensorProduct.map (LinearMap.mulLeft k (PathAlg.gen g)) LinearMap.id
          ((CellPathCut.ofPath p).map (cutTerm (k := k))).sum := by
      rw [map_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun c _ ↦ hpre c)
    rw [hmap, ih]
    have hge : PathAlg.gen (k := k) g * PathAlg.e (T.tgt g) = PathAlg.gen g := by
      simpa [PathAlg.gen, PathWord.genWord] using PathAlg.ofWord_mul_e (k := k) (PathWord.genWord g) (T.tgt g)
    have hel : PathAlg.ofPath (k := k) (GPath.nil (Q := T.toFreeGradedQuiver) (T.src g)) = PathAlg.e (T.src g) := rfl
    have heg : PathAlg.e (k := k) (T.src g) * PathAlg.gen g = PathAlg.gen g := by
      simpa [PathAlg.gen, PathWord.genWord] using PathAlg.e_mul_ofWord (k := k) (T.src g) (PathWord.genWord g)
    simp only [cutTerm, hel, heg, map_sub, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
      LinearMap.id_apply, PathAlg.gen_mul_ofPath, hge]
    abel

/-- Right multiplication by the vertex idempotents, recorded on the right. -/
def foxRho : PathAlg k T.toFreeGradedQuiver →ₗ[k]
    PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver :=
  ∑ v : T.V, ((TensorProduct.mk k _ _).flip (PathAlg.e v)).comp (LinearMap.mulRight k (PathAlg.e v))

/-- Left multiplication by the vertex idempotents, recorded on the left. -/
def foxLam : PathAlg k T.toFreeGradedQuiver →ₗ[k]
    PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver :=
  ∑ v : T.V, (TensorProduct.mk k _ _ (PathAlg.e v)).comp (LinearMap.mulLeft k (PathAlg.e v))

lemma foxRho_apply (x : PathAlg k T.toFreeGradedQuiver) :
    foxRho x = ∑ v : T.V, (x * PathAlg.e v) ⊗ₜ PathAlg.e v := by
  simp [foxRho]

lemma foxLam_apply (x : PathAlg k T.toFreeGradedQuiver) :
    foxLam x = ∑ v : T.V, PathAlg.e v ⊗ₜ (PathAlg.e v * x) := by
  simp [foxLam]

private theorem sum_listSum {ι X M : Type*} [Fintype ι] [AddCommMonoid M]
    (l : List X) (f : ι → X → M) :
    (∑ i, (l.map (f i)).sum) = (l.map (fun x ↦ ∑ i, f i x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finset.sum_add_distrib, ih]

lemma fox_telescope (x : PathAlg k T.toFreeGradedQuiver) :
    ∑ g : T.G, foxMu g (fox g x) = foxRho x - foxLam x := by
  have h : (∑ g : T.G, (foxMu (k := k) g).comp (fox g)) = foxRho - foxLam := by
    refine PathAlg.linearMap_ext_word fun w ↦ ?_
    rcases w with ⟨u, w', p⟩
    rw [LinearMap.sub_apply, foxRho_apply, foxLam_apply, LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, fox, PathAlg.liftWord_ofWord, map_list_sum, List.map_map]
    rw [sum_listSum]
    have h1 : ((CellPathCut.ofPath p).map fun c ↦ ∑ g : T.G, (foxMu (k := k) g ∘ cutTensor g) c) =
        (CellPathCut.ofPath p).map (cutTerm (k := k)) :=
      List.map_congr_left fun c _ ↦ sum_foxMu_cutTensor c
    rw [h1, sum_cutTerm]
    have hr : ∀ v : T.V, (PathAlg.ofWord (k := k) (⟨u, w', p⟩ : PathWord T.toFreeGradedQuiver) * PathAlg.e v) ⊗ₜ[k] PathAlg.e (k := k) v =
        if v = w' then PathAlg.ofPath (k := k) p ⊗ₜ PathAlg.e w' else 0 := by
      intro v
      rw [PathAlg.ofWord_mul_e]
      by_cases hv : v = w'
      · subst hv; simp [PathAlg.ofPath]
      · simp [Ne.symm hv, hv]
    have hl : ∀ v : T.V, PathAlg.e (k := k) v ⊗ₜ[k] (PathAlg.e v * PathAlg.ofWord (k := k) (⟨u, w', p⟩ : PathWord T.toFreeGradedQuiver)) =
        if v = u then PathAlg.e u ⊗ₜ PathAlg.ofPath (k := k) p else 0 := by
      intro v
      rw [PathAlg.e_mul_ofWord]
      by_cases hv : v = u
      · subst hv; simp [PathAlg.ofPath]
      · simp [hv]
    simp only [hr, hl, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have := LinearMap.congr_fun h x
  simpa using this

end Fox

end FoxReduction

variable {k : Type u} [Field k] {T : FreeGradedQuiverDGA k} {A : Type u} [Ring A] [Algebra k A]
variable (π : T.toDGA.Hom (degreeZero k A))

namespace FoxReduction

/-- The quotient map on the path algebra. -/
abbrev πA : PathAlg k T.toFreeGradedQuiver →ₐ[k] A := π.toAlgebraHom

/-- The degree-zero part of the kernel of `π`. -/
def kerZero : Submodule k (PathAlg k T.toFreeGradedQuiver) where
  carrier := {x | x ∈ PathAlg.grading 0 ∧ πA π x = 0}
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, by
    rw [map_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem _ c hx.1, by
    rw [map_smul, hx.2, smul_zero]⟩

/-- The span of the products of two elements of `kerZero π`. -/
def kerSq : Submodule k (PathAlg k T.toFreeGradedQuiver) :=
  Submodule.span k {z | ∃ i ∈ kerZero π, ∃ j ∈ kerZero π, z = i * j}

lemma mul_mem_kerSq {i j : PathAlg k T.toFreeGradedQuiver} (hi : i ∈ kerZero π) (hj : j ∈ kerZero π) :
    i * j ∈ kerSq π :=
  Submodule.subset_span ⟨i, hi, j, hj, rfl⟩

lemma π_of_mem_ne {n : ℤ} (hn : n ≠ 0) {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading n) :
    πA π x = 0 := by
  have h := π.map_grading n x hx
  simp only [degreeZero, degreeZeroGrading, hn, ↓reduceIte, Submodule.mem_bot] at h
  exact h

lemma π_proj0 (x : PathAlg k T.toFreeGradedQuiver) : πA π (proj0 x) = πA π x := by
  induction x using DirectSum.Decomposition.inductionOn (PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver)) with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | @homogeneous n x =>
    by_cases hn : n = 0
    · subst hn
      rw [proj0_of_mem_zero x.2]
    · have h0 : proj0 x.1 = 0 :=
        congrArg Subtype.val (H0Alg.projZero_of_mem_ne (k := k) T.toDGA hn x.2)
      rw [h0, map_zero, π_of_mem_ne π hn x.2]

lemma sum_πA_e : ∑ v : T.V, πA π (PathAlg.e (k := k) v) = 1 := by
  rw [← map_sum, PathAlg.sum_e, map_one]

lemma πA_e_mul_e (u v : T.V) :
    πA π (PathAlg.e (k := k) u) * πA π (PathAlg.e v) = if u = v then πA π (PathAlg.e u) else 0 := by
  rw [← map_mul, PathAlg.e_mul_e]
  split_ifs <;> simp

variable {π}
variable (hπ : IsH0Quotient π)
include hπ

lemma exists_section0 : ∃ σ₀ : A →ₗ[k] PathAlg k T.toFreeGradedQuiver,
    ∀ a, σ₀ a ∈ PathAlg.grading 0 ∧ πA π (σ₀ a) = a := by
  let f : (PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) 0) →ₗ[k] A :=
    (πA π).toLinearMap.comp (Submodule.subtype _)
  have hf : LinearMap.range f = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun a ↦ ?_
    obtain ⟨t, ht, hta⟩ := hπ.surj_zero a
    exact ⟨⟨t, ht⟩, hta⟩
  obtain ⟨h, hh⟩ := f.exists_rightInverse_of_surjective hf
  refine ⟨(Submodule.subtype _).comp h, fun a ↦ ⟨(h a).2, ?_⟩⟩
  exact LinearMap.congr_fun hh a

omit hπ in
/-- Make a section respect the vertex corners. -/
def cornerSection (σ₀ : A →ₗ[k] PathAlg k T.toFreeGradedQuiver) : A →ₗ[k] PathAlg k T.toFreeGradedQuiver :=
  ∑ u : T.V, ∑ v : T.V, (LinearMap.mulLeft k (PathAlg.e (k := k) u)).comp
    ((LinearMap.mulRight k (PathAlg.e (k := k) v)).comp
      (σ₀.comp ((LinearMap.mulLeft k (πA π (PathAlg.e u))).comp (LinearMap.mulRight k (πA π (PathAlg.e v))))))

omit hπ in
lemma cornerSection_apply (σ₀ : A →ₗ[k] PathAlg k T.toFreeGradedQuiver) (a : A) :
    cornerSection (π := π) σ₀ a = ∑ u : T.V, ∑ v : T.V,
      PathAlg.e u * (σ₀ (πA π (PathAlg.e u) * (a * πA π (PathAlg.e v))) * PathAlg.e v) := by
  simp [cornerSection]

/-- A corner-preserving section of `π` in degree zero. -/
def sec : A →ₗ[k] PathAlg k T.toFreeGradedQuiver :=
  cornerSection (π := π) (Classical.choose (exists_section0 hπ))

lemma sec_apply (a : A) : sec hπ a = ∑ u : T.V, ∑ v : T.V,
    PathAlg.e u * (Classical.choose (exists_section0 hπ) (πA π (PathAlg.e u) * (a * πA π (PathAlg.e v))) *
      PathAlg.e v) :=
  cornerSection_apply _ a

lemma sec_mem (a : A) : sec hπ a ∈ PathAlg.grading (k := k) 0 := by
  rw [sec_apply]
  refine Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦ ?_
  have h := (Classical.choose_spec (exists_section0 hπ) (πA π (PathAlg.e u) * (a * πA π (PathAlg.e v)))).1
  have := SetLike.mul_mem_graded (PathAlg.e_mem_grading_zero (k := k) u)
    (SetLike.mul_mem_graded h (PathAlg.e_mem_grading_zero (k := k) v))
  simpa using this

lemma πA_sec (a : A) : πA π (sec hπ a) = a := by
  rw [sec_apply, map_sum]
  simp only [map_sum, map_mul, (Classical.choose_spec (exists_section0 hπ) _).2]
  have h : ∀ u v : T.V, πA π (PathAlg.e (k := k) u) * (πA π (PathAlg.e u) * (a * πA π (PathAlg.e v)) *
      πA π (PathAlg.e v)) = πA π (PathAlg.e u) * a * πA π (PathAlg.e v) := by
    intro u v
    have hu := πA_e_mul_e π u u
    have hv := πA_e_mul_e π v v
    simp only [↓reduceIte] at hu hv
    rw [mul_assoc, mul_assoc, ← mul_assoc (πA π (PathAlg.e u)), hu, hv, mul_assoc]
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul, sum_πA_e, one_mul, mul_one]

lemma sec_mul_e {a : A} {v : T.V} (ha : a * πA π (PathAlg.e v) = a) :
    sec hπ a * PathAlg.e v = sec hπ a := by
  rw [sec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v' _ ↦ ?_
  by_cases hv : v' = v
  · subst hv
    rw [mul_assoc, mul_assoc, PathAlg.e_mul_e, ite_eq_left rfl]
  · have h0 : πA π (PathAlg.e (k := k) u) * (a * πA π (PathAlg.e v')) = 0 := by
      rw [← ha, mul_assoc a, πA_e_mul_e, ite_eq_right (Ne.symm hv), mul_zero, mul_zero]
    rw [h0, map_zero, zero_mul, mul_zero, zero_mul]

lemma e_mul_sec {a : A} {u : T.V} (ha : πA π (PathAlg.e u) * a = a) :
    PathAlg.e u * sec hπ a = sec hπ a := by
  rw [sec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hu : u' = u
  · subst hu
    rw [← mul_assoc, PathAlg.e_mul_e, ite_eq_left rfl]
  · have h0 : πA π (PathAlg.e (k := k) u') * (a * πA π (PathAlg.e v)) = 0 := by
      rw [← ha, ← mul_assoc, ← mul_assoc, πA_e_mul_e, ite_eq_right hu, zero_mul, zero_mul]
    rw [h0, map_zero, zero_mul, mul_zero, mul_zero]



/-- An element of the degree-zero kernel whose Fox derivatives all vanish
after reducing both sides lies in the square of the kernel. -/
theorem mem_kerSq_of_fox {y : PathAlg k T.toFreeGradedQuiver} (hy : y ∈ kerZero π)
    (hfox : ∀ g : T.G, TensorProduct.map (πA π).toLinearMap (πA π).toLinearMap (fox g y) = 0) :
    y ∈ kerSq π := by
  classical
  let πL : PathAlg k T.toFreeGradedQuiver →ₗ[k] A := (πA π).toLinearMap
  let σ : A →ₗ[k] PathAlg k T.toFreeGradedQuiver := sec hπ
  let P : PathAlg k T.toFreeGradedQuiver →ₗ[k] PathAlg k T.toFreeGradedQuiver := σ.comp πL
  let r : PathAlg k T.toFreeGradedQuiver →ₗ[k] PathAlg k T.toFreeGradedQuiver := LinearMap.id - P
  have hπr : ∀ x, πA π (r x) = 0 := fun x ↦ by
    change πA π (x - σ (πA π x)) = 0
    rw [map_sub, πA_sec, sub_self]
  have hπr' : πL.comp r = 0 := LinearMap.ext hπr
  let D₁ : T.G → PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver := fun g ↦ TensorProduct.map r LinearMap.id (fox g y)
  let D₂ : T.G → PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver := fun g ↦ TensorProduct.map P LinearMap.id (fox g y)
  have hD : ∀ g, D₁ g + D₂ g = fox g y := fun g ↦ by
    change TensorProduct.map r LinearMap.id (fox g y) + TensorProduct.map P LinearMap.id (fox g y) = _
    rw [← LinearMap.add_apply, ← TensorProduct.map_add_left]
    have : r + P = LinearMap.id := by simp [r]
    rw [this, TensorProduct.map_id, LinearMap.id_apply]
  let X : PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver := foxRho y - ∑ g, foxMu g (D₁ g)
  have hX₂ : X = foxLam y + ∑ g, foxMu g (D₂ g) := by
    have ht := fox_telescope y
    have hsplit : ∑ g, foxMu g (fox g y) = ∑ g, foxMu g (D₁ g) + ∑ g, foxMu g (D₂ g) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [← map_add, hD]
    change foxRho y - ∑ g, foxMu g (D₁ g) = _
    rw [hsplit] at ht
    rw [eq_add_of_sub_eq' ht.symm]
    abel
  -- the left reduction of `X` vanishes
  have hmuL : ∀ g (t : PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver), TensorProduct.map πL LinearMap.id (foxMu g t) =
      ((TensorProduct.map (LinearMap.mulRight k (πA π (PathAlg.gen g))) LinearMap.id -
        TensorProduct.map LinearMap.id (LinearMap.mulLeft k (PathAlg.gen g)) :
          A ⊗[k] PathAlg k T.toFreeGradedQuiver →ₗ[k] A ⊗[k] PathAlg k T.toFreeGradedQuiver))
        (TensorProduct.map πL LinearMap.id t) := by
    intro g t
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [foxMu, πL, map_mul]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hmuR : ∀ g (t : PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver), TensorProduct.map LinearMap.id πL (foxMu g t) =
      ((TensorProduct.map (LinearMap.mulRight k (PathAlg.gen g)) LinearMap.id -
        TensorProduct.map LinearMap.id (LinearMap.mulLeft k (πA π (PathAlg.gen g))) :
          PathAlg k T.toFreeGradedQuiver ⊗[k] A →ₗ[k] PathAlg k T.toFreeGradedQuiver ⊗[k] A))
        (TensorProduct.map LinearMap.id πL t) := by
    intro g t
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [foxMu, πL, map_mul]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hXL : TensorProduct.map πL LinearMap.id X = 0 := by
    have h1 : TensorProduct.map πL LinearMap.id (foxRho y) = 0 := by
      rw [foxRho_apply, map_sum]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [TensorProduct.map_tmul]
      change (πA π (y * PathAlg.e v)) ⊗ₜ[k] _ = 0
      rw [map_mul, hy.2, zero_mul, TensorProduct.zero_tmul]
    have h2 : ∀ g, TensorProduct.map πL LinearMap.id (D₁ g) = 0 := fun g ↦ by
      change TensorProduct.map πL LinearMap.id (TensorProduct.map r LinearMap.id (fox g y)) = 0
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hπr', TensorProduct.map_zero_left,
        LinearMap.zero_apply]
    change TensorProduct.map πL LinearMap.id (foxRho y - ∑ g, foxMu g (D₁ g)) = 0
    rw [map_sub, h1, map_sum]
    simp only [hmuL, h2, map_zero, Finset.sum_const_zero, sub_zero]
  have hXR : TensorProduct.map LinearMap.id πL X = 0 := by
    have h1 : TensorProduct.map LinearMap.id πL (foxLam y) = 0 := by
      rw [foxLam_apply, map_sum]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [TensorProduct.map_tmul]
      change _ ⊗ₜ[k] (πA π (PathAlg.e v * y)) = 0
      rw [map_mul, hy.2, mul_zero, TensorProduct.tmul_zero]
    have h2 : ∀ g, TensorProduct.map LinearMap.id πL (D₂ g) = 0 := fun g ↦ by
      change TensorProduct.map LinearMap.id πL (TensorProduct.map P LinearMap.id (fox g y)) = 0
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
      have : TensorProduct.map P πL = (TensorProduct.map σ LinearMap.id).comp
          (TensorProduct.map πL πL) := by
        rw [← TensorProduct.map_comp]; rfl
      rw [this, LinearMap.comp_apply, hfox g, map_zero]
    rw [hX₂, map_add, h1, map_sum]
    simp only [hmuR, h2, map_zero, Finset.sum_const_zero, zero_add]
  -- `X` is fixed by reducing both sides to the kernel
  have hPL : TensorProduct.map P LinearMap.id X = 0 := by
    have : TensorProduct.map P (LinearMap.id : PathAlg k T.toFreeGradedQuiver →ₗ[k] _) =
        (TensorProduct.map σ (LinearMap.id : PathAlg k T.toFreeGradedQuiver →ₗ[k] _)).comp
        (TensorProduct.map πL LinearMap.id) := by rw [← TensorProduct.map_comp]; rfl
    rw [this, LinearMap.comp_apply, hXL, map_zero]
  have hPR : TensorProduct.map LinearMap.id P X = 0 := by
    have : TensorProduct.map (LinearMap.id : PathAlg k T.toFreeGradedQuiver →ₗ[k] _) P =
        (TensorProduct.map (LinearMap.id : PathAlg k T.toFreeGradedQuiver →ₗ[k] _) σ).comp
        (TensorProduct.map LinearMap.id πL) := by rw [← TensorProduct.map_comp]; rfl
    rw [this, LinearMap.comp_apply, hXR, map_zero]
  have hrr : TensorProduct.map r r X = X := by
    have hsplit : TensorProduct.map r r = (TensorProduct.map r LinearMap.id).comp
        (TensorProduct.map LinearMap.id r) := by rw [← TensorProduct.map_comp]; rfl
    have h1 : TensorProduct.map LinearMap.id r X = X := by
      change TensorProduct.map LinearMap.id (LinearMap.id - P) X = X
      have hs : TensorProduct.map (LinearMap.id : PathAlg k T.toFreeGradedQuiver →ₗ[k] _) (LinearMap.id - P) =
          TensorProduct.map (LinearMap.id : PathAlg k T.toFreeGradedQuiver →ₗ[k] _) LinearMap.id -
            TensorProduct.map LinearMap.id P := TensorProduct.ext' fun a b ↦ by
        simp [TensorProduct.tmul_sub]
      rw [hs, LinearMap.sub_apply, hPR, TensorProduct.map_id, sub_zero, LinearMap.id_apply]
    have h2 : TensorProduct.map r LinearMap.id X = X := by
      change TensorProduct.map (LinearMap.id - P) LinearMap.id X = X
      have hs : TensorProduct.map (LinearMap.id - P) (LinearMap.id : PathAlg k T.toFreeGradedQuiver →ₗ[k] _) =
          TensorProduct.map (LinearMap.id : PathAlg k T.toFreeGradedQuiver →ₗ[k] _) LinearMap.id -
            TensorProduct.map P LinearMap.id := TensorProduct.ext' fun a b ↦ by
        simp [TensorProduct.sub_tmul]
      rw [hs, LinearMap.sub_apply, hPL, TensorProduct.map_id, sub_zero, LinearMap.id_apply]
    rw [hsplit, LinearMap.comp_apply, h1, h2]
  -- multiplying gives back `y`
  let m : PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver →ₗ[k] PathAlg k T.toFreeGradedQuiver := LinearMap.mul' k (PathAlg k T.toFreeGradedQuiver)
  have hmmu : ∀ g t, m (foxMu g t) = 0 := by
    intro g t
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [m, foxMu, mul_assoc]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  have hmX : m X = y := by
    change m (foxRho y - ∑ g, foxMu g (D₁ g)) = y
    rw [map_sub, map_sum]
    simp only [hmmu, Finset.sum_const_zero, sub_zero]
    rw [foxRho_apply, map_sum]
    simp only [m, LinearMap.mul'_apply, mul_assoc]
    have he : ∀ v : T.V, PathAlg.e (k := k) v * PathAlg.e v = PathAlg.e v := fun v ↦ by
      rw [PathAlg.e_mul_e, ite_eq_left rfl]
    simp only [he, ← Finset.mul_sum, PathAlg.sum_e]
    exact mul_one y
  -- the reduced products lie in the square of the kernel
  have hbil : ∀ t : PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver, proj0 (m (TensorProduct.map r r t)) ∈ kerSq π := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul]
      change proj0 (r a * r b) ∈ kerSq π
      rw [proj0_mul]
      refine mul_mem_kerSq π ⟨proj0_mem _, ?_⟩ ⟨proj0_mem _, ?_⟩
      · rw [π_proj0]; exact hπr a
      · rw [π_proj0]; exact hπr b
    | add a b ha hb => rw [map_add, map_add, map_add]; exact Submodule.add_mem _ ha hb
  have := hbil X
  rwa [hrr, hmX, proj0_of_mem_zero hy.1] at this


/-! ### The cell derivative reads the Fox derivative -/

omit hπ in
variable (π) in
lemma ofHom_evalPath {u v : T.V} (p : GPath T.toFreeGradedQuiver u v) :
    (MatrixRep.ofHom T π).evalPath p PUnit.unit PUnit.unit = πA π (PathAlg.ofPath p) := by
  rw [← MatrixRep.evalEntry_ofPath]
  exact MatrixRep.ofHom_evalEntry_of_mem_corner T π (PathAlg.ofPath_mem_corner p)

omit hπ in
variable (π) in
/-- Reduce both sides of a tensor, the right one to the opposite algebra. -/
def envReduce : PathAlg k T.toFreeGradedQuiver ⊗[k] PathAlg k T.toFreeGradedQuiver →ₗ[k] EnvAlg k A :=
  TensorProduct.map (πA π).toLinearMap
    ((MulOpposite.opLinearEquiv k).toLinearMap.comp (πA π).toLinearMap)

omit hπ in
variable (π) in
lemma envCoeff_cellDerivPath {u w : T.V} (p : GPath T.toFreeGradedQuiver u w) (hp : p.deg = 0)
    (g : T.G) :
    cellEnvelopeCoefficient k (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩)
      (cellDerivPath (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) p PUnit.unit PUnit.unit) =
      envReduce π (((CellPathCut.ofPath p).map (cutTensor (k := k) g)).sum) := by
  rw [cellDerivPath_eq_cuts k _ _ p hp, map_list_sum, map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun c _ ↦ ?_)
  simp only [Function.comp_apply, cutTensor]
  by_cases h : c.g = g
  · subst h
    rw [ite_eq_left rfl, cellEnvelopeCoefficient_cut, ofHom_evalPath, ofHom_evalPath]
    rfl
  · rw [ite_eq_right h, map_zero, cellEnvelopeCoefficient_cut_other k _ _ c _ _ g _ _ h]

omit hπ in
variable (π) in
/-- Over all vertex corners, the reduced cell derivative of a degree-zero
element reads its Fox derivative. -/
lemma envCoeff_cellDeriv {y : PathAlg k T.toFreeGradedQuiver} (hy : y ∈ PathAlg.grading 0) (g : T.G) :
    ∑ u : T.V, ∑ v : T.V, cellEnvelopeCoefficient k (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)
      (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩)
      (cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) u v PUnit.unit PUnit.unit y) =
      envReduce π (fox g y) := by
  classical
  have key : ∀ w ∈ y.toFinsupp.support, ∑ u : T.V, ∑ v : T.V,
      cellEnvelopeCoefficient k (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)
        (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩)
        (cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) u v PUnit.unit PUnit.unit
          (PathAlg.ofWord w)) = envReduce π (fox g (PathAlg.ofWord w)) := by
    intro w hw
    have hdeg : w.path.deg = 0 := hy w (Finsupp.mem_support_iff.mp hw)
    rw [← Finset.sum_product']
    rw [Finset.sum_eq_single (w.src, w.tgt)]
    · simp only [cellDeriv, PathAlg.liftWord_ofWord, dite_true, fox]
      rcases w with ⟨u, v, p⟩
      exact envCoeff_cellDerivPath π p hdeg g
    · rintro ⟨u, v⟩ _ huv
      simp only [cellDeriv, PathAlg.liftWord_ofWord]
      by_cases hu : w.src = u
      · by_cases hv : w.tgt = v
        · exact absurd (by rw [hu, hv]) huv
        · rw [dite_eq_left hu, dite_eq_right hv, map_zero]
      · rw [dite_eq_right hu, map_zero]
    · simp
  conv_lhs => rw [← PathAlg.sum_coeff_smul_ofWord y]
  conv_rhs => rw [← PathAlg.sum_coeff_smul_ofWord y]
  simp only [map_sum, map_smul]
  have hswap : ∀ x : T.V, (∑ x_1 : T.V, ∑ x_2 ∈ y.toFinsupp.support, y.coeff x_2 •
      cellEnvelopeCoefficient k (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)
        (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩)
        (cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) x x_1 PUnit.unit PUnit.unit
          (PathAlg.ofWord x_2))) = ∑ x_2 ∈ y.toFinsupp.support, ∑ x_1 : T.V, y.coeff x_2 •
      cellEnvelopeCoefficient k (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)
        (Sum.inr ⟨g, PUnit.unit, PUnit.unit⟩)
        (cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) x x_1 PUnit.unit PUnit.unit
          (PathAlg.ofWord x_2)) := fun x ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl fun x _ ↦ hswap x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [← key w hw, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ (Finset.smul_sum ..).symm

/-- An element of the degree-zero kernel with zero reduced derivative lies
in the square of the kernel. -/
theorem mem_kerSq_of_cellDeriv {y : PathAlg k T.toFreeGradedQuiver} (hy : y ∈ kerZero π)
    (hδ : ∑ u : T.V, ∑ v : T.V,
      cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) u v PUnit.unit PUnit.unit y = 0) :
    y ∈ kerSq π := by
  refine mem_kerSq_of_fox hπ hy fun g ↦ ?_
  have h := envCoeff_cellDeriv π hy.1 g
  simp only [← map_sum, hδ, map_zero] at h
  have h' := congrArg (TensorProduct.map (LinearMap.id : A →ₗ[k] A)
    (MulOpposite.opLinearEquiv k (M := A)).symm.toLinearMap) h.symm
  rw [map_zero, envReduce, ← LinearMap.comp_apply, ← TensorProduct.map_comp] at h'
  simpa using h'


/-! ### Lifting reduced relation cycles to cycles -/

omit hπ in
variable (π) in
/-- The reduced derivative over all vertex corners. -/
def foxDelta : PathAlg k T.toFreeGradedQuiver →ₗ[k]
    CellCarrier T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) :=
  ∑ u : T.V, ∑ v : T.V, cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) u v PUnit.unit PUnit.unit

omit hπ in
lemma foxDelta_apply (x : PathAlg k T.toFreeGradedQuiver) :
    foxDelta π x = ∑ u : T.V, ∑ v : T.V,
      cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) u v PUnit.unit PUnit.unit x := by
  simp [foxDelta]

omit hπ in
lemma ofHom_evalEntry_of_mem_ne {n : ℤ} (hn : n ≠ 0) {x : PathAlg k T.toFreeGradedQuiver}
    (hx : x ∈ PathAlg.grading n) (u v : T.V) :
    (MatrixRep.ofHom T π).evalEntry u v PUnit.unit PUnit.unit x = 0 := by
  rw [MatrixRep.ofHom_evalEntry_eq_corner]
  refine π_of_mem_ne π hn ?_
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (PathAlg.e_mem_grading_zero (k := k) u) hx)
    (PathAlg.e_mem_grading_zero (k := k) v)
  rw [zero_add, add_zero] at h
  exact h

omit hπ in
lemma ofHom_evalEntry_of_mem_kerZero {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ kerZero π)
    (u v : T.V) :
    (MatrixRep.ofHom T π).evalEntry u v PUnit.unit PUnit.unit x = 0 := by
  rw [MatrixRep.ofHom_evalEntry_eq_corner]
  change πA π (PathAlg.e u * x * PathAlg.e v) = 0
  rw [map_mul, map_mul, hx.2, mul_zero, zero_mul]

omit hπ in
/-- The reduced differential of the derivative of a degree minus one element. -/
lemma cellTotalD_foxDelta {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading (-1)) :
    cellTotalD (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) (foxDelta π x) =
      - foxDelta π (T.d x) := by
  rw [foxDelta_apply, foxDelta_apply, map_sum]
  simp only [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [cellTotalD, LinearMap.add_apply, cellIntD_cellDeriv, cellPhi_cellDeriv]
  simp only [Fintype.univ_punit, Finset.sum_singleton,
    ofHom_evalEntry_of_mem_ne (by decide : (-1 : ℤ) ≠ 0) hx, cell0_zero_left, cell0_zero_right,
    sub_self, add_zero]
  rfl

omit hπ in
lemma foxDelta_mul_eq_zero {i m : PathAlg k T.toFreeGradedQuiver} (hi : i ∈ kerZero π)
    (hm : m ∈ PathAlg.grading (-1)) : foxDelta π (i * m) = 0 := by
  rw [foxDelta_apply]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
  rw [cellDeriv_mul _ _ u z _ _ hi.1]
  have h2 : ∀ w (γ : (MatrixRep.ofHom T π).Idx w), cellLeftSMul ((MatrixRep.ofHom T π).evalEntry u w PUnit.unit γ i)
      (cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) w z γ PUnit.unit m) = 0 := by
    rintro w ⟨⟩
    rw [ofHom_evalEntry_of_mem_kerZero hi, cellLeftSMul_zero_left]
  simp only [h2, Finset.sum_const_zero, smul_zero, add_zero]
  refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
  obtain ⟨⟩ := γ
  rw [ofHom_evalEntry_of_mem_ne (by decide : (-1 : ℤ) ≠ 0) hm, MulOpposite.op_zero]
  funext c
  let := DifferentialGradedModule.rmodule (cellPiece T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) c)
  exact zero_smul _ _

/-- Every element of the square of the kernel is the differential of a
degree minus one element with zero reduced derivative. -/
theorem exists_primitive_of_mem_kerSq {y : PathAlg k T.toFreeGradedQuiver} (hy : y ∈ kerSq π) :
    ∃ z ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-1),
      T.d z = y ∧ foxDelta π z = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, j, hj, rfl⟩ := hy
    obtain ⟨m, hm, hdm⟩ : ∃ m : PathAlg k T.toFreeGradedQuiver, m ∈ PathAlg.grading (-1) ∧ T.d m = j :=
      hπ.ker_zero j hj.1 hj.2
    refine ⟨i * m, ?_, ?_, foxDelta_mul_eq_zero hi hm⟩
    · simpa using SetLike.mul_mem_graded hi.1 hm
    · have hdi : T.d i = 0 := by
        have h : T.d i ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (0 + 1) :=
          T.toDGA.d_mem 0 i hi.1
        rw [zero_add, PathAlg.grading_eq_bot_of_pos (by decide)] at h
        exact h
      have hl : T.d (i * m) = T.d i * m + ((0 : ℤ).negOnePow : ℤ) • (i * T.d m) :=
        T.toDGA.leibniz 0 (-1) i m hi.1 hm
      rw [hl, hdi, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, hdm]
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨z₁, h₁, hd₁, hf₁⟩ := hx
    obtain ⟨z₂, h₂, hd₂, hf₂⟩ := hy
    exact ⟨z₁ + z₂, Submodule.add_mem _ h₁ h₂, by rw [map_add, hd₁, hd₂],
      by rw [map_add, hf₁, hf₂, add_zero]⟩
  | smul c x _ hx =>
    obtain ⟨z, h, hd, hf⟩ := hx
    exact ⟨c • z, Submodule.smul_mem _ c h, by rw [map_smul, hd], by rw [map_smul, hf, smul_zero]⟩

/-- A degree minus one element whose reduced derivative is a cycle can be
corrected to a cycle with the same reduced derivative. -/
theorem exists_cycle_of_foxDelta {z₀ : PathAlg k T.toFreeGradedQuiver}
    (hz₀ : z₀ ∈ PathAlg.grading (-1))
    (hcyc : cellTotalD (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) (foxDelta π z₀) = 0) :
    ∃ z ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-1),
      T.d z = 0 ∧ foxDelta π z = foxDelta π z₀ := by
  have hy : T.d z₀ ∈ kerZero π := by
    refine ⟨?_, π.map_d z₀⟩
    have h : T.d z₀ ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (-1 + 1) :=
      T.toDGA.d_mem (-1) z₀ hz₀
    simpa using h
  have hδ : foxDelta π (T.d z₀) = 0 := by
    have h := cellTotalD_foxDelta (π := π) hz₀
    rw [hcyc] at h
    exact neg_eq_zero.mp h.symm
  have hsq := mem_kerSq_of_cellDeriv hπ hy (by rw [← foxDelta_apply]; exact hδ)
  obtain ⟨z₁, h₁, hd₁, hf₁⟩ := exists_primitive_of_mem_kerSq hπ hsq
  exact ⟨z₀ - z₁, Submodule.sub_mem _ hz₀ h₁, by rw [map_sub, hd₁, sub_self],
    by rw [map_sub, hf₁, sub_zero]⟩


/-! ### Lifting reduced cells -/

omit hπ in
lemma cell1_idem_left {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} {R₁ : MatrixRep T B₁}
    {R₂ : MatrixRep T B₂} (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g)) (a : B₁.A) (b : B₂.A) :
    cell1 (R_L := R₁) (R_R := R₂) g α β (a * (R₁.idem α).val) b = cell1 g α β a b := by
  unfold cell1
  congr 1
  apply Subtype.ext
  simp only [cornerTmul, mul_assoc, (R₁.idem α).idem]

omit hπ in
lemma cell1_idem_right {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} {R₁ : MatrixRep T B₁}
    {R₂ : MatrixRep T B₂} (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g)) (a : B₁.A) (b : B₂.A) :
    cell1 (R_L := R₁) (R_R := R₂) g α β a ((R₂.idem β).val * b) = cell1 g α β a b := by
  unfold cell1
  congr 1
  apply Subtype.ext
  simp only [cornerTmul, ← mul_assoc, (R₂.idem β).idem]

omit hπ in
lemma cellCarrier_op_smul_zero {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} {R₁ : MatrixRep T B₁}
    {R₂ : MatrixRep T B₂} (b : B₂.A) :
    MulOpposite.op b • (0 : CellCarrier T R₁ R₂) = 0 :=
  funext fun _ ↦ smul_zero _

omit hπ in
lemma cellCarrier_op_zero_smul {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} {R₁ : MatrixRep T B₁}
    {R₂ : MatrixRep T B₂} (z : CellCarrier T R₁ R₂) :
    MulOpposite.op (0 : B₂.A) • z = 0 :=
  funext fun _ ↦ by rw [MulOpposite.op_zero]; exact zero_smul _ _

omit hπ in
lemma cell1_sum_left' {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} {R₁ : MatrixRep T B₁}
    {R₂ : MatrixRep T B₂} {ι : Type*} (s : Finset ι) (g : T.G) (α : R₁.Idx (T.src g))
    (β : R₂.Idx (T.tgt g)) (f : ι → B₁.A) (b : B₂.A) :
    cell1 (R_L := R₁) (R_R := R₂) g α β (∑ i ∈ s, f i) b = ∑ i ∈ s, cell1 g α β (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cell1_add_left, ih]

omit hπ in
lemma cell1_sum_right' {B₁ B₂ : DifferentialGradedAlgebra.{u, u} k} {R₁ : MatrixRep T B₁}
    {R₂ : MatrixRep T B₂} {ι : Type*} (s : Finset ι) (g : T.G) (α : R₁.Idx (T.src g))
    (β : R₂.Idx (T.tgt g)) (a : B₁.A) (f : ι → B₂.A) :
    cell1 (R_L := R₁) (R_R := R₂) g α β a (∑ i ∈ s, f i) = ∑ i ∈ s, cell1 g α β a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cell1_add_right, ih]

omit hπ in
lemma ofHom_cellDeriv_gen (g : T.G) (u v : T.V) :
    cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) u v PUnit.unit PUnit.unit (PathAlg.gen g) =
      if T.src g = u ∧ T.tgt g = v then
        cell1 (R_L := MatrixRep.ofHom T π) (R_R := MatrixRep.ofHom T π) g PUnit.unit PUnit.unit 1 1
      else 0 := by
  by_cases h : T.src g = u ∧ T.tgt g = v
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩]
    change cellDeriv _ _ _ _ _ _ (PathAlg.ofPath (GPath.single g)) = _
    rw [cellDeriv_ofPath]
    simp only [GPath.single, cellDerivPath, Fintype.univ_punit, Finset.sum_singleton,
      MatrixRep.evalPath_nil, ↓reduceIte, smul_zero, cellLeftSMul_zero_right, add_zero]
    have h1 := cell1_idem_left (R₁ := MatrixRep.ofHom T π) (R₂ := MatrixRep.ofHom T π) g PUnit.unit
      PUnit.unit 1 1
    have h2 := cell1_idem_right (R₁ := MatrixRep.ofHom T π) (R₂ := MatrixRep.ofHom T π) g PUnit.unit
      PUnit.unit ((MatrixRep.ofHom T π).idem (v := T.src g) PUnit.unit).val 1
    rw [one_mul] at h1
    rw [mul_one] at h2
    exact h2.trans h1
  · rw [ite_eq_right h]
    simp only [cellDeriv, PathAlg.gen, PathAlg.liftWord_ofWord, PathWord.genWord]
    by_cases hu : T.src g = u
    · have hv : ¬ T.tgt g = v := fun hv ↦ h ⟨hu, hv⟩
      rw [dite_eq_left hu, dite_eq_right hv]
    · rw [dite_eq_right hu]

omit hπ in
/-- The reduced derivative of a generator between two degree-zero
coefficients. -/
lemma foxDelta_mul_gen_mul {g : T.G} (hg : T.deg g ≠ 0) {x y : PathAlg k T.toFreeGradedQuiver}
    (hx : x ∈ PathAlg.grading 0) (hy : y ∈ PathAlg.grading 0) :
    foxDelta π (x * PathAlg.gen g * y) =
      cell1 (R_L := MatrixRep.ofHom T π) (R_R := MatrixRep.ofHom T π) g PUnit.unit PUnit.unit
        (πA π x) (πA π y) := by
  have hgy : PathAlg.gen g * y ∈ PathAlg.grading (k := k) (T.deg g) := by
    simpa using SetLike.mul_mem_graded (PathAlg.gen_mem_grading (k := k) g) hy
  have hinner : ∀ w z : T.V,
      cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) w z PUnit.unit PUnit.unit (PathAlg.gen g * y) =
        if T.src g = w then cell1 (R_L := MatrixRep.ofHom T π) (R_R := MatrixRep.ofHom T π)
          g PUnit.unit PUnit.unit 1 (πA π (PathAlg.e (T.tgt g) * y * PathAlg.e z)) else 0 := by
    intro w z
    rw [cellDeriv_mul _ _ w z _ _ (PathAlg.gen_mem_grading (k := k) g)]
    have h2 : ∀ w' (γ : (MatrixRep.ofHom T π).Idx w'),
        cellLeftSMul ((MatrixRep.ofHom T π).evalEntry w w' PUnit.unit γ (PathAlg.gen g))
          (cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) w' z γ PUnit.unit y) = 0 := by
      rintro w' ⟨⟩
      rw [ofHom_evalEntry_of_mem_ne hg (PathAlg.gen_mem_grading g), cellLeftSMul_zero_left]
    simp only [h2, Finset.sum_const_zero, smul_zero, add_zero, Fintype.univ_punit,
      Finset.sum_singleton, ofHom_cellDeriv_gen]
    by_cases hw : T.src g = w
    · subst hw
      rw [ite_eq_left rfl, Finset.sum_eq_single (T.tgt g)]
      · rw [ite_eq_left ⟨rfl, rfl⟩, MatrixRep.ofHom_evalEntry_eq_corner]
        refine (cellRightSMul_cell1 g _ _ _ _ _).trans ?_
        rw [one_mul]
        rfl
      · intro w' _ hw'
        rw [ite_eq_right (fun h ↦ hw' h.2.symm)]
        exact cellCarrier_op_smul_zero _
      · simp
    · rw [ite_eq_right hw]
      refine Finset.sum_eq_zero fun w' _ ↦ ?_
      rw [ite_eq_right (fun h ↦ hw h.1)]
      exact cellCarrier_op_smul_zero _
  rw [foxDelta_apply]
  have hterm : ∀ u z : T.V,
      cellDeriv (MatrixRep.ofHom T π) (MatrixRep.ofHom T π) u z PUnit.unit PUnit.unit
        (x * PathAlg.gen g * y) =
      cell1 (R_L := MatrixRep.ofHom T π) (R_R := MatrixRep.ofHom T π) g PUnit.unit PUnit.unit
        (πA π (PathAlg.e u * x * PathAlg.e (T.src g)))
        (πA π (PathAlg.e (T.tgt g) * y * PathAlg.e z)) := by
    intro u z
    rw [mul_assoc, cellDeriv_mul _ _ u z _ _ hx]
    have h1 : ∀ w, (MatrixRep.ofHom T π).evalEntry w z PUnit.unit PUnit.unit (PathAlg.gen g * y) = 0 :=
      fun w ↦ ofHom_evalEntry_of_mem_ne hg hgy w z
    simp only [Fintype.univ_punit, Finset.sum_singleton, h1]
    rw [Finset.sum_eq_zero (fun w _ ↦ cellCarrier_op_zero_smul _), zero_add]
    simp only [Int.negOnePow_zero, Units.val_one, one_smul, hinner]
    rw [Finset.sum_eq_single (T.src g)]
    · rw [ite_eq_left rfl, cellLeftSMul_cell1, mul_one, MatrixRep.ofHom_evalEntry_eq_corner]
      rfl
    · intro w _ hw
      rw [ite_eq_right (Ne.symm hw), cellLeftSMul_zero_right]
    · simp
  simp only [hterm]
  simp only [← cell1_sum_left', ← cell1_sum_right']
  have hL : ∑ u : T.V, πA π (PathAlg.e (k := k) u * x * PathAlg.e (T.src g)) =
      πA π x * ((MatrixRep.ofHom T π).idem (v := T.src g) PUnit.unit).val := by
    rw [← map_sum, ← Finset.sum_mul, ← Finset.sum_mul, PathAlg.sum_e, one_mul, map_mul]
    rfl
  have hR : ∑ z : T.V, πA π (PathAlg.e (k := k) (T.tgt g) * y * PathAlg.e z) =
      ((MatrixRep.ofHom T π).idem (v := T.tgt g) PUnit.unit).val * πA π y := by
    rw [← map_sum, ← Finset.mul_sum, PathAlg.sum_e, mul_one, map_mul]
    rfl
  rw [hL, hR, cell1_idem_left, cell1_idem_right]


/-! ### Generator cells span the reduced cells -/

omit hπ in
variable (T) in
/-- The span of the generator cells of a given shift. -/
def cell1Span (R₁ R₂ : MatrixRep T (degreeZero k A)) (n : ℤ) : Submodule k (CellCarrier T R₁ R₂) :=
  Submodule.span k {z | ∃ (g : T.G) (α : R₁.Idx (T.src g)) (β : R₂.Idx (T.tgt g)) (a b : A),
    T.deg g - 1 = n ∧ z = cell1 (R_L := R₁) (R_R := R₂) g α β a b}

omit hπ in
/-- Away from degree zero, a homogeneous reduced cell element is a sum of
generator cells. -/
theorem mem_cell1Span [Finite T.V] [Finite T.G] {E : VertexIdempotents k A}
    {R₁ R₂ : MatrixRep T (degreeZero k A)} (L : ReducedCellLabels k E R₁ R₂) {n : ℤ} (hn : n ≠ 0)
    {x : CellCarrier T R₁ R₂} (hx : x ∈ (cellRightModule T R₁ R₂).grading n) :
    x ∈ cell1Span T R₁ R₂ n := by
  classical
  set y := L.equiv n ⟨x, hx⟩
  have hxv : x = ((L.equiv n).symm y).1 := by simp [y]
  rw [hxv, ProjBimod.eq_sum_basisGen y, map_sum, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  obtain ⟨i, hs⟩ := s
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact absurd hs.symm hn
  · change T.deg g - 1 = n at hs
    subst hs
    generalize (y ⟨Sum.inr ⟨g, α, β⟩, rfl⟩).1 = t
    induction t using TensorProduct.inductionOn with
    | tmul a b' =>
      rw [← L.equiv_cell1_basisGen g α β]
      have h := L.equiv_smul (T.deg g - 1) a b'.unop ⟨cell1 (R_L := R₁) (R_R := R₂) g α β
        (E.e (L.leftLabel (T.src g) α)) (E.e (L.rightLabel (T.tgt g) β)),
        cell1_mem_grading_degreeZero k R₁ R₂ g α β _ _⟩
      rw [MulOpposite.op_unop] at h
      rw [← h, LinearEquiv.symm_apply_apply]
      exact Submodule.subset_span ⟨g, α, β, a * E.e (L.leftLabel (T.src g) α),
        E.e (L.rightLabel (T.tgt g) β) * b'.unop, rfl, cellOuterAct_cell1 k g α β _ _ _ _⟩
    | add t₁ t₂ h₁ h₂ =>
      rw [add_smul, map_add, Submodule.coe_add]
      exact Submodule.add_mem _ h₁ h₂

/-- Away from degrees zero and minus one, every homogeneous reduced cell
element is the reduced derivative of an element one degree higher. -/
theorem exists_foxDelta_eq [Finite T.V] [Finite T.G] {E : VertexIdempotents k A}
    (L : ReducedCellLabels k E (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)) {n : ℤ}
    (hn₀ : n ≠ 0) (hn₁ : n ≠ -1)
    {x : CellCarrier T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)}
    (hx : x ∈ (cellRightModule T (MatrixRep.ofHom T π) (MatrixRep.ofHom T π)).grading n) :
    ∃ z ∈ PathAlg.grading (k := k) (Q := T.toFreeGradedQuiver) (n + 1), foxDelta π z = x := by
  obtain ⟨σ, hσ⟩ := exists_section0 hπ
  have hspan := mem_cell1Span L hn₀ hx
  clear hx
  induction hspan using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g, α, β, a, b, hg, rfl⟩ := hz
    have hg0 : T.deg g ≠ 0 := by omega
    refine ⟨σ a * PathAlg.gen g * σ b, ?_, ?_⟩
    · have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hσ a).1 (PathAlg.gen_mem_grading (k := k) g))
        (hσ b).1
      rw [zero_add, add_zero] at h
      rw [show n + 1 = T.deg g by omega]
      exact h
    · rw [foxDelta_mul_gen_mul hg0 (hσ a).1 (hσ b).1, (hσ a).2, (hσ b).2]
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨z₁, h₁, e₁⟩ := hx
    obtain ⟨z₂, h₂, e₂⟩ := hy
    exact ⟨z₁ + z₂, Submodule.add_mem _ h₁ h₂, by rw [map_add, e₁, e₂]⟩
  | smul c x _ hx =>
    obtain ⟨z, h, e⟩ := hx
    exact ⟨c • z, Submodule.smul_mem _ c h, by rw [map_smul, e]⟩

end FoxReduction

end GorensteinSymmetry.Part23
