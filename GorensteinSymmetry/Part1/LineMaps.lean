module

public import GorensteinSymmetry.Part1.Representations

/-! # Linear maps on the common coordinates of a line vertex

The extra coordinate is killed at the source and omitted at the target.
Composition on these blocks gives the endomorphism ring used for recognition
and both module actions used for the linearized relations. -/

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

variable (k : Type u) [Field k]

section MatrixUnitTests

variable {L : Vertex → Type u} [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]

theorem matrixUnitMap_apply_eq_single {v w : Vertex} (e : KUnit m₀ v w)
    (x : MatrixSpace m₀ L v) :
    matrixUnitMap (k := k) e x =
      MatrixSpace.single (k := k) w e.label e.dstCoord (x e.label e.srcCoord) := rfl

/-- At its target coordinate a matrix unit reads exactly its source coordinate. -/
theorem matrixUnitMap_apply_dst {v w : Vertex} (e : KUnit m₀ v w)
    (x : MatrixSpace m₀ L v) :
    matrixUnitMap (k := k) e x e.label e.dstCoord = x e.label e.srcCoord :=
  MatrixSpace.single_apply_same (k := k) w e.label e.dstCoord (x e.label e.srcCoord)

/-- A matrix unit sends a vector in its source coordinate to the corresponding
vector in its target coordinate. -/
theorem matrixUnitMap_single_src {v w : Vertex} (e : KUnit m₀ v w) (x : L e.label) :
    matrixUnitMap (k := k) e (MatrixSpace.single (k := k) v e.label e.srcCoord x) =
      MatrixSpace.single (k := k) w e.label e.dstCoord x := by
  simp [matrixUnitMap_single]

end MatrixUnitTests

/-- Bimodule of common-space linear operators between label-space families `L` and `L'`. -/
abbrev HomOp (L L' : Vertex → Type u)
    [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
    [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)] : Type u :=
  ∀ (i j : Vertex), PosVec m₀ → PosVec m₀ → (L i →ₗ[k] L' j)

/-- Concrete common-space endomorphism operators on a family of vector spaces `L : Vertex → Type u`. -/
abbrev EndOp (L : Vertex → Type u) [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)] : Type u :=
  HomOp k L L

namespace EndOp

variable {k} {L : Vertex → Type u} [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]

noncomputable def one : EndOp k L :=
  fun i j x y ↦ if h : i = j then if x = y then h ▸ LinearMap.id else 0 else 0

end EndOp

namespace HomOp

variable {k} {L L' : Vertex → Type u}
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
  [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)]

variable {L'' L''' : Vertex → Type u}
  [∀ i, AddCommGroup (L'' i)] [∀ i, Module k (L'' i)]
  [∀ i, AddCommGroup (L''' i)] [∀ i, Module k (L''' i)]

/-- Composition through the common coordinates of the middle space. -/
noncomputable def comp (S : HomOp k L' L'') (T : HomOp k L L') : HomOp k L L'' :=
  fun i l x z ↦ ∑ j : Vertex, ∑ y : PosVec m₀, (S j l y z).comp (T i j x y)

lemma one_comp (M : HomOp k L L') : comp EndOp.one M = M := by
  funext i l x z
  unfold comp
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp [EndOp.one]
    · intro y _ hy; simp [EndOp.one, hy]
  · intro j _ hj; simp [EndOp.one, hj]

lemma comp_one (M : HomOp k L L') : comp M EndOp.one = M := by
  funext i l x z
  unfold comp
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · simp [EndOp.one]
    · intro y _ hy; simp [EndOp.one, hy.symm]
  · intro j _ hj; simp [EndOp.one, hj.symm]

/-- Embed a `HomOp k L L'` as a linear map `MatrixSpace m₀ L (.line a) →ₗ[k] MatrixSpace m₀ L' (.line b)`
(zero on extra coordinates). -/
noncomputable def embedLine (a b : Fin 13) (M : HomOp k L L') :
    MatrixSpace m₀ L (.line a) →ₗ[k] MatrixSpace m₀ L' (.line b) where
  toFun f j β :=
    match β with
    | .extra _ _ => 0
    | .common h₂ =>
        ∑ i : Vertex, ∑ h₁ : HIdx m₀,
          M i j (hIdxEquivPos m₀ h₁) (hIdxEquivPos m₀ h₂) (f i (.common h₁))
  map_add' f g := by
    funext j β; cases β with
    | extra _ _ => simp
    | common h₂ => simp [Finset.sum_add_distrib]
  map_smul' c f := by
    funext j β; cases β with
    | extra _ _ => simp
    | common h₂ => simp [Finset.smul_sum]

@[simp]
lemma embedLine_zero (a b : Fin 13) : embedLine (k := k) (L := L) (L' := L') a b 0 = 0 := by
  apply LinearMap.ext; intro f; funext j β; cases β <;> simp [embedLine]

lemma embedLine_add (a b : Fin 13) (M₁ M₂ : HomOp k L L') :
    embedLine a b (M₁ + M₂) = embedLine a b M₁ + embedLine a b M₂ := by
  apply LinearMap.ext; intro f; funext j β; cases β <;> simp [embedLine, Finset.sum_add_distrib]

lemma embedLine_sub (a b : Fin 13) (M₁ M₂ : HomOp k L L') :
    embedLine a b (M₁ - M₂) = embedLine a b M₁ - embedLine a b M₂ := by
  apply LinearMap.ext; intro f; funext j β; cases β <;> simp [embedLine, Finset.sum_sub_distrib]

lemma embedLine_smul (a b : Fin 13) (c : k) (M : HomOp k L L') :
    embedLine a b (c • M) = c • embedLine a b M := by
  apply LinearMap.ext; intro f; funext j β; cases β <;> simp [embedLine, Finset.smul_sum]

lemma embedLine_sum {ι : Type*} (s : Finset ι) (a b : Fin 13) (f : ι → HomOp k L L') :
    embedLine a b (∑ x ∈ s, f x) = ∑ x ∈ s, embedLine a b (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, embedLine_add, ih, Finset.sum_insert hx]

lemma embedLine_single (a b : Fin 13) (M : HomOp k L L') (i j : Vertex) (h₁ h₂ : HIdx m₀)
    (v : L i) :
    embedLine a b M (MatrixSpace.single (k := k) (.line a) i (.common h₁) v) j (.common h₂) =
      M i j (hIdxEquivPos m₀ h₁) (hIdxEquivPos m₀ h₂) v := by
  simp only [embedLine, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem h₁ (Finset.mem_univ _)]
    · simp
    · intro h _ hh
      have hne : (CoordIdx.common h₁ : CoordIdx m₀ (.line a) i) ≠ .common h :=
        fun e ↦ hh (CoordIdx.common.inj e).symm
      simp [MatrixSpace.single_apply_eq_ite, hne]
  · intro i' _ hi'
    simp [MatrixSpace.single_apply_ne_label _ (Ne.symm hi')]

lemma embedLine_extra (a b : Fin 13) (M : HomOp k L L') (v : L (.line a)) :
    embedLine a b M
      (MatrixSpace.single (k := k) (.line a) (.line a) (.extra rfl (by simp)) v) = 0 := by
  funext j β
  cases β with
  | extra => rfl
  | common h =>
    simp only [embedLine, LinearMap.coe_mk, AddHom.coe_mk]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : .line a = i
    · subst i; simp [MatrixSpace.single_apply_eq_ite]
    · simp [MatrixSpace.single_apply_ne_label _ hi]

/-- Extract the common-to-common `HomOp` block of a line linear map. -/
noncomputable def extractLine (a b : Fin 13)
    (T : MatrixSpace m₀ L (.line a) →ₗ[k] MatrixSpace m₀ L' (.line b)) : HomOp k L L' :=
  fun i j x y ↦ matrixLinearEquiv _ _ T i j
    (.common ((hIdxEquivPos m₀).symm x)) (.common ((hIdxEquivPos m₀).symm y))

lemma extractLine_embedLine (a b : Fin 13) (M : HomOp k L L') :
    extractLine a b (embedLine a b M) = M := by
  funext i j x y; ext v
  change embedLine a b M (MatrixSpace.single (k := k) (.line a) i
    (.common ((hIdxEquivPos m₀).symm x)) v) j (.common ((hIdxEquivPos m₀).symm y)) = _
  rw [embedLine_single, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma embedLine_injective (a b : Fin 13) :
    Function.Injective (embedLine (k := k) (L := L) (L' := L') a b) :=
  Function.LeftInverse.injective (extractLine_embedLine a b)

lemma embedLine_extractLine_eq (a b : Fin 13)
    (T : MatrixSpace m₀ L (.line a) →ₗ[k] MatrixSpace m₀ L' (.line b))
    (hIn : ∀ v : L (.line a),
      T (MatrixSpace.single (k := k) (.line a) (.line a) (.extra rfl (by intro h; cases h)) v) = 0)
    (hOut : ∀ f : MatrixSpace m₀ L (.line a),
      T f (.line b) (.extra rfl (by intro h; cases h)) = 0) :
    embedLine a b (extractLine a b T) = T := by
  apply (matrixLinearEquiv _ _).injective
  funext i j α β
  ext v
  change embedLine a b _ (MatrixSpace.single (k := k) (.line a) i α v) j β = T _ j β
  cases β with
  | extra hb => cases hb; exact (hOut _).symm
  | common h₂ =>
    cases α with
    | extra ha => cases ha; rw [embedLine_extra, hIn]
    | common h₁ =>
      refine (embedLine_single a b (extractLine a b T) i j h₁ h₂ v).trans ?_
      unfold extractLine
      rw [(hIdxEquivPos m₀).symm_apply_apply (h₁ : HIdx m₀), (hIdxEquivPos m₀).symm_apply_apply (h₂ : HIdx m₀)]
      rfl

lemma embedLine_comp (a b c : Fin 13) (S : HomOp k L' L'') (T : HomOp k L L') :
    (embedLine b c S).comp (embedLine a b T) = embedLine a c (comp S T) := by
  apply (matrixLinearEquiv _ _).injective
  funext i l α γ
  ext v
  change embedLine b c S (embedLine a b T (MatrixSpace.single (k := k) (.line a) i α v)) l γ =
    embedLine a c (comp S T) (MatrixSpace.single (k := k) (.line a) i α v) l γ
  cases α with
  | extra ha => cases ha; rw [embedLine_extra, embedLine_extra, map_zero]
  | common h₁ =>
    cases γ with
    | extra => rfl
    | common h₃ =>
      refine Eq.trans ?_ (embedLine_single a c (comp S T) i l h₁ h₃ v).symm
      change (∑ j, ∑ h₂ : HIdx m₀, S j l (hIdxEquivPos m₀ h₂) (hIdxEquivPos m₀ h₃)
        (embedLine a b T (MatrixSpace.single (k := k) (.line a) i (.common h₁) v) j (.common h₂))) = _
      simp only [comp, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Fintype.sum_equiv (hIdxEquivPos m₀) _ _ (fun h₂ ↦ ?_)
      exact congrArg (S j l _ _) (embedLine_single a b T i j h₁ h₂ v)

lemma comp_assoc (R : HomOp k L'' L''') (S : HomOp k L' L'') (T : HomOp k L L') :
    comp (comp R S) T = comp R (comp S T) := by
  apply embedLine_injective 0 0
  rw [← embedLine_comp 0 0, ← embedLine_comp 0 0, ← embedLine_comp 0 0, ← embedLine_comp 0 0]
  rfl

end HomOp

namespace EndOp

variable {k} {L : Vertex → Type u} [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]

noncomputable def mul (S T : EndOp k L) : EndOp k L :=
  fun i l x z ↦ ∑ j : Vertex, ∑ y : PosVec m₀, (S j l y z).comp (T i j x y)

lemma one_mul (T : EndOp k L) : mul one T = T := HomOp.one_comp T

lemma mul_one (T : EndOp k L) : mul T one = T := HomOp.comp_one T

lemma mul_assoc (R S T : EndOp k L) : mul (mul R S) T = mul R (mul S T) :=
  HomOp.comp_assoc R S T

noncomputable instance instRing : Ring (EndOp k L) where
  mul := mul
  one := one
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib R S T := by
    show mul R (S + T) = mul R S + mul R T
    funext i l x z; simp [mul, LinearMap.comp_add, Finset.sum_add_distrib]
  right_distrib R S T := by
    show mul (R + S) T = mul R T + mul S T
    funext i l x z; simp [mul, LinearMap.add_comp, Finset.sum_add_distrib]
  zero_mul T := by
    show mul 0 T = 0
    funext i l x z; simp [mul]
  mul_zero T := by
    show mul T 0 = 0
    funext i l x z; simp [mul]

lemma one_apply (i j : Vertex) (x y : PosVec m₀) :
    (1 : EndOp k L) i j x y = one i j x y := rfl

lemma mul_apply (S T : EndOp k L) (i l : Vertex) (x z : PosVec m₀) :
    (S * T) i l x z = ∑ j : Vertex, ∑ y : PosVec m₀, (S j l y z).comp (T i j x y) := rfl

/-- Embed label-indexed `PosMat k m₀` into `EndOp k L`. -/
def ofPosMat (f : Vertex → PosMat k m₀) : EndOp k L :=
  fun i j x y ↦ if h : i = j then (f i y x) • (h ▸ LinearMap.id) else 0

def ofUniformPosMat (M : PosMat k m₀) : EndOp k L := ofPosMat (fun _ ↦ M)

lemma ofPosMat_mul_left (f : Vertex → PosMat k m₀) (T : EndOp k L) (i l : Vertex) (x z : PosVec m₀) :
    (ofPosMat (L := L) f * T) i l x z = ∑ y : PosVec m₀, (f l z y) • T i l x y := by
  simp only [mul_apply]
  rw [Finset.sum_eq_single l]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_; simp [ofPosMat, LinearMap.smul_comp, LinearMap.id_comp]
  · intro j _ hj; apply Finset.sum_eq_zero; intro y _; simp [ofPosMat, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_ofPosMat_right (T : EndOp k L) (f : Vertex → PosMat k m₀) (i l : Vertex) (x z : PosVec m₀) :
    (T * ofPosMat (L := L) f) i l x z = ∑ y : PosVec m₀, (f i y x) • T i l y z := by
  simp only [mul_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_; simp [ofPosMat, LinearMap.comp_smul, LinearMap.comp_id]
  · intro j _ hj; apply Finset.sum_eq_zero; intro y _; simp [ofPosMat, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h


export HomOp (embedLine embedLine_injective embedLine_zero embedLine_add embedLine_sum)

lemma embedLine_comp (a b c : Fin 13) (S T : EndOp k L) :
    (embedLine b c S).comp (embedLine a b T) = embedLine a c (S * T) :=
  HomOp.embedLine_comp a b c S T

lemma embedLine_neg (a b : Fin 13) (T : EndOp k L) :
    embedLine a b (-T) = -embedLine a b T := by
  apply LinearMap.ext; intro f; funext j β; cases β <;> simp [embedLine]

end EndOp

namespace HomOp

variable {k} {L L' : Vertex → Type u}
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
  [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)]

/-- Left action of `EndOp k L'` on `HomOp k L L'`. -/
noncomputable def lmul (S : EndOp k L') (M : HomOp k L L') : HomOp k L L' :=
  fun i l x z ↦ ∑ j : Vertex, ∑ y : PosVec m₀, (S j l y z).comp (M i j x y)

/-- Right action of `EndOp k L` on `HomOp k L L'`. -/
noncomputable def rmul (M : HomOp k L L') (T : EndOp k L) : HomOp k L L' :=
  fun i l x z ↦ ∑ j : Vertex, ∑ y : PosVec m₀, (M j l y z).comp (T i j x y)

@[simp]
lemma one_lmul (M : HomOp k L L') : lmul (1 : EndOp k L') M = M := one_comp M

@[simp]
lemma rmul_one (M : HomOp k L L') : rmul M (1 : EndOp k L) = M := comp_one M

@[simp]
lemma lmul_zero (S : EndOp k L') : lmul S (0 : HomOp k L L') = 0 := by
  funext i l x z; simp [lmul]

@[simp]
lemma zero_lmul (M : HomOp k L L') : lmul (0 : EndOp k L') M = 0 := by
  funext i l x z; simp [lmul]

@[simp]
lemma rmul_zero (M : HomOp k L L') : rmul M (0 : EndOp k L) = 0 := by
  funext i l x z; simp [rmul]

@[simp]
lemma zero_rmul (T : EndOp k L) : rmul (0 : HomOp k L L') T = 0 := by
  funext i l x z; simp [rmul]

lemma lmul_add (S : EndOp k L') (M₁ M₂ : HomOp k L L') :
    lmul S (M₁ + M₂) = lmul S M₁ + lmul S M₂ := by
  funext i l x z; simp [lmul, LinearMap.comp_add, Finset.sum_add_distrib]

lemma add_lmul (S₁ S₂ : EndOp k L') (M : HomOp k L L') :
    lmul (S₁ + S₂) M = lmul S₁ M + lmul S₂ M := by
  funext i l x z; simp [lmul, LinearMap.add_comp, Finset.sum_add_distrib]

lemma lmul_sub (S : EndOp k L') (M₁ M₂ : HomOp k L L') :
    lmul S (M₁ - M₂) = lmul S M₁ - lmul S M₂ := by
  funext i l x z; simp [lmul, LinearMap.comp_sub, Finset.sum_sub_distrib]

lemma lmul_neg (S : EndOp k L') (M : HomOp k L L') : lmul S (-M) = -lmul S M := by
  funext i l x z; simp [lmul]

lemma lmul_sum {ι : Type*} (s : Finset ι) (S : EndOp k L') (f : ι → HomOp k L L') :
    lmul S (∑ x ∈ s, f x) = ∑ x ∈ s, lmul S (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, lmul_add, ih, Finset.sum_insert ha]

lemma sum_lmul {ι : Type*} (s : Finset ι) (f : ι → EndOp k L') (M : HomOp k L L') :
    lmul (∑ x ∈ s, f x) M = ∑ x ∈ s, lmul (f x) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, add_lmul, ih, Finset.sum_insert ha]

lemma rmul_add (M : HomOp k L L') (T₁ T₂ : EndOp k L) :
    rmul M (T₁ + T₂) = rmul M T₁ + rmul M T₂ := by
  funext i l x z; simp [rmul, LinearMap.comp_add, Finset.sum_add_distrib]

lemma add_rmul (M₁ M₂ : HomOp k L L') (T : EndOp k L) :
    rmul (M₁ + M₂) T = rmul M₁ T + rmul M₂ T := by
  funext i l x z; simp [rmul, LinearMap.add_comp, Finset.sum_add_distrib]

lemma sub_rmul (M₁ M₂ : HomOp k L L') (T : EndOp k L) :
    rmul (M₁ - M₂) T = rmul M₁ T - rmul M₂ T := by
  funext i l x z; simp [rmul, LinearMap.sub_comp, Finset.sum_sub_distrib]

lemma neg_rmul (M : HomOp k L L') (T : EndOp k L) : rmul (-M) T = -rmul M T := by
  funext i l x z; simp [rmul]

lemma sum_rmul {ι : Type*} (s : Finset ι) (f : ι → HomOp k L L') (T : EndOp k L) :
    rmul (∑ x ∈ s, f x) T = ∑ x ∈ s, rmul (f x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, add_rmul, ih, Finset.sum_insert ha]

lemma rmul_sum {ι : Type*} (s : Finset ι) (M : HomOp k L L') (f : ι → EndOp k L) :
    rmul M (∑ x ∈ s, f x) = ∑ x ∈ s, rmul M (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, rmul_add, ih, Finset.sum_insert ha]

lemma lmul_assoc (R S : EndOp k L') (M : HomOp k L L') :
    lmul (R * S) M = lmul R (lmul S M) := comp_assoc R S M

lemma rmul_assoc (M : HomOp k L L') (S T : EndOp k L) :
    rmul M (S * T) = rmul (rmul M S) T := (comp_assoc M S T).symm

lemma lmul_rmul_assoc (S : EndOp k L') (M : HomOp k L L') (T : EndOp k L) :
    lmul S (rmul M T) = rmul (lmul S M) T := (comp_assoc S M T).symm

lemma ofPosMat_lmul (f : Vertex → PosMat k m₀) (M : HomOp k L L') (i l : Vertex) (x z : PosVec m₀) :
    lmul (EndOp.ofPosMat (k := k) (L := L') f) M i l x z =
      ∑ y : PosVec m₀, (f l z y) • M i l x y := by
  simp only [lmul]
  rw [Finset.sum_eq_single l]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [EndOp.ofPosMat, LinearMap.smul_comp, LinearMap.id_comp]
  · intro j _ hj; apply Finset.sum_eq_zero; intro y _; simp [EndOp.ofPosMat, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rmul_ofPosMat (M : HomOp k L L') (f : Vertex → PosMat k m₀) (i l : Vertex) (x z : PosVec m₀) :
    rmul M (EndOp.ofPosMat (k := k) (L := L) f) i l x z =
      ∑ y : PosVec m₀, (f i y x) • M i l y z := by
  simp only [rmul]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [EndOp.ofPosMat, LinearMap.comp_smul, LinearMap.comp_id]
  · intro j _ hj; apply Finset.sum_eq_zero; intro y _; simp [EndOp.ofPosMat, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma embedLine_comp_left (a b c : Fin 13) (S : EndOp k L') (M : HomOp k L L') :
    (EndOp.embedLine b c S).comp (embedLine a b M) = embedLine a c (lmul S M) :=
  embedLine_comp a b c S M

lemma embedLine_comp_right (a b c : Fin 13) (M : HomOp k L L') (T : EndOp k L) :
    (embedLine b c M).comp (EndOp.embedLine a b T) = embedLine a c (rmul M T) :=
  embedLine_comp a b c M T

end HomOp

/-- Ring homomorphism `CommonOp k →+* EndOp k X.X` evaluating path polynomials on `X : CRep k m₀`. -/
noncomputable def CRep.evalCommonOp {k : Type u} [Field k] (X : CRep k m₀) : CommonOp k →+* EndOp k X.X where
  toFun T i j x y := X.evalPoly (T i j x y)
  map_one' := by
    funext i j x y
    by_cases h : i = j
    · subst h; by_cases hxy : x = y <;> simp [CommonOp.one_apply, EndOp.one_apply, EndOp.one, hxy]
    · simp [CommonOp.one_apply, EndOp.one_apply, EndOp.one, h]
  map_mul' S T := by
    funext i l x z
    simp only [CommonOp.mul_apply, EndOp.mul_apply, X.evalPoly_sum, X.evalPoly_comp]
  map_zero' := by funext i j x y; simp
  map_add' S T := by funext i j x y; simp [X.evalPoly_add]

lemma CRep.evalMat_embedLineOp (X : CRep k m₀) (a b : Fin 13) (T : CommonOp k) :
    X.evalMat (embedLineOp k a b T) = EndOp.embedLine a b (X.evalCommonOp T) := by
  apply (matrixLinearEquiv _ _).injective
  funext i j α β
  ext v
  change X.evalMat _ (MatrixSpace.single (k := k) (.line a) i α v) j β =
    HomOp.embedLine a b _ (MatrixSpace.single (k := k) (.line a) i α v) j β
  rw [X.evalMat_single]
  cases α with
  | extra ha => cases ha; rw [HomOp.embedLine_extra]; cases β <;> simp [embedLineOp]
  | common h₁ =>
    cases β with
    | extra => simp [embedLineOp, HomOp.embedLine]
    | common h₂ => exact (HomOp.embedLine_single a b (X.evalCommonOp T) i j h₁ h₂ v).symm

end GorensteinSymmetry.Part1
