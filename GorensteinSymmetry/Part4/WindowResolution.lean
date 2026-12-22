module

public import GorensteinSymmetry.Part4.WindowFirstLocalization

/-! # A cell resolution of the row bimodule over the window

Let `L` be the dg algebra of a free graded quiver `T` with generators in degrees `0, -1, -2`
and let `B = Window.dga L`. The row bimodule `R = L³` is not perfect over `B`, but it has a
finite cell resolution `Rres`, the weight-filtered diagonal resolution of the paper's
Proposition "first localization" (2). Its cells are the corner modules

* `L e_v ⊗ (E₀₀ e_v) B` for each vertex `v`, in degree `0`;
* `L e_s ⊗ (E_ww e_t) B` for each generator `g : s → t` of weight `w = -deg g`, shifted
  to degree `deg g - 1`.

Here a corner module is a summand of `L ⊗ B`. Row `w` of `B` consists of rows of `L` whose
`h`-th entry has weight at most `h - w`, so the cells embed into the rows of the diagonal
resolution `DiagRes T`. The differential of `Rres` is the restriction of the one of
`DiagRes T`, transported along that embedding `Φ` with a left inverse `Ψ`.

This file sets up the weight truncation used by `Ψ`. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGraded.Bimodule
open scoped DirectSum TensorProduct

namespace GorensteinSymmetry.Part4

open Part23

universe u

variable {k : Type u} [Field k] {L : DifferentialGradedAlgebra.{u, u} k}

/-! ### Weight truncation -/

variable (L) in
/-- The truncation of `L` to weight at most `h`: keep the homogeneous components of degree at
least `-h`. -/
def wtrunc (h : ℤ) : L.A →ₗ[k] L.A :=
  (DirectSum.decomposeLinearEquiv L.grading).symm.toLinearMap ∘ₗ
    DFinsupp.filterLinearMap k (fun n ↦ L.grading n) (fun n : ℤ ↦ -h ≤ n) ∘ₗ
    (DirectSum.decomposeLinearEquiv L.grading).toLinearMap

lemma wtrunc_of_mem {h n : ℤ} {x : L.A} (hx : x ∈ L.grading n) :
    wtrunc L h x = if -h ≤ n then x else 0 := by
  have hdec : DirectSum.decomposeLinearEquiv L.grading x =
      DFinsupp.single n (⟨x, hx⟩ : L.grading n) := DirectSum.decompose_of_mem L.grading hx
  change (DirectSum.decomposeLinearEquiv L.grading).symm
    (DFinsupp.filter (fun n : ℤ ↦ -h ≤ n) (DirectSum.decomposeLinearEquiv L.grading x)) = _
  rw [hdec]
  split_ifs with hn
  · rw [DFinsupp.filter_single_pos _ _ hn]
    exact DirectSum.decompose_symm_of (ℳ := L.grading) ⟨x, hx⟩
  · rw [DFinsupp.filter_single_neg _ _ hn, map_zero]

lemma wtrunc_mem (h : ℤ) (x : L.A) : wtrunc L h x ∈ windowSub L h := by
  induction x using DirectSum.Decomposition.inductionOn L.grading with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | @homogeneous n x =>
    rw [wtrunc_of_mem x.2]
    split_ifs with hn
    · exact mem_windowSub_of_mem hn x.2
    · exact Submodule.zero_mem _

lemma wtrunc_eq_self {h : ℤ} {x : L.A} (hx : x ∈ windowSub L h) : wtrunc L h x = x := by
  induction hx using Submodule.iSup_induction' with
  | mem n x hx => simp [wtrunc_of_mem hx, n.2]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy]

lemma wtrunc_mem_grading (h : ℤ) {n : ℤ} {x : L.A} (hx : x ∈ L.grading n) :
    wtrunc L h x ∈ L.grading n := by
  rw [wtrunc_of_mem hx]
  split_ifs
  · exact hx
  · exact Submodule.zero_mem _

lemma wtrunc_mul_left {h : ℤ} {e : L.A} (he : e ∈ L.grading 0) (x : L.A) :
    wtrunc L h (e * x) = e * wtrunc L h x := by
  induction x using DirectSum.Decomposition.inductionOn L.grading with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]
  | @homogeneous n x =>
    have hex : e * x ∈ L.grading n := by simpa using SetLike.mul_mem_graded he x.2
    rw [wtrunc_of_mem hex, wtrunc_of_mem x.2]
    split_ifs <;> simp

/-! ### Changing the right factor of a base change -/

section RightBaseMap

variable {B_L B_R C : DifferentialGradedAlgebra.{u, u} k}

/-- `id ⊗ φ : B_L ⊗ B_R → B_L ⊗ C` on base change modules. -/
def rightBaseMap (φ : B_R.A →ₗ[k] C.A) :
    (DifferentialGraded.baseChangeModule B_L B_R).M →ₗ[k]
      (DifferentialGraded.baseChangeModule B_L C).M :=
  let raw : (B_L.grading ᵍ⊗[k] B_R.grading) →ₗ[k] (B_L.grading ᵍ⊗[k] C.grading) :=
    ((GradedTensorProduct.of k B_L.grading C.grading).toLinearMap.comp
      (TensorProduct.map LinearMap.id φ)).comp
      (GradedTensorProduct.of k B_L.grading B_R.grading).symm.toLinearMap
  { toFun := fun z ↦ raw z
    map_add' := fun z w ↦ map_add raw z w
    map_smul' := fun c z ↦ map_smul raw c z }

lemma rightBaseMap_tmul (φ : B_R.A →ₗ[k] C.A) (a : B_L.A) (b : B_R.A) :
    rightBaseMap φ (bcTmul a b) = bcTmul a (φ b) := by
  change (GradedTensorProduct.of k B_L.grading C.grading)
    (TensorProduct.map LinearMap.id φ ((GradedTensorProduct.of k B_L.grading B_R.grading).symm
      ((GradedTensorProduct.of k B_L.grading B_R.grading) (a ⊗ₜ[k] b)))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  rfl

lemma rightBaseMap_gradedTensorMap (φ : B_R.A →ₗ[k] C.A) (f : B_L.A →ₗ[k] B_L.A)
    (g : B_R.A →ₗ[k] B_R.A) (g' : C.A →ₗ[k] C.A) (hφ : ∀ b, φ (g b) = g' (φ b))
    (z : (DifferentialGraded.baseChangeModule B_L B_R).M) :
    rightBaseMap φ (gradedTensorMap f g z) = gradedTensorMap f g' (rightBaseMap φ z) :=
  baseChange_induction
    (fun a b ↦ by rw [gradedTensorMap_tmul, rightBaseMap_tmul, rightBaseMap_tmul,
      gradedTensorMap_tmul, hφ])
    (fun z w hz hw ↦ by rw [map_add, map_add, hz, hw, map_add, map_add]) z

lemma rightBaseMap_shiftedD (φ : B_R.A →ₗ[k] C.A) (hφ : ∀ b, φ (B_R.d b) = C.d (φ b)) (m : ℤ)
    (z : (DifferentialGraded.baseChangeModule B_L B_R).M) :
    rightBaseMap φ (baseChangeShiftedD B_L B_R m z) =
      baseChangeShiftedD B_L C m (rightBaseMap φ z) := by
  change rightBaseMap φ (gradedTensorMap B_L.d LinearMap.id z +
      gradedTensorMap (dgaSignTwist B_L 1 m) B_R.d z) =
    gradedTensorMap B_L.d LinearMap.id (rightBaseMap φ z) +
      gradedTensorMap (dgaSignTwist B_L 1 m) C.d (rightBaseMap φ z)
  rw [map_add, rightBaseMap_gradedTensorMap φ _ _ LinearMap.id (fun _ ↦ rfl),
    rightBaseMap_gradedTensorMap φ _ _ C.d hφ]

lemma rightBaseMap_mem_grading (φ : B_R.A →ₗ[k] C.A)
    (hφ : ∀ q b, b ∈ B_R.grading q → φ b ∈ C.grading q) (n : ℤ)
    (z : (DifferentialGraded.baseChangeModule B_L B_R).M)
    (hz : z ∈ (DifferentialGraded.baseChangeModule B_L B_R).grading n) :
    rightBaseMap φ z ∈ (DifferentialGraded.baseChangeModule B_L C).grading n := by
  have key : ∀ x : B_L.grading ᵍ⊗[k] B_R.grading,
      x ∈ Submodule.span k {x | ∃ p q a b, a ∈ B_L.grading p ∧ b ∈ B_R.grading q ∧ p + q = n ∧
        x = a ᵍ⊗ₜ[k] b} →
      rightBaseMap (B_L := B_L) φ x ∈ (DifferentialGraded.baseChangeModule B_L C).grading n := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, s, a, b, ha, hb, h, rfl⟩ := hx
      exact bcTmul_mem_grading ha (hφ s b hb) h
    | zero =>
      change rightBaseMap φ (0 : (DifferentialGraded.baseChangeModule B_L B_R).M) ∈ _
      rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      convert Submodule.add_mem _ hx hy using 1
      exact map_add (rightBaseMap (B_L := B_L) φ) x y
    | smul c x _ hx =>
      convert Submodule.smul_mem _ c hx using 1
      exact map_smul (rightBaseMap (B_L := B_L) φ) c x
  exact key z hz

lemma rightBaseMap_comp {D : DifferentialGradedAlgebra.{u, u} k} (φ : C.A →ₗ[k] D.A)
    (ψ : B_R.A →ₗ[k] C.A) (z : (DifferentialGraded.baseChangeModule B_L B_R).M) :
    rightBaseMap φ (rightBaseMap ψ z) = rightBaseMap (φ ∘ₗ ψ) z :=
  baseChange_induction (fun a b ↦ by rw [rightBaseMap_tmul, rightBaseMap_tmul, rightBaseMap_tmul]; rfl)
    (fun z w hz hw ↦ by rw [map_add, map_add, map_add, hz, hw]) z

lemma rightBaseMap_congr {φ ψ : B_R.A →ₗ[k] C.A} (h : φ = ψ)
    (z : (DifferentialGraded.baseChangeModule B_L B_R).M) : rightBaseMap φ z = rightBaseMap ψ z := by
  rw [h]

end RightBaseMap

/-! ### Window idempotents and single entries -/

namespace Window

/-- The window idempotent `E_ww e` for a degree-zero cycle idempotent `e` of `L`. -/
def idem (w : Fin 3) (e : DGIdem L) : DGIdem (dga L) where
  val := singleW w w (show e.val ∈ windowSub L ((w : ℤ) - w) by
    rw [sub_self]; exact mem_windowSub_of_mem (n := 0) (by simp) e.mem_zero)
  idem := by
    apply Subtype.ext
    change Matrix.single w w e.val * Matrix.single w w e.val = Matrix.single w w e.val
    rw [Matrix.single_mul_single_same, e.idem]
  mem_zero i j := by
    change Matrix.single w w e.val i j ∈ L.grading 0
    rw [Matrix.single_apply]
    split_ifs
    · exact e.mem_zero
    · exact Submodule.zero_mem _
  d_eq_zero := by
    apply Subtype.ext
    ext i j
    change L.d (Matrix.single w w e.val i j) = 0
    rw [Matrix.single_apply]
    split_ifs
    · exact e.d_eq_zero
    · exact map_zero _

lemma mat_idem (w : Fin 3) (e : DGIdem L) : mat (idem w e).val = Matrix.single w w e.val := rfl

lemma mat_idem_mul_apply (w : Fin 3) (e : DGIdem L) (b : (dga L).A) (i j : Fin 3) :
    mat ((idem w e).val * b) i j = if i = w then e.val * mat b w j else 0 := by
  rw [mat_mul, mat_idem]
  split_ifs with hi
  · subst hi; simp
  · simp [hi]

/-- `t ↦ E_wh · trunc_{h - w}(t)`, the single-entry window matrix. -/
def singleT (w h : Fin 3) : L.A →ₗ[k] (dga L).A where
  toFun t := singleW w h (wtrunc_mem ((h : ℤ) - w) t)
  map_add' t t' := by
    apply Subtype.ext
    change Matrix.single w h (wtrunc L _ (t + t')) =
      Matrix.single w h (wtrunc L _ t) + Matrix.single w h (wtrunc L _ t')
    rw [map_add, Matrix.single_add]
  map_smul' c t := by
    apply Subtype.ext
    change Matrix.single w h (wtrunc L _ (c • t)) = c • Matrix.single w h (wtrunc L _ t)
    rw [map_smul, Matrix.smul_single]

lemma mat_singleT (w h : Fin 3) (t : L.A) :
    mat (singleT w h t) = Matrix.single w h (wtrunc L ((h : ℤ) - w) t) := rfl

/-- The `(i, j)` entry of a window element. -/
def entryD (i j : Fin 3) : (dga L).A →ₗ[k] L.A := entry i j

lemma entryD_apply (i j : Fin 3) (b : (dga L).A) : entryD i j b = mat b i j := rfl

lemma sum_singleT_entryD_idem_mul (w : Fin 3) (e : DGIdem L) (b : (dga L).A) :
    ∑ h, singleT w h (entryD w h ((idem w e).val * b)) = (idem w e).val * b := by
  apply Subtype.ext
  ext i j
  change (∑ h, mat (singleT w h (entryD w h ((idem w e).val * b)))) i j =
    mat ((idem w e).val * b) i j
  simp only [mat_singleT, entryD_apply, Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j (fun h _ hh ↦ by simp [hh]) (by simp)]
  by_cases hi : w = i
  · subst hi
    simp only [true_and, ite_true]
    exact wtrunc_eq_self (((idem w e).val * b).2 w j)
  · simp only [hi, false_and, ite_false]
    rw [mat_idem_mul_apply]
    simp [Ne.symm hi]

end Window

lemma bcTmul_sum_right {B_L B_R : DifferentialGradedAlgebra.{u, u} k} {ι : Type*} (s : Finset ι)
    (a : B_L.A) (f : ι → B_R.A) :
    bcTmul (B_R := B_R) a (∑ i ∈ s, f i) = ∑ i ∈ s, bcTmul a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bcTmul_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, bcTmul_add_right, ih]

/-! ### Row and column maps between corner modules -/

section RowCol

variable (p q : DGIdem L) (w : Fin 3)

/-- Elements of `L ⊗ L` whose right factors have weight at most `m`. -/
def wtSpan (m : ℤ) : Submodule k (DifferentialGraded.baseChangeModule L L).M :=
  Submodule.span k {x | ∃ a s, s ∈ windowSub L m ∧ x = bcTmul a s}

lemma wtSpan_mono {m m' : ℤ} (h : m ≤ m') : wtSpan (L := L) m ≤ wtSpan m' :=
  Submodule.span_mono fun _ ⟨a, s, hs, hx⟩ ↦ ⟨a, s, windowSub_mono h hs, hx⟩

lemma bcTmul_mem_wtSpan {m : ℤ} (a : L.A) {s : L.A} (hs : s ∈ windowSub L m) :
    bcTmul a s ∈ wtSpan (L := L) m :=
  Submodule.subset_span ⟨a, s, hs, rfl⟩

lemma rightBaseMap_wtrunc_mem_wtSpan (m : ℤ) (x : (DifferentialGraded.baseChangeModule L L).M) :
    rightBaseMap (wtrunc L m) x ∈ wtSpan (L := L) m :=
  baseChange_induction (fun a b ↦ by rw [rightBaseMap_tmul]; exact bcTmul_mem_wtSpan a (wtrunc_mem m b))
    (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy) x

lemma rightBaseMap_wtrunc_of_mem_wtSpan {m : ℤ} {x : (DifferentialGraded.baseChangeModule L L).M}
    (hx : x ∈ wtSpan (L := L) m) : rightBaseMap (wtrunc L m) x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    rw [rightBaseMap_tmul, wtrunc_eq_self hs]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

/-- The row map: an element of `L p ⊗ (E_ww q) B` read as its row `w`, a row of `L p ⊗ q L`. -/
def rowMap : (cornerMod p (Window.idem w q)).M →ₗ[k] (Fin 3 → (cornerMod p q).M) where
  toFun z h := ⟨rightBaseMap (Window.entryD w h) z.1, by
    change gradedTensorMap (LinearMap.mulRight k p.val) (LinearMap.mulLeft k q.val)
      (rightBaseMap (Window.entryD w h) z.1) = _
    rw [← rightBaseMap_gradedTensorMap (Window.entryD w h) _
      (LinearMap.mulLeft k (Window.idem w q).val) _ (fun b ↦ by
        change Window.mat ((Window.idem w q).val * b) w h = q.val * Window.mat b w h
        rw [Window.mat_idem_mul_apply]; simp)]
    exact congrArg _ z.2⟩
  map_add' z z' := funext fun h ↦ Subtype.ext (by
    change rightBaseMap (Window.entryD w h) (z.1 + z'.1) =
      rightBaseMap (Window.entryD w h) z.1 + rightBaseMap (Window.entryD w h) z'.1
    exact map_add _ _ _)
  map_smul' c z := funext fun h ↦ Subtype.ext (by
    change rightBaseMap (Window.entryD w h) (c • z.1) = c • rightBaseMap (Window.entryD w h) z.1
    exact map_smul _ _ _)

lemma rowMap_apply (z : (cornerMod p (Window.idem w q)).M) (h : Fin 3) :
    (rowMap p q w z h).1 = rightBaseMap (Window.entryD w h) z.1 := rfl

/-- The column map, a left inverse of `rowMap`: a row of `L p ⊗ q L` truncated to weights
`h - w` and put into row `w`. -/
def colMap : (Fin 3 → (cornerMod p q).M) →ₗ[k] (cornerMod p (Window.idem w q)).M where
  toFun y := ⟨∑ h, rightBaseMap (Window.singleT w h) (y h).1, by
    change gradedTensorMap (LinearMap.mulRight k p.val)
      (LinearMap.mulLeft k (Window.idem w q).val) (∑ h, rightBaseMap (Window.singleT w h) (y h).1) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← rightBaseMap_gradedTensorMap (Window.singleT w h) _ (LinearMap.mulLeft k q.val) _
      (fun t ↦ by
        apply Subtype.ext
        change Matrix.single w h (wtrunc L _ (q.val * t)) =
          Matrix.single w w q.val * Matrix.single w h (wtrunc L _ t)
        rw [wtrunc_mul_left q.mem_zero, Matrix.single_mul_single_same])]
    exact congrArg _ (y h).2⟩
  map_add' y y' := Subtype.ext (by
    simp only [Pi.add_apply]
    change ∑ h, rightBaseMap (Window.singleT w h) ((y h).1 + (y' h).1) = _
    simp only [map_add, Finset.sum_add_distrib]; rfl)
  map_smul' c y := Subtype.ext (by
    simp only [Pi.smul_apply]
    change ∑ h, rightBaseMap (Window.singleT w h) (c • (y h).1) = _
    simp only [map_smul, ← Finset.smul_sum]; rfl)

lemma colMap_apply (y : Fin 3 → (cornerMod p q).M) :
    (colMap p q w y).1 = ∑ h, rightBaseMap (Window.singleT w h) (y h).1 := rfl

lemma colMap_rowMap (z : (cornerMod p (Window.idem w q)).M) : colMap p q w (rowMap p q w z) = z := by
  apply Subtype.ext
  rw [colMap_apply]
  simp only [rowMap_apply]
  have key : ∀ x : (DifferentialGraded.baseChangeModule L (Window.dga L)).M,
      ∑ h, rightBaseMap (Window.singleT w h) (rightBaseMap (Window.entryD w h)
        (gradedTensorMap (LinearMap.mulRight k p.val)
          (LinearMap.mulLeft k (Window.idem w q).val) x)) =
      gradedTensorMap (LinearMap.mulRight k p.val) (LinearMap.mulLeft k (Window.idem w q).val) x :=
    fun x ↦ baseChange_induction (fun a b ↦ by
      simp only [gradedTensorMap_tmul, rightBaseMap_tmul, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply]
      rw [← bcTmul_sum_right, Window.sum_singleT_entryD_idem_mul])
      (fun x y hx hy ↦ by simp only [map_add, Finset.sum_add_distrib, hx, hy]) x
  have hz : gradedTensorMap (LinearMap.mulRight k p.val)
      (LinearMap.mulLeft k (Window.idem w q).val) z.1 = z.1 := z.2
  rw [← hz]
  exact key z.1

lemma rightBaseMap_entryD_mem_wtSpan (h : Fin 3)
    (x : (DifferentialGraded.baseChangeModule L (Window.dga L)).M) :
    rightBaseMap (Window.entryD w h) x ∈ wtSpan (L := L) ((h : ℤ) - w) :=
  baseChange_induction (fun a b ↦ by rw [rightBaseMap_tmul]; exact bcTmul_mem_wtSpan a (b.2 w h))
    (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy) x

lemma rowMap_mem_wtSpan (z : (cornerMod p (Window.idem w q)).M) (h : Fin 3) :
    (rowMap p q w z h).1 ∈ wtSpan (L := L) ((h : ℤ) - w) :=
  rightBaseMap_entryD_mem_wtSpan w h z.1

lemma rowMap_colMap (y : Fin 3 → (cornerMod p q).M)
    (hy : ∀ h : Fin 3, (y h).1 ∈ wtSpan (L := L) ((h : ℤ) - w)) : rowMap p q w (colMap p q w y) = y := by
  funext h
  apply Subtype.ext
  rw [rowMap_apply, colMap_apply, map_sum]
  simp only [rightBaseMap_comp]
  rw [Finset.sum_eq_single h]
  · rw [rightBaseMap_congr (φ := Window.entryD w h ∘ₗ Window.singleT w h) (ψ := wtrunc L _)
      (LinearMap.ext fun t ↦ by
        change Window.mat (Window.singleT w h t) w h = _
        rw [Window.mat_singleT, Matrix.single_apply_same])]
    exact rightBaseMap_wtrunc_of_mem_wtSpan (hy h)
  · intro h' _ hh'
    rw [rightBaseMap_congr (φ := Window.entryD w h ∘ₗ Window.singleT w h') (ψ := 0)
      (LinearMap.ext fun t ↦ by
        change Window.mat (Window.singleT w h' t) w h = 0
        rw [Window.mat_singleT]; simp [hh'])]
    exact baseChange_induction (motive := fun x ↦ rightBaseMap (B_L := L) (B_R := L)
        (0 : L.A →ₗ[k] L.A) x = 0)
      (fun a b ↦ by rw [rightBaseMap_tmul]; exact bcTmul_zero_right a)
      (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero]) _
  · intro hh; exact absurd (Finset.mem_univ h) hh

lemma rowMap_d (m : ℤ) (z : (shiftedCornerMod p (Window.idem w q) m).M) (h : Fin 3) :
    rowMap p q w ((shiftedCornerMod p (Window.idem w q) m).d z) h =
      (shiftedCornerMod p q m).d (rowMap p q w z h) := by
  apply Subtype.ext
  change rightBaseMap (Window.entryD w h) (baseChangeShiftedD L (Window.dga L) m z.1) =
    baseChangeShiftedD L L m (rightBaseMap (Window.entryD w h) z.1)
  exact rightBaseMap_shiftedD (C := L) (Window.entryD w h) (fun _ ↦ rfl) m z.1

lemma rowMap_op_smul (b : (Window.dga L).A) (z : (cornerMod p (Window.idem w q)).M) (h : Fin 3) :
    (rowMap p q w (MulOpposite.op b • z) h).1 =
      ∑ l, MulOpposite.op (Window.mat b l h) • (rowMap p q w z l).1 := by
  change rightBaseMap (Window.entryD w h) (MulOpposite.op b • z.1) =
    ∑ l, MulOpposite.op (Window.mat b l h) • rightBaseMap (Window.entryD w l) z.1
  refine baseChange_induction (motive := fun x ↦ rightBaseMap (Window.entryD w h)
      (MulOpposite.op b • x) = ∑ l, MulOpposite.op (Window.mat b l h) •
        rightBaseMap (Window.entryD w l) x) (fun a b' ↦ ?_)
    (fun x y hx hy ↦ by simp only [smul_add, map_add, hx, hy, Finset.sum_add_distrib]) z.1
  rw [bcTmul_smul_right, rightBaseMap_tmul]
  simp only [rightBaseMap_tmul, bcTmul_smul_right, Window.entryD_apply, Window.mat_mul,
    Matrix.mul_apply]
  exact bcTmul_sum_right _ _ _

lemma rowMap_mem_grading (m n : ℤ) (z : (shiftedCornerMod p (Window.idem w q) m).M)
    (hz : z ∈ (shiftedCornerMod p (Window.idem w q) m).grading n) (h : Fin 3) :
    rowMap p q w z h ∈ (shiftedCornerMod p q m).grading n :=
  rightBaseMap_mem_grading _ (fun _ b hb ↦ Window.mat_mem_grading hb w h) _ z.1 hz

lemma colMap_mem_grading (m n : ℤ) (y : Fin 3 → (shiftedCornerMod p q m).M)
    (hy : ∀ h, y h ∈ (shiftedCornerMod p q m).grading n) :
    colMap p q w y ∈ (shiftedCornerMod p (Window.idem w q) m).grading n := by
  change ∑ h, rightBaseMap (Window.singleT w h) (y h).1 ∈
    (DifferentialGraded.baseChangeModule L (Window.dga L)).grading (n - m)
  refine Submodule.sum_mem _ fun h _ ↦ rightBaseMap_mem_grading _ (fun s t ht ↦ ?_) _ _ (hy h)
  intro i j
  change Window.mat (Window.singleT w h t) i j ∈ L.grading s
  rw [Window.mat_singleT, Matrix.single_apply]
  split_ifs
  · exact wtrunc_mem_grading _ ht
  · exact Submodule.zero_mem _

lemma rowMap_leftMul (a : L.A) (z : (cornerMod p (Window.idem w q)).M) (h : Fin 3) :
    (rowMap p q w (@HSMul.hSMul _ _ _ (@instHSMul _ _ (cornerLeftModule p (Window.idem w q)).toSMul)
      a z) h).1 = baseChangeLeftMul a (rowMap p q w z h).1 := by
  change rightBaseMap (Window.entryD w h) (baseChangeLeftMul a z.1) =
    baseChangeLeftMul a (rightBaseMap (Window.entryD w h) z.1)
  exact rightBaseMap_gradedTensorMap (C := L) (Window.entryD w h) (LinearMap.mulLeft k a)
    LinearMap.id LinearMap.id (fun _ ↦ rfl) z.1

end RowCol

/-! ### The weight filtration on the diagonal resolution -/

section CellGood

variable (T : FreeGradedQuiverDGA k)

/-- The identity matrix representation of `T` on its path algebra. -/
abbrev R₀ : MatrixRep T T.toDGA := MatrixRep.ofHom T (DifferentialGradedAlgebra.idHom T.toDGA)

/-- The cells of the diagonal resolution `DiagRes T`. -/
abbrev DCell := CellIdx T (R₀ T) (R₀ T)

variable {T}

/-- The weight of a cell: `0` for a vertex, `-deg g` for a generator `g`. -/
def cellWt : DCell T → ℤ
  | Sum.inl _ => 0
  | Sum.inr ⟨g, _, _⟩ => -T.deg g

lemma cellWt_nonneg (i : DCell T) : 0 ≤ cellWt i := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact le_rfl
  · have := T.deg_nonpos g; simp only [cellWt]; omega

/-- The underlying element of `L ⊗ L` of a cell component. -/
def cellVal : (i : DCell T) → (cellPiece T (R₀ T) (R₀ T) i).M →
    (DifferentialGraded.baseChangeModule T.toDGA T.toDGA).M
  | Sum.inl _ => fun z ↦ z.1
  | Sum.inr _ => fun z ↦ z.1

@[simp] lemma cellVal_inl (v : T.V) (α β : PUnit) (z : (cellPiece T (R₀ T) (R₀ T) (Sum.inl ⟨v, α, β⟩)).M) :
    cellVal (Sum.inl ⟨v, α, β⟩) z = z.1 := rfl

@[simp] lemma cellVal_inr (g : T.G) (α β : PUnit) (z : (cellPiece T (R₀ T) (R₀ T) (Sum.inr ⟨g, α, β⟩)).M) :
    cellVal (Sum.inr ⟨g, α, β⟩) z = z.1 := rfl

lemma cellVal_add (i : DCell T) (x y : (cellPiece T (R₀ T) (R₀ T) i).M) :
    cellVal i (x + y) = cellVal i x + cellVal i y := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

lemma cellVal_smul (i : DCell T) (c : k) (x : (cellPiece T (R₀ T) (R₀ T) i).M) :
    cellVal i (c • x) = c • cellVal i x := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

lemma cellVal_zero (i : DCell T) : cellVal i (0 : (cellPiece T (R₀ T) (R₀ T) i).M) = 0 := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

variable (T) in
/-- The weight-`≤ m` part of the diagonal resolution: on each cell of weight `w` the right
factor has weight at most `m - w`. -/
def cellGood (m : ℤ) : Submodule k (CellCarrier T (R₀ T) (R₀ T)) where
  carrier := {z | ∀ i, cellVal i (z i) ∈ wtSpan (L := T.toDGA) (m - cellWt i)}
  add_mem' {z z'} hz hz' i := by
    rw [Pi.add_apply, cellVal_add]; exact Submodule.add_mem _ (hz i) (hz' i)
  zero_mem' i := by rw [Pi.zero_apply, cellVal_zero]; exact Submodule.zero_mem _
  smul_mem' c z hz i := by
    rw [Pi.smul_apply, cellVal_smul]; exact Submodule.smul_mem _ c (hz i)

lemma mem_cellGood {m : ℤ} {z : CellCarrier T (R₀ T) (R₀ T)} :
    z ∈ cellGood T m ↔ ∀ i, cellVal i (z i) ∈ wtSpan (L := T.toDGA) (m - cellWt i) := Iff.rfl

lemma cellGood_mono {m m' : ℤ} (h : m ≤ m') : cellGood T m ≤ cellGood T m' :=
  fun _ hz i ↦ wtSpan_mono (by omega) (hz i)

lemma cell0_mem_cellGood {m : ℤ} (v : T.V) (α β : PUnit) (a : T.toDGA.A) {s : T.toDGA.A}
    (hs : s ∈ windowSub T.toDGA m) :
    cell0 (R_L := R₀ T) (R_R := R₀ T) v α β a s ∈ cellGood T m := by
  rw [mem_cellGood]
  intro i
  by_cases hi : i = Sum.inl ⟨v, α, β⟩
  · subst hi
    rw [cell0_apply_eq]
    change bcTmul _ _ ∈ _
    refine bcTmul_mem_wtSpan _ ?_
    simpa [cellWt] using mul_mem_windowSub (h := 0)
      (mem_windowSub_of_mem (n := 0) (by simp) ((R₀ T).idem β).mem_zero) hs
  · rw [cell0_apply_ne _ _ _ _ _ hi, cellVal_zero]; exact Submodule.zero_mem _

lemma cell1_mem_cellGood {m : ℤ} (g : T.G) (α β : PUnit) (a : T.toDGA.A) {s : T.toDGA.A}
    (hs : s ∈ windowSub T.toDGA (m + T.deg g)) :
    cell1 (R_L := R₀ T) (R_R := R₀ T) g α β a s ∈ cellGood T m := by
  rw [mem_cellGood]
  intro i
  by_cases hi : i = Sum.inr ⟨g, α, β⟩
  · subst hi
    rw [cell1_apply_eq]
    change bcTmul _ _ ∈ _
    refine bcTmul_mem_wtSpan _ ?_
    have := mul_mem_windowSub (h := 0)
      (mem_windowSub_of_mem (n := 0) (by simp) ((R₀ T).idem (v := T.tgt g) β).mem_zero) hs
    simp only [cellWt]
    convert this using 2; ring
  · rw [cell1_apply_ne _ _ _ _ _ hi, cellVal_zero]; exact Submodule.zero_mem _

lemma wtSpan_op_smul {m r : ℤ} {x : (DifferentialGraded.baseChangeModule T.toDGA T.toDGA).M}
    (hx : x ∈ wtSpan (L := T.toDGA) m) {t : T.toDGA.A} (ht : t ∈ windowSub T.toDGA r) :
    MulOpposite.op t • x ∈ wtSpan (L := T.toDGA) (m + r) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    rw [bcTmul_smul_right]
    exact bcTmul_mem_wtSpan a (mul_mem_windowSub hs ht)
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx

lemma op_smul_mem_cellGood {m r : ℤ} {z : CellCarrier T (R₀ T) (R₀ T)} (hz : z ∈ cellGood T m)
    {t : T.toDGA.A} (ht : t ∈ windowSub T.toDGA r) :
    MulOpposite.op t • z ∈ cellGood T (m + r) := by
  rw [mem_cellGood] at hz ⊢
  intro i
  have := wtSpan_op_smul (hz i) ht
  rw [show m + r - cellWt i = m - cellWt i + r by ring]
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> exact this

lemma wtSpan_leftMul {m : ℤ} {x : (DifferentialGraded.baseChangeModule T.toDGA T.toDGA).M}
    (hx : x ∈ wtSpan (L := T.toDGA) m) (a : T.toDGA.A) :
    baseChangeLeftMul a x ∈ wtSpan (L := T.toDGA) m := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a', s, hs, rfl⟩ := hx
    rw [baseChangeLeftMul_tmul]
    exact bcTmul_mem_wtSpan _ hs
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma cellLeftSMul_mem_cellGood {m : ℤ} {z : CellCarrier T (R₀ T) (R₀ T)} (hz : z ∈ cellGood T m)
    (a : T.toDGA.A) : cellLeftSMul a z ∈ cellGood T m := by
  rw [mem_cellGood] at hz ⊢
  intro i
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact wtSpan_leftMul (hz _) a
  · exact wtSpan_leftMul (hz _) a

lemma wtSpan_shiftedD {m : ℤ} (n : ℤ)
    {x : (DifferentialGraded.baseChangeModule T.toDGA T.toDGA).M}
    (hx : x ∈ wtSpan (L := T.toDGA) m) :
    baseChangeShiftedD T.toDGA T.toDGA n x ∈ wtSpan (L := T.toDGA) m := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    induction a using DirectSum.Decomposition.inductionOn T.toDGA.grading with
    | zero => rw [bcTmul_zero_left, map_zero]; exact Submodule.zero_mem _
    | add a a' ha ha' => rw [bcTmul_add_left, map_add]; exact Submodule.add_mem _ ha ha'
    | @homogeneous r a =>
      rw [baseChangeShiftedD_tmul n a]
      refine Submodule.add_mem _ (bcTmul_mem_wtSpan _ hs) ?_
      exact zsmul_mem (bcTmul_mem_wtSpan (L := T.toDGA) a.1 (d_mem_windowSub hs)) _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma cellDiagD_mem_cellGood {m : ℤ} {z : CellCarrier T (R₀ T) (R₀ T)} (hz : z ∈ cellGood T m) :
    cellDiagD (R₀ T) (R₀ T) z ∈ cellGood T m := by
  rw [mem_cellGood] at hz ⊢
  intro i
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · exact wtSpan_shiftedD _ (hz _)
  · exact wtSpan_shiftedD _ (hz _)

/-! #### Generators of the weight filtration -/

/-- Projection `L ⊗ L → L p ⊗ q L`. -/
def cornerProj {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (p : DGIdem B_L) (q : DGIdem B_R) :
    (DifferentialGraded.baseChangeModule B_L B_R).M →ₗ[k] (cornerMod p q).M where
  toFun y := ⟨(cornerIdem p q).toFun y, by
    change (cornerIdem p q).toFun ((cornerIdem p q).toFun y) = _
    exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (cornerIdem_idem p q)) y⟩
  map_add' y y' := Subtype.ext (map_add (cornerIdem p q).toFun y y')
  map_smul' c y := Subtype.ext (map_smul (cornerIdem p q).toFun c y)

lemma cornerProj_tmul {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (p : DGIdem B_L)
    (q : DGIdem B_R) (a : B_L.A) (b : B_R.A) : cornerProj p q (bcTmul a b) = cornerTmul p q a b :=
  Subtype.ext (by
    change gradedTensorMap (LinearMap.mulRight k p.val) (LinearMap.mulLeft k q.val) (bcTmul a b) = _
    rw [gradedTensorMap_tmul]; rfl)

lemma cornerProj_val {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (p : DGIdem B_L)
    (q : DGIdem B_R) (x : (cornerMod p q).M) : cornerProj p q x.1 = x := Subtype.ext x.2

variable (T) in
/-- Pure cells with right factor of weight at most the allowed bound. -/
def cellGen (m : ℤ) : Set (CellCarrier T (R₀ T) (R₀ T)) :=
  {z | (∃ v α β a s, s ∈ windowSub T.toDGA m ∧ z = cell0 v α β a s) ∨
    (∃ g α β a s, s ∈ windowSub T.toDGA (m + T.deg g) ∧ z = cell1 g α β a s)}

lemma single_mem_span_cellGen {m : ℤ} (i : DCell T) (x : (cellPiece T (R₀ T) (R₀ T) i).M)
    (hx : cellVal i x ∈ wtSpan (L := T.toDGA) (m - cellWt i)) :
    Pi.single i x ∈ Submodule.span k (cellGen T m) := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
  · have key : ∀ y ∈ wtSpan (L := T.toDGA) (m - 0),
        (Pi.single (Sum.inl ⟨v, α, β⟩) (cornerProj ((R₀ T).idem α) ((R₀ T).idem β) y :
          (cellPiece T (R₀ T) (R₀ T) (Sum.inl ⟨v, α, β⟩)).M) : CellCarrier T (R₀ T) (R₀ T)) ∈
          Submodule.span k (cellGen T m) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, s, hs, rfl⟩ := hy
        rw [cornerProj_tmul]
        exact Submodule.subset_span (Or.inl ⟨v, α, β, a, s, by simpa using hs, rfl⟩)
      | zero => rw [map_zero]; convert Submodule.zero_mem _; exact Pi.single_zero _
      | add y y' _ _ hy hy' =>
        rw [map_add]; convert Submodule.add_mem _ hy hy' using 1; exact Pi.single_add _ _ _
      | smul c y _ hy =>
        rw [map_smul]; convert Submodule.smul_mem _ c hy using 1; exact Pi.single_smul _ _ _
    convert key _ hx using 2; exact congrArg _ (cornerProj_val _ _ x).symm
  · have key : ∀ y ∈ wtSpan (L := T.toDGA) (m - -T.deg g),
        (Pi.single (Sum.inr ⟨g, α, β⟩) (cornerProj ((R₀ T).idem α) ((R₀ T).idem β) y :
          (cellPiece T (R₀ T) (R₀ T) (Sum.inr ⟨g, α, β⟩)).M) : CellCarrier T (R₀ T) (R₀ T)) ∈
          Submodule.span k (cellGen T m) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, s, hs, rfl⟩ := hy
        rw [cornerProj_tmul]
        exact Submodule.subset_span (Or.inr ⟨g, α, β, a, s, by simpa using hs, rfl⟩)
      | zero => rw [map_zero]; convert Submodule.zero_mem _; exact Pi.single_zero _
      | add y y' _ _ hy hy' =>
        rw [map_add]; convert Submodule.add_mem _ hy hy' using 1; exact Pi.single_add _ _ _
      | smul c y _ hy =>
        rw [map_smul]; convert Submodule.smul_mem _ c hy using 1; exact Pi.single_smul _ _ _
    convert key _ hx using 2; exact congrArg _ (cornerProj_val _ _ x).symm

lemma cellGood_le_span (m : ℤ) : cellGood T m ≤ Submodule.span k (cellGen T m) := by
  intro z hz
  rw [← Finset.univ_sum_single z]
  exact Submodule.sum_mem _ fun i _ ↦ single_mem_span_cellGen i (z i) (hz i)

lemma cellGen_subset (m : ℤ) : cellGen T m ⊆ cellGood T m := by
  rintro z (⟨v, α, β, a, s, hs, rfl⟩ | ⟨g, α, β, a, s, hs, rfl⟩)
  · exact cell0_mem_cellGood v α β a hs
  · exact cell1_mem_cellGood g α β a hs

/-- A linear map preserves the weight filtration once it does so on homogeneous pure cells. -/
lemma map_mem_cellGood {m m' : ℤ} (φ : CellCarrier T (R₀ T) (R₀ T) →ₗ[k] CellCarrier T (R₀ T) (R₀ T))
    (h0 : ∀ v α β r a s, a ∈ T.toDGA.grading r → s ∈ windowSub T.toDGA m →
      φ (cell0 v α β a s) ∈ cellGood T m')
    (h1 : ∀ g α β r a s, a ∈ T.toDGA.grading r → s ∈ windowSub T.toDGA (m + T.deg g) →
      φ (cell1 g α β a s) ∈ cellGood T m')
    {z : CellCarrier T (R₀ T) (R₀ T)} (hz : z ∈ cellGood T m) : φ z ∈ cellGood T m' := by
  suffices key : ∀ z ∈ Submodule.span k (cellGen T m), φ z ∈ cellGood T m' from
    key z (cellGood_le_span m hz)
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨v, α, β, a, s, hs, rfl⟩ | ⟨g, α, β, a, s, hs, rfl⟩
    · induction a using DirectSum.Decomposition.inductionOn T.toDGA.grading with
      | zero => rw [cell0_zero_left, map_zero]; exact Submodule.zero_mem _
      | add a a' ha ha' => rw [cell0_add_left, map_add]; exact Submodule.add_mem _ ha ha'
      | @homogeneous r a => exact h0 v α β r a s a.2 hs
    · induction a using DirectSum.Decomposition.inductionOn T.toDGA.grading with
      | zero => rw [cell1_zero_left, map_zero]; exact Submodule.zero_mem _
      | add a a' ha ha' => rw [cell1_add_left, map_add]; exact Submodule.add_mem _ ha ha'
      | @homogeneous r a => exact h1 g α β r a s a.2 hs
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma windowSub_of_mem' {h n : ℤ} (hn : n = h) {a : T.toDGA.A} (ha : a ∈ windowSub T.toDGA n) :
    a ∈ windowSub T.toDGA h := hn ▸ ha

lemma cellDerivPath_mem_cellGood {u v : T.V} (p : GPath T.toFreeGradedQuiver u v) (α : PUnit)
    (β : PUnit) :
    cellDerivPath (R₀ T) (R₀ T) p α β ∈ cellGood T (-p.deg) := by
  induction p generalizing α with
  | nil v => exact Submodule.zero_mem _
  | cons g p ih =>
    have hg := T.deg_nonpos g
    simp only [cellDerivPath, GPath.deg_cons]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun γ _ ↦ cell1_mem_cellGood _ _ _ _ ?_)
      (zsmul_mem (Submodule.sum_mem _ fun γ _ ↦ cellGood_mono (by omega)
        (cellLeftSMul_mem_cellGood (ih γ) _)) _)
    exact mem_windowSub_of_mem (by omega) ((R₀ T).evalPath_mem p γ β)

lemma cellDeriv_mem_cellGood (u v : T.V) (α β : PUnit) {n : ℤ}
    {x : PathAlg k T.toFreeGradedQuiver} (hx : x ∈ PathAlg.grading (k := k) n) :
    cellDeriv (R₀ T) (R₀ T) u v α β x ∈ cellGood T (-n) := by
  rw [← PathAlg.sum_coeff_smul_ofWord x, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdeg : w.path.deg = n := hx w (Finsupp.mem_support_iff.mp hw)
  simp only [cellDeriv, PathAlg.liftWord_ofWord]
  split_ifs with hu hv
  · subst hu; subst hv; simpa [hdeg] using cellDerivPath_mem_cellGood w.path α β
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

lemma matGen_mem_windowSub (g : T.G) (α β : PUnit) :
    (R₀ T).matGen g α β ∈ windowSub T.toDGA (-T.deg g) :=
  mem_windowSub_of_mem (by omega) ((R₀ T).matGen_mem g α β)

lemma idem_mul_mem_windowSub {h : ℤ} {v : T.V} (β : PUnit) {s : T.toDGA.A}
    (hs : s ∈ windowSub T.toDGA h) : ((R₀ T).idem (v := v) β).val * s ∈ windowSub T.toDGA h := by
  simpa using mul_mem_windowSub (h := 0)
    (mem_windowSub_of_mem (n := 0) (by simp) ((R₀ T).idem (v := v) β).mem_zero) hs

lemma cellPhi_mem_cellGood {m : ℤ} {z : CellCarrier T (R₀ T) (R₀ T)} (hz : z ∈ cellGood T m) :
    cellPhi (R₀ T) (R₀ T) z ∈ cellGood T m := by
  refine map_mem_cellGood _ (fun v α β r a s _ _ ↦ ?_) (fun g α β r a s ha hs ↦ ?_) hz
  · rw [cellPhi_cell0]; exact Submodule.zero_mem _
  · have hg := T.deg_nonpos g
    rw [cellPhi_cell1 _ _ g α β ha s]
    refine zsmul_mem (Submodule.sub_mem _ (Submodule.sum_mem _ fun α' _ ↦
      cell0_mem_cellGood _ _ _ _ (windowSub_mono (by omega) hs))
      (Submodule.sum_mem _ fun β' _ ↦ cell0_mem_cellGood _ _ _ _ ?_)) _
    exact windowSub_of_mem' (by ring) (mul_mem_windowSub (matGen_mem_windowSub g β' β) hs)

lemma cellTwist_mem_cellGood {m : ℤ} {z : CellCarrier T (R₀ T) (R₀ T)} (hz : z ∈ cellGood T m) :
    cellTwist (R₀ T) (R₀ T) z ∈ cellGood T m := by
  refine map_mem_cellGood _ (fun v α β r a s _ _ ↦ ?_) (fun g α β r a s ha hs ↦ ?_) hz
  · rw [cellTwist_cell0]; exact Submodule.zero_mem _
  · rw [cellTwist_cell1 _ _ g α β ha s]
    refine zsmul_mem (x := cellLeftSMul _ _) ?_ _
    refine cellLeftSMul_mem_cellGood (T := T) ?_ _
    have h1 := cellDeriv_mem_cellGood (T := T) (T.src g) (T.tgt g) α β (T.dGen_deg g)
    have h2 := op_smul_mem_cellGood h1 (idem_mul_mem_windowSub (v := T.tgt g) β hs)
    exact cellGood_mono (by omega) h2

lemma cellTotalD_mem_cellGood {m : ℤ} {z : CellCarrier T (R₀ T) (R₀ T)} (hz : z ∈ cellGood T m) :
    cellTotalD (R₀ T) (R₀ T) z ∈ cellGood T m := by
  simp only [cellTotalD, LinearMap.add_apply]
  exact Submodule.add_mem _ (Submodule.add_mem _ (cellDiagD_mem_cellGood hz)
    (cellTwist_mem_cellGood hz)) (cellPhi_mem_cellGood hz)

end CellGood

/-! ### The window resolution of the rows bimodule -/

section Res

variable {T : FreeGradedQuiverDGA k} (hT : ∀ g, -2 ≤ T.deg g)

/-- The weight of a cell as a row index of the window. -/
def cellW (i : DCell T) : Fin 3 :=
  ⟨(cellWt i).toNat, by
    rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩
    · simp [cellWt]
    · have := hT g; simp only [cellWt]; omega⟩

lemma cellW_coe (i : DCell T) : (((cellW hT i : ℕ)) : ℤ) = cellWt i := by
  have := cellWt_nonneg i
  simp only [cellW]; omega

/-- Left idempotent of a cell. -/
def cellPL : DCell T → DGIdem T.toDGA
  | Sum.inl ⟨_, α, _⟩ => (R₀ T).idem α
  | Sum.inr ⟨_, α, _⟩ => (R₀ T).idem α

/-- Right idempotent of a cell. -/
def cellPR : DCell T → DGIdem T.toDGA
  | Sum.inl ⟨_, _, β⟩ => (R₀ T).idem β
  | Sum.inr ⟨_, _, β⟩ => (R₀ T).idem β

/-- Degree shift of a cell. -/
def cellShift : DCell T → ℤ
  | Sum.inl _ => 0
  | Sum.inr ⟨g, _, _⟩ => T.deg g - 1

/-- The cell pieces of the window resolution. -/
def resPiece (i : DCell T) : DifferentialGradedModule.{u, u, u} (Window.dga T.toDGA) :=
  shiftedCornerMod (cellPL i) (Window.idem (cellW hT i) (cellPR i)) (cellShift i)

/-- The identification of a uniform corner with a cell piece. -/
def toC : (i : DCell T) → (cornerMod (cellPL i) (cellPR i)).M →ₗ[k] (cellPiece T (R₀ T) (R₀ T) i).M
  | Sum.inl _ => LinearMap.id
  | Sum.inr _ => LinearMap.id

/-- The inverse of `toC`. -/
def ofC : (i : DCell T) → (cellPiece T (R₀ T) (R₀ T) i).M →ₗ[k] (cornerMod (cellPL i) (cellPR i)).M
  | Sum.inl _ => LinearMap.id
  | Sum.inr _ => LinearMap.id

lemma ofC_toC (i : DCell T) (x : (cornerMod (cellPL i) (cellPR i)).M) : ofC i (toC i x) = x := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

lemma toC_ofC (i : DCell T) (x : (cellPiece T (R₀ T) (R₀ T) i).M) : toC i (ofC i x) = x := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

lemma cellVal_toC (i : DCell T) (x : (cornerMod (cellPL i) (cellPR i)).M) :
    cellVal i (toC i x) = x.1 := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

lemma ofC_val (i : DCell T) (x : (cellPiece T (R₀ T) (R₀ T) i).M) : (ofC i x).1 = cellVal i x := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

lemma cellVal_injective (i : DCell T) : Function.Injective (cellVal (T := T) i) := by
  intro x y hxy
  rw [← toC_ofC i x, ← toC_ofC i y]
  congr 1
  exact Subtype.ext (by rw [ofC_val, ofC_val, hxy])

lemma cellVal_op_smul (i : DCell T) (b : T.toDGA.A) (x : (cellPiece T (R₀ T) (R₀ T) i).M) :
    cellVal i (MulOpposite.op b • x) = MulOpposite.op b • cellVal i x := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

lemma cellVal_sum (i : DCell T) {ι : Type*} (s : Finset ι) (f : ι → (cellPiece T (R₀ T) (R₀ T) i).M) :
    cellVal i (∑ l ∈ s, f l) = ∑ l ∈ s, cellVal i (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cellVal_zero]
  | insert l s hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, cellVal_add, ih]

/-- Rows of the diagonal resolution. -/
abbrev D3 (T : FreeGradedQuiverDGA k) : DifferentialGradedModule.{u, u, u} (Window.dga T.toDGA) :=
  rowsMod (DiagRes T).rightModule

/-- The row map from the cell pieces to rows of the diagonal resolution. -/
def resPhi : (Π i, (resPiece hT i).M) →ₗ[k] (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) where
  toFun z h i := toC i (rowMap (cellPL i) (cellPR i) (cellW hT i) (z i) h)
  map_add' z z' := by
    funext h i
    exact (congrArg (fun y ↦ toC i (y h))
      (map_add (rowMap (cellPL i) (cellPR i) (cellW hT i)) (z i) (z' i))).trans (map_add (toC i) _ _)
  map_smul' c z := by
    funext h i
    exact (congrArg (fun y ↦ toC i (y h))
      (map_smul (rowMap (cellPL i) (cellPR i) (cellW hT i)) c (z i))).trans (map_smul (toC i) _ _)

lemma resPhi_apply (z : Π i, (resPiece hT i).M) (h : Fin 3) (i : DCell T) :
    resPhi hT z h i = toC i (rowMap (cellPL i) (cellPR i) (cellW hT i) (z i) h) := rfl

/-- The column map from rows of the diagonal resolution to the cell pieces. -/
def resPsi : (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) →ₗ[k] (Π i, (resPiece hT i).M) where
  toFun y i := colMap (cellPL i) (cellPR i) (cellW hT i) (fun h ↦ ofC i (y h i))
  map_add' y y' := by
    funext i
    simp only [Pi.add_apply, map_add]
    exact map_add (colMap (cellPL i) (cellPR i) (cellW hT i)) _ _
  map_smul' c y := by
    funext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact map_smul (colMap (cellPL i) (cellPR i) (cellW hT i)) c _

lemma resPsi_apply (y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)) (i : DCell T) :
    resPsi hT y i = colMap (cellPL i) (cellPR i) (cellW hT i) (fun h ↦ ofC i (y h i)) := rfl

/-- Rows whose `h`-th entry has weight at most `h`. -/
def RowsGood (y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)) : Prop := ∀ h : Fin 3, y h ∈ cellGood T h

lemma resPhi_good (z : Π i, (resPiece hT i).M) : RowsGood (resPhi hT z) := fun h i ↦ by
  rw [resPhi_apply, cellVal_toC, ← cellW_coe hT i]
  exact rowMap_mem_wtSpan _ _ _ _ _

lemma resPsi_resPhi (z : Π i, (resPiece hT i).M) : resPsi hT (resPhi hT z) = z := by
  funext i
  rw [resPsi_apply]
  simp only [resPhi_apply, ofC_toC]
  exact colMap_rowMap _ _ _ _

lemma resPhi_resPsi {y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)} (hy : RowsGood y) :
    resPhi hT (resPsi hT y) = y := by
  funext h i
  rw [resPhi_apply, resPsi_apply, rowMap_colMap, toC_ofC]
  intro h'
  rw [ofC_val, cellW_coe]
  exact hy h' i

lemma resPhi_injective : Function.Injective (resPhi hT) := fun z z' hzz' ↦ by
  rw [← resPsi_resPhi hT z, hzz', resPsi_resPhi]

lemma toC_mem (i : DCell T) {n : ℤ} (x : (cornerMod (cellPL i) (cellPR i)).M)
    (hx : x ∈ (shiftedCornerMod (cellPL i) (cellPR i) (cellShift i)).grading n) :
    toC i x ∈ (cellPiece T (R₀ T) (R₀ T) i).grading n := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> exact hx

lemma ofC_mem (i : DCell T) {n : ℤ} (x : (cellPiece T (R₀ T) (R₀ T) i).M)
    (hx : x ∈ (cellPiece T (R₀ T) (R₀ T) i).grading n) :
    ofC i x ∈ (shiftedCornerMod (cellPL i) (cellPR i) (cellShift i)).grading n := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> exact hx

lemma resPhi_mem {n : ℤ} {z : Π i, (resPiece hT i).M} (hz : ∀ i, z i ∈ (resPiece hT i).grading n)
    (h : Fin 3) (i : DCell T) : resPhi hT z h i ∈ (cellPiece T (R₀ T) (R₀ T) i).grading n :=
  toC_mem i _ (rowMap_mem_grading _ _ _ _ _ _ (hz i) h)

lemma resPsi_mem {n : ℤ} {y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)}
    (hy : ∀ h i, y h i ∈ (cellPiece T (R₀ T) (R₀ T) i).grading n) (i : DCell T) :
    resPsi hT y i ∈ (resPiece hT i).grading n :=
  colMap_mem_grading _ _ _ _ _ _ (fun h ↦ ofC_mem i _ (hy h i))

/-- The right window action on rows of the diagonal resolution. -/
def rowsAct (b : (Window.dga T.toDGA).A) :
    (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) →ₗ[k] (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) where
  toFun y h := ∑ l, MulOpposite.op (Window.mat b l h) • y l
  map_add' y y' := funext fun h ↦ by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c y := funext fun h ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _

lemma rowsAct_apply (b : (Window.dga T.toDGA).A) (y : Fin 3 → CellCarrier T (R₀ T) (R₀ T))
    (h : Fin 3) : rowsAct b y h = ∑ l, MulOpposite.op (Window.mat b l h) • y l := rfl

lemma rowsAct_eq (b : (Window.dga T.toDGA).A) (y : (D3 T).M) : rowsAct b y = MulOpposite.op b • y :=
  rfl

lemma resPhi_op_smul (b : (Window.dga T.toDGA).A) (z : Π i, (resPiece hT i).M) :
    resPhi hT (MulOpposite.op b • z) = rowsAct b (resPhi hT z) := by
  funext h i
  apply cellVal_injective i
  rw [resPhi_apply, cellVal_toC]
  refine (rowMap_op_smul _ _ _ b (z i) h).trans ?_
  rw [rowsAct_apply, Finset.sum_apply, cellVal_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Pi.smul_apply, cellVal_op_smul, resPhi_apply, cellVal_toC]

lemma rowsAct_good (b : (Window.dga T.toDGA).A) {y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)}
    (hy : RowsGood y) : RowsGood (rowsAct b y) := fun h ↦ by
  rw [rowsAct_apply]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  have := op_smul_mem_cellGood (hy l) (b.2 l h)
  rwa [show ((l : ℕ) : ℤ) + ((h : ℤ) - l) = h by ring] at this

/-- The differential of the rows of the diagonal resolution. -/
def rowsD (T : FreeGradedQuiverDGA k) :
    (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) →ₗ[k] (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) :=
  LinearMap.pi fun h ↦ (cellTotalD (R₀ T) (R₀ T)).comp (LinearMap.proj h)

lemma rowsD_apply (y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)) (h : Fin 3) :
    rowsD T y h = cellTotalD (R₀ T) (R₀ T) (y h) := rfl

lemma rowsD_eq (y : (D3 T).M) : rowsD T y = (D3 T).d y := rfl

lemma rowsD_good {y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)} (hy : RowsGood y) :
    RowsGood (rowsD T y) := fun h ↦ cellTotalD_mem_cellGood (hy h)

lemma rowsD_rowsD (y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)) : rowsD T (rowsD T y) = 0 := by
  funext h
  exact LinearMap.congr_fun (cellTotalD_sq (R₀ T) (R₀ T)) (y h)

/-- The transported differential of the window resolution. -/
def resD : (Π i, (resPiece hT i).M) →ₗ[k] (Π i, (resPiece hT i).M) :=
  resPsi hT ∘ₗ rowsD T ∘ₗ resPhi hT

lemma resPhi_resD (z : Π i, (resPiece hT i).M) : resPhi hT (resD hT z) = rowsD T (resPhi hT z) :=
  resPhi_resPsi hT (rowsD_good (resPhi_good hT z))

lemma resD_comp : resD hT ∘ₗ resD hT = 0 := by
  apply LinearMap.ext
  intro z
  change resPsi hT (rowsD T (resPhi hT (resD hT z))) = 0
  rw [resPhi_resD, rowsD_rowsD, map_zero]

lemma resD_mem (n : ℤ) (z : Π i, (resPiece hT i).M) (hz : ∀ i, z i ∈ (resPiece hT i).grading n) :
    ∀ i, resD hT z i ∈ (resPiece hT i).grading (n + 1) :=
  resPsi_mem hT fun h i ↦ cellTotalD_mem (R₀ T) (R₀ T) n _ (fun j ↦ resPhi_mem hT hz h j) i

lemma resPsi_op_smul_good (b : (Window.dga T.toDGA).A) {y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)}
    (hy : RowsGood y) : resPsi hT (rowsAct b y) = MulOpposite.op b • resPsi hT y := by
  conv_lhs => rw [← resPhi_resPsi hT hy, ← resPhi_op_smul]
  exact resPsi_resPhi hT _

lemma rowsD_leibniz (n m : ℤ) (y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)) (b : (Window.dga T.toDGA).A)
    (hy : ∀ h i, y h i ∈ (cellPiece T (R₀ T) (R₀ T) i).grading n)
    (hb : b ∈ (Window.dga T.toDGA).grading m) :
    rowsD T (rowsAct b y) = rowsAct b (rowsD T y) + (n.negOnePow : ℤ) •
      rowsAct ((Window.dga T.toDGA).d b) y :=
  (D3 T).leibniz n m y b hy hb

lemma resD_leibniz (n m : ℤ) (z : Π i, (resPiece hT i).M) (b : (Window.dga T.toDGA).A)
    (hz : ∀ i, z i ∈ (resPiece hT i).grading n) (hb : b ∈ (Window.dga T.toDGA).grading m) :
    resD hT (MulOpposite.op b • z) =
      MulOpposite.op b • resD hT z + (n.negOnePow : ℤ) •
        (MulOpposite.op ((Window.dga T.toDGA).d b) • z) := by
  change resPsi hT (rowsD T (resPhi hT (MulOpposite.op b • z))) = _
  rw [resPhi_op_smul, rowsD_leibniz n m _ b (resPhi_mem hT hz) hb, map_add, map_zsmul,
    ← resPhi_op_smul, resPsi_resPhi, resPsi_op_smul_good hT b (rowsD_good (resPhi_good hT z))]
  rfl

/-- The window resolution of the rows bimodule, as a right dg module over the window. -/
def resRight : DifferentialGradedModule.{u, u, u} (Window.dga T.toDGA) :=
  twistedFinitePi (resPiece hT) (resD hT) (resD_comp hT) (resD_mem hT) (resD_leibniz hT)

lemma toC_d (i : DCell T) (x : (cornerMod (cellPL i) (cellPR i)).M) :
    toC i ((shiftedCornerMod (cellPL i) (cellPR i) (cellShift i)).d x) =
      (cellPiece T (R₀ T) (R₀ T) i).d (toC i x) := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

lemma ofC_zero (i : DCell T) : ofC i 0 = 0 := map_zero _

lemma resPhi_single (i : DCell T) (y : (resPiece hT i).M) (h : Fin 3) :
    resPhi hT (Pi.single i y) h =
      Pi.single (M := fun j ↦ (cellPiece T (R₀ T) (R₀ T) j).M) i
        (toC i (rowMap (cellPL i) (cellPR i) (cellW hT i) y h)) := by
  funext j
  rw [resPhi_apply]
  by_cases hj : j = i
  · subst hj; simp only [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    exact (congrArg (fun x ↦ toC j (x h)) (map_zero (rowMap (cellPL j) (cellPR j) (cellW hT j)))).trans
      (map_zero _)

lemma resD_single (i j : DCell T) (y : (resPiece hT i).M) :
    resD hT (Pi.single i y) j = colMap (cellPL j) (cellPR j) (cellW hT j) (fun h ↦ ofC j
      (cellTotalD (R₀ T) (R₀ T) (Pi.single (M := fun j ↦ (cellPiece T (R₀ T) (R₀ T) j).M) i
        (toC i (rowMap (cellPL i) (cellPR i) (cellW hT i) y h))) j)) := by
  change resPsi hT (rowsD T (resPhi hT (Pi.single i y))) j = _
  rw [resPsi_apply]
  congr 1
  funext h
  rw [rowsD_apply, resPhi_single]

lemma resD_tri_zero (i j : DCell T) (y : (resPiece hT i).M)
    (h0 : ∀ x : (cellPiece T (R₀ T) (R₀ T) i).M, cellTotalD (R₀ T) (R₀ T) (Pi.single i x) j = 0) :
    resD hT (Pi.single i y) j = 0 := by
  rw [resD_single]
  simp only [h0, ofC_zero]
  exact map_zero (colMap (cellPL j) (cellPR j) (cellW hT j))

lemma resD_tri_diag (i : DCell T) (y : (resPiece hT i).M) :
    resD hT (Pi.single i y) i = (resPiece hT i).d y := by
  rw [resD_single]
  simp only [(cellTotalD_triangular (R₀ T) (R₀ T)).2.2, ← toC_d, ofC_toC]
  refine Eq.trans ?_ (colMap_rowMap (cellPL i) (cellPR i) (cellW hT i) ((resPiece hT i).d y))
  congr 1
  exact funext fun h ↦ (ofC_toC i _).trans (rowMap_d _ _ _ _ y h).symm

/-- The derived tensor counit is invertible at the window resolution. -/
theorem isIso_derivedTensorFunctorCounit_resRight {C : DifferentialGradedAlgebra.{u, u} k}
    (N : DifferentialGraded.Bimodule (Window.dga T.toDGA) C) :
    IsIso ((derivedTensorFunctorCounit N).app
      ((toHomotopyCategory (Window.dga T.toDGA)).obj (resRight hT))) := by
  obtain ⟨h₁, h₂, h₃⟩ := cellTotalD_triangular (R₀ T) (R₀ T)
  refine isIso_derivedTensorFunctorCounit_twistedFinitePi N (resPiece hT) (resD hT) (resD_comp hT)
    (resD_mem hT) (resD_leibniz hT) cellRank
    (fun i j y hlt ↦ resD_tri_zero hT i j y fun x ↦ h₁ i j x hlt)
    (fun i j y heq hne ↦ resD_tri_zero hT i j y fun x ↦ h₂ i j x heq hne)
    (resD_tri_diag hT) ?_
  intro i
  exact isIso_derivedTensorFunctorCounit_shiftedCornerMod _ _ _ N

/-! #### The left action -/

lemma cornerLeft_comm_right {B_L B_R : DifferentialGradedAlgebra.{u, u} k} (p : DGIdem B_L)
    (q : DGIdem B_R) (a : B_L.A) (z : (cornerMod p q).M) (b : B_R.A) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (cornerLeftModule p q).toSMul) a (MulOpposite.op b • z) =
      MulOpposite.op b • @HSMul.hSMul _ _ _ (@instHSMul _ _ (cornerLeftModule p q).toSMul) a z := by
  apply Subtype.ext
  change baseChangeLeftMul a (MulOpposite.op b • z.1) = MulOpposite.op b • baseChangeLeftMul a z.1
  exact baseChange_induction
    (fun x y ↦ by rw [bcTmul_smul_right, baseChangeLeftMul_tmul, baseChangeLeftMul_tmul,
      bcTmul_smul_right])
    (fun w₁ w₂ h₁ h₂ ↦ by rw [smul_add, map_add, h₁, h₂, map_add, smul_add]) z.1

/-- The componentwise left action of `L` on the window resolution. -/
@[instance_reducible]
def resLeftModule : Module T.toDGA.A (Π i, (resPiece hT i).M) :=
  letI : ∀ i, Module T.toDGA.A (resPiece hT i).M := fun i ↦
    cornerLeftModule (cellPL i) (Window.idem (cellW hT i) (cellPR i))
  Pi.module _ _ _

lemma resLeft_apply (a : T.toDGA.A) (z : Π i, (resPiece hT i).M) (i : DCell T) :
    (@HSMul.hSMul _ _ _ (@instHSMul _ _ (resLeftModule hT).toSMul) a z) i =
      @HSMul.hSMul _ _ _ (@instHSMul _ _
        (cornerLeftModule (cellPL i) (Window.idem (cellW hT i) (cellPR i))).toSMul) a (z i) := rfl

lemma cellVal_cellLeftSMul (i : DCell T) (a : T.toDGA.A) (z : CellCarrier T (R₀ T) (R₀ T)) :
    cellVal i (cellLeftSMul a z i) = baseChangeLeftMul a (cellVal i (z i)) := by
  rcases i with ⟨v, α, β⟩ | ⟨g, α, β⟩ <;> rfl

/-- The left action of `L` on rows of the diagonal resolution. -/
def rowsLeft (a : T.toDGA.A) :
    (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) →ₗ[k] (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) where
  toFun y h := cellLeftSMul a (y h)
  map_add' y y' := funext fun h ↦ cellLeftSMul_add a (y h) (y' h)
  map_smul' c y := funext fun h ↦ by
    funext i
    apply cellVal_injective i
    simp only [Pi.smul_apply, RingHom.id_apply, cellVal_smul, cellVal_cellLeftSMul, map_smul]

lemma rowsLeft_apply (a : T.toDGA.A) (y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)) (h : Fin 3) :
    rowsLeft a y h = cellLeftSMul a (y h) := rfl

lemma resPhi_left (a : T.toDGA.A) (z : Π i, (resPiece hT i).M) :
    resPhi hT (@HSMul.hSMul _ _ _ (@instHSMul _ _ (resLeftModule hT).toSMul) a z) =
      rowsLeft a (resPhi hT z) := by
  funext h i
  apply cellVal_injective i
  rw [resPhi_apply, cellVal_toC, rowsLeft_apply, cellVal_cellLeftSMul, resPhi_apply, cellVal_toC]
  exact rowMap_leftMul _ _ _ a (z i) h

lemma rowsLeft_good (a : T.toDGA.A) {y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)} (hy : RowsGood y) :
    RowsGood (rowsLeft a y) := fun h ↦ cellLeftSMul_mem_cellGood (hy h) a

lemma resPsi_left_good (a : T.toDGA.A) {y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)}
    (hy : RowsGood y) :
    resPsi hT (rowsLeft a y) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (resLeftModule hT).toSMul) a (resPsi hT y) := by
  conv_lhs => rw [← resPhi_resPsi hT hy, ← resPhi_left]
  exact resPsi_resPhi hT _

lemma cellTotalD_leftLeibniz {r n : ℤ} {a : T.toDGA.A} (ha : a ∈ T.toDGA.grading r)
    (z : CellCarrier T (R₀ T) (R₀ T)) (hz : ∀ i, z i ∈ (cellPiece T (R₀ T) (R₀ T) i).grading n) :
    cellTotalD (R₀ T) (R₀ T) (cellLeftSMul a z) =
      cellLeftSMul (T.toDGA.d a) z + (r.negOnePow : ℤ) • cellLeftSMul a (cellTotalD (R₀ T) (R₀ T) z) := by
  simp only [cellTotalD, LinearMap.add_apply, cellDiagD_leftLeibniz (R₀ T) (R₀ T) ha z hz,
    cellTwist_leftSMul (R₀ T) (R₀ T) ha z, cellPhi_leftSMul (R₀ T) (R₀ T) ha z]
  rw [cellLeftSMul_add, cellLeftSMul_add, smul_add, smul_add]
  abel

lemma resD_leftLeibniz (r n : ℤ) (a : T.toDGA.A) (z : Π i, (resPiece hT i).M)
    (ha : a ∈ T.toDGA.grading r) (hz : ∀ i, z i ∈ (resPiece hT i).grading n) :
    resD hT (@HSMul.hSMul _ _ _ (@instHSMul _ _ (resLeftModule hT).toSMul) a z) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (resLeftModule hT).toSMul) (T.toDGA.d a) z +
        (r.negOnePow : ℤ) • @HSMul.hSMul _ _ _ (@instHSMul _ _ (resLeftModule hT).toSMul) a
          (resD hT z) := by
  change resPsi hT (rowsD T (resPhi hT _)) = _
  have hrows : rowsD T (rowsLeft a (resPhi hT z)) =
      rowsLeft (T.toDGA.d a) (resPhi hT z) + (r.negOnePow : ℤ) • rowsLeft a (rowsD T (resPhi hT z)) :=
    funext fun h ↦ cellTotalD_leftLeibniz ha _ (fun i ↦ resPhi_mem hT hz h i)
  rw [resPhi_left, hrows, map_add, map_zsmul, ← resPhi_left, resPsi_resPhi,
    resPsi_left_good hT a (rowsD_good (resPhi_good hT z))]
  rfl

/-- The window resolution as an `(L, B)`-bimodule. -/
def resBimod : DifferentialGraded.Bimodule T.toDGA (Window.dga T.toDGA) :=
  mkBimoduleOfLeftModule (resRight hT) (resLeftModule hT)
    (@IsScalarTower.mk k T.toDGA.A _ _ (resLeftModule hT).toSMul _ fun c a z ↦ funext fun i ↦
      (cornerLeftModule_isScalarTower (cellPL i) (Window.idem (cellW hT i) (cellPR i))).smul_assoc
        c a (z i))
    (fun m n a x ha hx i ↦
      (shiftedCornerLeftMod (cellPL i) (Window.idem (cellW hT i) (cellPR i)) (cellShift i)).smul_mem
        m n a (x i) ha (hx i))
    (fun m n a x ha hx ↦ resD_leftLeibniz hT m n a x ha hx)
    (fun a x b ↦ funext fun i ↦ cornerLeft_comm_right _ _ a (x i) b)

lemma resBimod_rightModule : (resBimod hT).rightModule = resRight hT := rfl

end Res

/-! ### The rows bimodule -/

section RowsB

variable (L)

/-- Rows `L³` as an `(L, B)`-bimodule. -/
def rowsB : DifferentialGraded.Bimodule L (Window.dga L) :=
  mkBimoduleOfLeftModule (rowsMod (regularModule L)) (Pi.module _ _ _)
    (@IsScalarTower.mk k L.A (Fin 3 → L.A) _ (Pi.module (Fin 3) (fun _ ↦ L.A) L.A).toSMul _
      fun c a x ↦ funext fun h ↦ smul_mul_assoc c a (x h))
    (fun m n a x ha hx h ↦ SetLike.mul_mem_graded ha (hx h))
    (fun m n a x ha hx ↦ funext fun h ↦ L.leibniz m n a (x h) ha (hx h))
    (fun a x b ↦ funext fun h ↦ by
      change a * (∑ i, x i * Window.mat b i h) = ∑ i, (a * x i) * Window.mat b i h
      rw [Finset.mul_sum]
      simp only [mul_assoc])

lemma rowsB_rightModule : (rowsB L).rightModule = rowsMod (regularModule L) := rfl

end RowsB

section Aug

variable {T : FreeGradedQuiverDGA k} (hT : ∀ g, -2 ≤ T.deg g)

/-- The augmentation of the rows of the diagonal resolution. -/
def augRows (T : FreeGradedQuiverDGA k) :
    (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) →ₗ[k] (Fin 3 → T.toDGA.A) :=
  LinearMap.pi fun h ↦ (diagAug T).toFun ∘ₗ LinearMap.proj h

lemma augRows_apply (y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)) (h : Fin 3) :
    augRows T y h = (diagAug T).toFun (y h) := rfl

lemma diagAug_cellTotalD (x : CellCarrier T (R₀ T) (R₀ T)) :
    (diagAug T).toFun (cellTotalD (R₀ T) (R₀ T) x) = T.toDGA.d ((diagAug T).toFun x) :=
  LinearMap.congr_fun (diagAug T).map_d x

lemma augRows_resPhi_resD (z : Π i, (resPiece hT i).M) (h : Fin 3) :
    augRows T (resPhi hT (resD hT z)) h = T.toDGA.d (augRows T (resPhi hT z) h) := by
  rw [resPhi_resD, augRows_apply, rowsD_apply, diagAug_cellTotalD]
  rfl

/-- The augmentation of the window resolution, as a map of right modules. -/
def resAugRight : resRight hT ⟶ rowsMod (regularModule T.toDGA) where
  toFun := augRows T ∘ₗ resPhi hT
  map_smul z b := by
    refine (congrArg (augRows T) (resPhi_op_smul hT b z)).trans ?_
    funext h
    rw [augRows_apply, rowsAct_apply]
    refine (map_sum (diagAug T).toFun _ Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact (diagAug T).map_smul _ _
  map_grading n z hz h := by
    have hz' : ∀ i, z i ∈ (resPiece hT i).grading n := hz
    exact (diagAug T).map_grading n (resPhi hT z h) fun i ↦ resPhi_mem hT hz' h i
  map_d := LinearMap.ext fun z ↦ funext fun h ↦ augRows_resPhi_resD hT z h

lemma diagAug_apply (x : CellCarrier T (R₀ T) (R₀ T)) :
    (diagAug T).toFun x = ∑ w : T.V, ((cellAug (R₀ T)).toFun x w PUnit.unit).1 := rfl

/-- The augmentation of the diagonal resolution as a linear map on cells. -/
def dAug (T : FreeGradedQuiverDGA k) : CellCarrier T (R₀ T) (R₀ T) →ₗ[k] T.toDGA.A := (diagAug T).toFun

lemma dAug_cell1 (g : T.G) (α β : PUnit) (a t : T.toDGA.A) :
    dAug T (cell1 (R_L := R₀ T) (R_R := R₀ T) g α β a t) = 0 := by
  change (diagAug T).toFun _ = 0
  rw [diagAug_apply, cellAug_cell1]
  exact Finset.sum_eq_zero fun _ _ ↦ rfl

lemma diagAug_cellLeftSMul (a : T.toDGA.A) (x : CellCarrier T (R₀ T) (R₀ T)) :
    dAug T (cellLeftSMul a x) = a * dAug T x := by
  induction x using cellCarrier_induction with
  | h0 =>
    rw [show cellLeftSMul a (0 : CellCarrier T (R₀ T) (R₀ T)) = 0 from
      funext fun i ↦ cellVal_injective i (by rw [cellVal_cellLeftSMul, Pi.zero_apply, cellVal_zero,
        map_zero])]
    rw [map_zero, mul_zero]
  | hadd z₁ z₂ h₁ h₂ => rw [cellLeftSMul_add, map_add, map_add, h₁, h₂, mul_add]
  | hc0 v α β a' b =>
    cases β
    change (diagAug T).toFun _ = a * (diagAug T).toFun _
    rw [cellLeftSMul_cell0, diagAug_apply, diagAug_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [cellAug_cell0, cellAug_cell0, mul_assoc]
  | hc1 g α β a' b =>
    rw [cellLeftSMul_cell1, dAug_cell1, dAug_cell1, mul_zero]

/-- The augmentation of the window resolution, as a map of bimodules. -/
def resAug : resBimod hT ⟶ rowsB T.toDGA where
  rightHom := resAugRight hT
  map_left n p a z := funext fun h ↦ by
    change augRows T (resPhi hT (@HSMul.hSMul _ _ _ (@instHSMul _ _ (resLeftModule hT).toSMul) a.1 z.1))
      h = a.1 * augRows T (resPhi hT z.1) h
    refine (congrArg (fun y ↦ augRows T y h) (resPhi_left hT a.1 z.1)).trans ?_
    exact diagAug_cellLeftSMul a.1 _

/-! #### The contraction of the diagonal resolution, restricted to weights -/

/-- The section of the augmentation of the diagonal resolution. -/
noncomputable def cS (T : FreeGradedQuiverDGA k) :
    (rightModOfRep (R₀ T)).M →ₗ[k] CellCarrier T (R₀ T) (R₀ T) :=
  (exists_cellAug_contraction (R₀ T)).choose

/-- The contracting homotopy of the diagonal resolution. -/
noncomputable def cH (T : FreeGradedQuiverDGA k) :
    CellCarrier T (R₀ T) (R₀ T) →ₗ[k] CellCarrier T (R₀ T) (R₀ T) :=
  (exists_cellAug_contraction (R₀ T)).choose_spec.choose

/-- The section of `dAug`, valued in the diagonal resolution. -/
noncomputable def sD (T : FreeGradedQuiverDGA k) : T.toDGA.A →ₗ[k] CellCarrier T (R₀ T) (R₀ T) :=
  cS T ∘ₗ (rightModOfHomIdIso T).inv.toFun

lemma iso_hom_inv (T : FreeGradedQuiverDGA k) (x : T.toDGA.A) :
    (rightModOfHomIdIso T).hom.toFun ((rightModOfHomIdIso T).inv.toFun x) = x :=
  LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
    (rightModOfHomIdIso T).inv_hom_id) x

lemma iso_inv_hom (T : FreeGradedQuiverDGA k) (y : (rightModOfRep (R₀ T)).M) :
    (rightModOfHomIdIso T).inv.toFun ((rightModOfHomIdIso T).hom.toFun y) = y :=
  LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
    (rightModOfHomIdIso T).hom_inv_id) y

lemma dAug_eq (x : CellCarrier T (R₀ T) (R₀ T)) :
    dAug T x = (rightModOfHomIdIso T).hom.toFun ((cellAug (R₀ T)).toFun x) := rfl

lemma dAug_sD (x : T.toDGA.A) : dAug T (sD T x) = x := by
  rw [dAug_eq]
  exact (congrArg (rightModOfHomIdIso T).hom.toFun
    (((exists_cellAug_contraction (R₀ T)).choose_spec.choose_spec).2.2.2.2.2.1 ((rightModOfHomIdIso T).inv.toFun x))).trans (iso_hom_inv T x)

lemma sD_dAug (x : CellCarrier T (R₀ T) (R₀ T)) : sD T (dAug T x) = cS T ((cellAug (R₀ T)).toFun x) := by
  change cS T ((rightModOfHomIdIso T).inv.toFun ((rightModOfHomIdIso T).hom.toFun _)) = _
  rw [iso_inv_hom]

lemma sD_good (x : T.toDGA.A) : sD T x ∈ cellGood T 0 := by
  change cS T _ ∈ _
  rw [show cS T ((rightModOfHomIdIso T).inv.toFun x) = _ from ((exists_cellAug_contraction (R₀ T)).choose_spec.choose_spec).1 _]
  refine Submodule.sum_mem _ fun v _ ↦ Submodule.sum_mem _ fun α _ ↦ cell0_mem_cellGood _ _ _ _ ?_
  exact mem_windowSub_of_mem (n := 0) (by simp) (T.vertexIdem v).mem_zero

lemma sD_d (x : T.toDGA.A) : cellTotalD (R₀ T) (R₀ T) (sD T x) = sD T (T.toDGA.d x) := by
  change cellTotalD (R₀ T) (R₀ T) (cS T _) = cS T _
  have h1 := ((exists_cellAug_contraction (R₀ T)).choose_spec.choose_spec).2.2.2.2.1 ((rightModOfHomIdIso T).inv.toFun x)
  have h2 := LinearMap.congr_fun (rightModOfHomIdIso T).inv.map_d x
  refine h1.trans ?_
  exact congrArg (cS T) h2.symm

lemma sD_mem {n : ℤ} {x : T.toDGA.A} (hx : x ∈ T.toDGA.grading n) (i : DCell T) :
    sD T x i ∈ (cellPiece T (R₀ T) (R₀ T) i).grading n :=
  ((exists_cellAug_contraction (R₀ T)).choose_spec.choose_spec).2.2.2.1 n _ ((rightModOfHomIdIso T).inv.map_grading n x hx) i

lemma cH_mem {n : ℤ} {x : CellCarrier T (R₀ T) (R₀ T)}
    (hx : ∀ i, x i ∈ (cellPiece T (R₀ T) (R₀ T) i).grading n) (i : DCell T) :
    cH T x i ∈ (cellPiece T (R₀ T) (R₀ T) i).grading (n - 1) :=
  ((exists_cellAug_contraction (R₀ T)).choose_spec.choose_spec).2.2.2.2.2.2.1 n x hx i

lemma cH_eq (x : CellCarrier T (R₀ T) (R₀ T)) :
    cellTotalD (R₀ T) (R₀ T) (cH T x) + cH T (cellTotalD (R₀ T) (R₀ T) x) = x - sD T (dAug T x) := by
  rw [sD_dAug]
  exact ((exists_cellAug_contraction (R₀ T)).choose_spec.choose_spec).2.2.2.2.2.2.2 x

lemma cellDeriv_mem_cellGood_of_windowSub (u v : T.V) (α β : PUnit) {m : ℤ} {t : T.toDGA.A}
    (ht : t ∈ windowSub T.toDGA m) : cellDeriv (R₀ T) (R₀ T) u v α β t ∈ cellGood T m := by
  induction ht using Submodule.iSup_induction' with
  | mem n t ht => exact cellGood_mono (by have := n.2; omega) (cellDeriv_mem_cellGood u v α β ht)
  | zero => convert Submodule.zero_mem _; exact map_zero _
  | add x y _ _ hx hy => convert Submodule.add_mem _ hx hy using 1; exact map_add _ _ _

lemma cH_good {m : ℤ} {z : CellCarrier T (R₀ T) (R₀ T)} (hz : z ∈ cellGood T m) :
    cH T z ∈ cellGood T m := by
  refine map_mem_cellGood _ (fun v α β r a t ha ht ↦ ?_) (fun g α β r a t _ _ ↦ ?_) hz
  · cases β
    rw [show cH T (cell0 v α PUnit.unit a t) = _ from ((exists_cellAug_contraction (R₀ T)).choose_spec.choose_spec).2.1 v α ha t]
    refine zsmul_mem (x := ∑ w, cellLeftSMul a _) (Submodule.sum_mem _ fun w _ ↦ ?_) _
    exact cellLeftSMul_mem_cellGood (cellDeriv_mem_cellGood_of_windowSub _ _ _ _ ht) a
  · cases β
    rw [show cH T (cell1 g α PUnit.unit a t) = _ from ((exists_cellAug_contraction (R₀ T)).choose_spec.choose_spec).2.2.1 g α a t]
    exact Submodule.zero_mem _

/-! #### The window augmentation is a quasi-isomorphism -/

/-- The rowwise section. -/
noncomputable def rowsS (T : FreeGradedQuiverDGA k) :
    (Fin 3 → T.toDGA.A) →ₗ[k] (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) :=
  LinearMap.pi fun h ↦ sD T ∘ₗ LinearMap.proj h

/-- The rowwise contracting homotopy. -/
noncomputable def rowsH (T : FreeGradedQuiverDGA k) :
    (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) →ₗ[k] (Fin 3 → CellCarrier T (R₀ T) (R₀ T)) :=
  LinearMap.pi fun h ↦ cH T ∘ₗ LinearMap.proj h

lemma rowsS_good (y : Fin 3 → T.toDGA.A) : RowsGood (rowsS T y) := fun h ↦
  cellGood_mono (by positivity) (sD_good (y h))

lemma rowsH_good {y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)} (hy : RowsGood y) :
    RowsGood (rowsH T y) := fun h ↦ cH_good (hy h)

lemma augRows_rowsS (y : Fin 3 → T.toDGA.A) : augRows T (rowsS T y) = y :=
  funext fun h ↦ dAug_sD (y h)

lemma rowsD_rowsS (y : Fin 3 → T.toDGA.A) :
    rowsD T (rowsS T y) = rowsS T (fun h ↦ T.toDGA.d (y h)) :=
  funext fun h ↦ sD_d (y h)

lemma rowsH_eq (y : Fin 3 → CellCarrier T (R₀ T) (R₀ T)) :
    rowsD T (rowsH T y) + rowsH T (rowsD T y) = y - rowsS T (augRows T y) :=
  funext fun h ↦ cH_eq (y h)

/-- The section of the window augmentation. -/
noncomputable def resS : (Fin 3 → T.toDGA.A) →ₗ[k] (Π i, (resPiece hT i).M) :=
  resPsi hT ∘ₗ rowsS T

/-- The contracting homotopy of the window resolution. -/
noncomputable def resH : (Π i, (resPiece hT i).M) →ₗ[k] (Π i, (resPiece hT i).M) :=
  resPsi hT ∘ₗ rowsH T ∘ₗ resPhi hT

lemma resH_eq (x : Π i, (resPiece hT i).M) :
    resD hT (resH hT x) + resH hT (resD hT x) = x - resPsi hT (rowsS T (augRows T (resPhi hT x))) := by
  change resPsi hT (rowsD T (resPhi hT (resPsi hT (rowsH T (resPhi hT x))))) +
      resPsi hT (rowsH T (resPhi hT (resD hT x))) = _
  rw [resPhi_resPsi hT (rowsH_good (resPhi_good hT x)), resPhi_resD, ← map_add, rowsH_eq, map_sub,
    resPsi_resPhi]

/-- The augmentation of the window resolution is a quasi-isomorphism. -/
theorem quasiIso_resAugRight :
    QuasiIso ((forgetToCochainComplex (Window.dga T.toDGA)).map (resAugRight hT)) := by
  refine quasiIso_of_chainHomotopyEquiv (resAugRight hT) (resS hT) ?_ ?_ ?_ (resH hT) ?_ ?_
  · intro n y hy
    exact resPsi_mem hT fun h i ↦ sD_mem (hy h) i
  · intro y
    change resPsi hT (rowsD T (resPhi hT (resPsi hT (rowsS T y)))) = resPsi hT (rowsS T _)
    rw [resPhi_resPsi hT (rowsS_good y)]
    exact congrArg (resPsi hT) (rowsD_rowsS y)
  · intro y
    change augRows T (resPhi hT (resPsi hT (rowsS T y))) = y
    rw [resPhi_resPsi hT (rowsS_good y)]
    exact augRows_rowsS y
  · intro n x hx
    have hx' : ∀ i, x i ∈ (resPiece hT i).grading n := hx
    exact resPsi_mem hT fun h i ↦ cH_mem (fun j ↦ resPhi_mem hT hx' h j) i
  · intro x
    exact resH_eq hT x

end Aug

/-! ### The window resolution tensored with the columns -/

section TensorIso

variable {T : FreeGradedQuiverDGA k} (hT : ∀ g, -2 ≤ T.deg g)

/-- The pairing of the window resolution with columns. -/
def blmFun (z : Π i, (resPiece hT i).M) (u : Fin 3 → T.toDGA.A) : CellCarrier T (R₀ T) (R₀ T) :=
  ∑ h, MulOpposite.op (u h) • resPhi hT z h

lemma blmFun_add_left (z z' : Π i, (resPiece hT i).M) (u : Fin 3 → T.toDGA.A) :
    blmFun hT (z + z') u = blmFun hT z u + blmFun hT z' u := by
  simp only [blmFun, map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma blmFun_smul_left (c : k) (z : Π i, (resPiece hT i).M) (u : Fin 3 → T.toDGA.A) :
    blmFun hT (c • z) u = c • blmFun hT z u := by
  simp only [blmFun, map_smul, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun h _ ↦ smul_comm _ _ _

lemma blmFun_add_right (z : Π i, (resPiece hT i).M) (u u' : Fin 3 → T.toDGA.A) :
    blmFun hT z (u + u') = blmFun hT z u + blmFun hT z u' := by
  simp only [blmFun, Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]

lemma blmFun_smul_right (c : k) (z : Π i, (resPiece hT i).M) (u : Fin 3 → T.toDGA.A) :
    blmFun hT z (c • u) = c • blmFun hT z u := by
  simp only [blmFun, Pi.smul_apply, MulOpposite.op_smul, smul_assoc, Finset.smul_sum]

lemma op_smul_op_smul (c c' : T.toDGA.A) (x : CellCarrier T (R₀ T) (R₀ T)) :
    MulOpposite.op c • MulOpposite.op c' • x = MulOpposite.op (c' * c) • x := by
  rw [← mul_smul, ← MulOpposite.op_mul]

lemma blmFun_op_smul (b : (Window.dga T.toDGA).A) (z : Π i, (resPiece hT i).M)
    (u : Fin 3 → T.toDGA.A) :
    blmFun hT (MulOpposite.op b • z) u =
      blmFun hT z (@SMul.smul _ _ (colsModule (L := T.toDGA)).toSMul b u) := by
  simp only [blmFun, resPhi_op_smul, rowsAct_apply, Finset.smul_sum, op_smul_op_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [colsSMul_apply, Finset.op_sum, Finset.sum_smul]

lemma blmFun_right_op (c : T.toDGA.A) (z : Π i, (resPiece hT i).M) (u : Fin 3 → T.toDGA.A) :
    blmFun hT z (fun h ↦ u h * c) = MulOpposite.op c • blmFun hT z u := by
  simp only [blmFun, Finset.smul_sum, op_smul_op_smul]

lemma cellTotalD_op_smul {p : ℤ} (X : CellCarrier T (R₀ T) (R₀ T))
    (hX : ∀ i, X i ∈ (cellPiece T (R₀ T) (R₀ T) i).grading p) (c : T.toDGA.A) :
    cellTotalD (R₀ T) (R₀ T) (MulOpposite.op c • X) =
      MulOpposite.op c • cellTotalD (R₀ T) (R₀ T) X +
        (p.negOnePow : ℤ) • (MulOpposite.op (T.toDGA.d c) • X) := by
  induction c using DirectSum.Decomposition.inductionOn T.toDGA.grading with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    simp only [MulOpposite.op_add, add_smul, map_add, smul_add, h₁, h₂]
    abel
  | @homogeneous s c => exact cellTotalD_rightLeibniz (R₀ T) (R₀ T) p s X c.1 hX c.2

/-- The pairing of the window resolution with columns, as a balanced bilinear map. -/
def resBlm : BalancedBilinearMap (resRight hT) (colsB T.toDGA) (DiagRes T).rightModule where
  toLinearMap := LinearMap.mk₂ k (blmFun hT) (blmFun_add_left hT) (blmFun_smul_left hT)
    (blmFun_add_right hT) (blmFun_smul_right hT)
  map_grading p q z u := by
    change blmFun hT z.1 u.1 ∈ (DiagRes T).rightModule.grading (p + q)
    refine Submodule.sum_mem _ fun h _ ↦ ?_
    have hz : ∀ i, z.1 i ∈ (resPiece hT i).grading p := z.2
    exact (DiagRes T).rightModule.smul_mem p q (resPhi hT z.1 h) (u.1 h)
      (fun i ↦ resPhi_mem hT hz h i) (u.2 h)
  map_d p z u := by
    change cellTotalD (R₀ T) (R₀ T) (blmFun hT z.1 u) =
      blmFun hT (resD hT z.1) u + (p.negOnePow : ℤ) • blmFun hT z.1 (fun h ↦ T.toDGA.d (u h))
    have hz : ∀ i, z.1 i ∈ (resPiece hT i).grading p := z.2
    simp only [blmFun, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    refine (cellTotalD_op_smul _ (fun i ↦ resPhi_mem hT hz h i) (u h)).trans ?_
    congr 2
    exact (congrFun (resPhi_resD hT z.1) h).symm
  balance p q n z u b := by
    exact blmFun_op_smul hT b.1 z.1 u.1
  map_right z u c := by
    change blmFun hT z (fun h ↦ u h * c) = MulOpposite.op c • blmFun hT z u
    exact blmFun_right_op hT c z u

lemma resBlm_apply (z : Π i, (resPiece hT i).M) (u : Fin 3 → T.toDGA.A) :
    (resBlm hT).toLinearMap z u = blmFun hT z u := rfl

/-! #### The inverse -/

/-- `a ↦ a ⊗ 1` into `L ⊗ B`. -/
def bcLeftOne (T : FreeGradedQuiverDGA k) :
    T.toDGA.A →ₗ[k] (DifferentialGraded.baseChangeModule T.toDGA (Window.dga T.toDGA)).M where
  toFun a := bcTmul a 1
  map_add' a a' := bcTmul_add_left a a' 1
  map_smul' c a := bcTmul_smul_left c a 1

/-- The generator `a ⊗ E_ww q` of a window cell. -/
def genL (i : DCell T) : T.toDGA.A →ₗ[k] (resPiece hT i).M :=
  cornerProj (cellPL i) (Window.idem (cellW hT i) (cellPR i)) ∘ₗ bcLeftOne T

lemma genL_val (i : DCell T) (a : T.toDGA.A) :
    (genL hT i a).1 = bcTmul (a * (cellPL i).val) (Window.idem (cellW hT i) (cellPR i)).val := by
  refine (congrArg Subtype.val (cornerProj_tmul (cellPL i) (Window.idem (cellW hT i) (cellPR i)) a 1)).trans ?_
  change bcTmul (a * (cellPL i).val) ((Window.idem (cellW hT i) (cellPR i)).val * 1) = _
  rw [mul_one]

lemma genL_mul_idem (i : DCell T) (a : T.toDGA.A) : genL hT i (a * (cellPL i).val) = genL hT i a :=
  Subtype.ext (by rw [genL_val, genL_val, mul_assoc, (cellPL i).idem])

lemma rowMap_genL (i : DCell T) (a : T.toDGA.A) (h : Fin 3) :
    (rowMap (cellPL i) (cellPR i) (cellW hT i) (genL hT i a) h).1 =
      bcTmul (a * (cellPL i).val) (if h = cellW hT i then (cellPR i).val else 0) := by
  refine (rowMap_apply _ _ _ (genL hT i a) h).trans ?_
  rw [genL_val, rightBaseMap_tmul, Window.entryD_apply, Window.mat_idem, Matrix.single_apply]
  by_cases hh : h = cellW hT i
  · subst hh; simp
  · simp [Ne.symm hh, hh]

lemma blmFun_single_genL (i : DCell T) (a : T.toDGA.A) (v : Fin 3 → T.toDGA.A) :
    blmFun hT (Pi.single i (genL hT i a)) v =
      Pi.single (M := fun j ↦ (cellPiece T (R₀ T) (R₀ T) j).M) i
        (toC i (cornerTmul (cellPL i) (cellPR i) a (v (cellW hT i)))) := by
  funext j
  apply cellVal_injective j
  rw [blmFun, Finset.sum_apply, cellVal_sum]
  simp only [Pi.smul_apply, cellVal_op_smul, resPhi_single]
  by_cases hj : j = i
  · subst hj
    simp only [Pi.single_eq_same, cellVal_toC, rowMap_genL]
    rw [Finset.sum_eq_single (cellW hT j) (fun h _ hh ↦ by simp [hh, bcTmul_zero_right])
      (fun hh ↦ absurd (Finset.mem_univ _) hh)]
    simp only [ite_true, bcTmul_smul_right]
    rfl
  · simp only [Pi.single_eq_of_ne hj, cellVal_zero, smul_zero, Finset.sum_const_zero]

/-- Pure tensors of the window resolution with columns. -/
noncomputable abbrev pureR : (resRight hT).M →ₗ[k] (colsB T.toDGA).rightModule.M →ₗ[k]
    ((tensorCompFunctor (colsB T.toDGA)).obj (resRight hT)).M :=
  ((tensorDGFunctor (colsB T.toDGA)).pure (resRight hT)).toLinearMap

/-- The left window action on columns. -/
def colsAct (b : (Window.dga T.toDGA).A) :
    (colsB T.toDGA).rightModule.M →ₗ[k] (colsB T.toDGA).rightModule.M where
  toFun v := fun l ↦ ∑ j, Window.mat b l j * (show Fin 3 → T.toDGA.A from v) j
  map_add' v v' := funext fun l ↦ by
    change ∑ j, Window.mat b l j * (v j + v' j) = ∑ j, Window.mat b l j * v j + ∑ j, Window.mat b l j * v' j
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c v := funext fun l ↦ by
    change ∑ j, Window.mat b l j * (c • v j) = c • ∑ j, Window.mat b l j * v j
    simp only [mul_smul_comm, Finset.smul_sum]

lemma colsAct_apply (b : (Window.dga T.toDGA).A) (v : Fin 3 → T.toDGA.A) (l : Fin 3) :
    colsAct b v l = ∑ j, Window.mat b l j * v j := rfl

lemma colsAct_zero (v : (colsB T.toDGA).rightModule.M) : colsAct (0 : (Window.dga T.toDGA).A) v = 0 :=
  funext fun l ↦ by
    change ∑ j, Window.mat (0 : (Window.dga T.toDGA).A) l j * v j = 0
    simp

lemma colsAct_add (b b' : (Window.dga T.toDGA).A) (v : (colsB T.toDGA).rightModule.M) :
    colsAct (b + b') v = colsAct b v + colsAct b' v := funext fun l ↦ by
  change ∑ j, Window.mat (b + b') l j * v j = ∑ j, Window.mat b l j * v j + ∑ j, Window.mat b' l j * v j
  simp only [Window.mat_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma blmFun_op_smul' (b : (Window.dga T.toDGA).A) (z : Π i, (resPiece hT i).M)
    (u : Fin 3 → T.toDGA.A) : blmFun hT (MulOpposite.op b • z) u = blmFun hT z (colsAct b u) :=
  blmFun_op_smul hT b z u

lemma pureR_bal (x : (resRight hT).M) (b : (Window.dga T.toDGA).A)
    (v : (colsB T.toDGA).rightModule.M) :
    pureR hT (MulOpposite.op b • x) v = pureR hT x (colsAct b v) := by
  induction b using DirectSum.Decomposition.inductionOn (Window.dga T.toDGA).grading with
  | zero => rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply, colsAct_zero,
      map_zero]
  | add b₁ b₂ h₁ h₂ =>
    rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, h₁, h₂, colsAct_add, map_add]
  | @homogeneous n b =>
    induction x using DirectSum.Decomposition.inductionOn (resRight hT).grading with
    | zero => rw [smul_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    | add x₁ x₂ h₁ h₂ =>
      rw [smul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂]
    | @homogeneous p x =>
      induction v using DirectSum.Decomposition.inductionOn (colsB T.toDGA).rightModule.grading with
      | zero => rw [map_zero, map_zero, map_zero]
      | add v₁ v₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, map_add]
      | @homogeneous q v =>
        exact (((tensorDGFunctor (colsB T.toDGA)).pure (resRight hT)).balance p q n x v b).trans
          (congrArg (pureR hT x.1) (mkBimoduleOfLeftModule_leftAct _ _ _ _ _ _ n q b v))

/-- Inclusion of a cell into the window resolution. -/
def singleR (i : DCell T) : (resPiece hT i).M →ₗ[k] (resRight hT).M :=
  LinearMap.single k (fun j ↦ (resPiece hT j).M) i

lemma singleR_apply (i : DCell T) (x : (resPiece hT i).M) : singleR hT i x = Pi.single i x := rfl

/-- Inclusion of an entry into the columns. -/
def colSingle (T : FreeGradedQuiverDGA k) (w : Fin 3) : T.toDGA.A →ₗ[k] (colsB T.toDGA).rightModule.M :=
  LinearMap.single k (fun _ : Fin 3 ↦ T.toDGA.A) w

lemma colSingle_apply (w : Fin 3) (t : T.toDGA.A) : colSingle T w t = Pi.single w t := rfl

/-- The bilinear map of a cell into the tensor product. -/
noncomputable def invPiece (i : DCell T) : T.toDGA.A →ₗ[k] T.toDGA.A →ₗ[k]
    ((tensorCompFunctor (colsB T.toDGA)).obj (resRight hT)).M :=
  (pureR hT ∘ₗ singleR hT i ∘ₗ genL hT i).compl₂ (colSingle T (cellW hT i))

lemma invPiece_apply (i : DCell T) (a t : T.toDGA.A) :
    invPiece hT i a t = pureR hT (singleR hT i (genL hT i a)) (colSingle T (cellW hT i) t) := rfl

/-- The underlying element of `L ⊗ L` of a cell component, as a linear map. -/
def cellValL (i : DCell T) : (cellPiece T (R₀ T) (R₀ T) i).M →ₗ[k]
    (DifferentialGraded.baseChangeModule T.toDGA T.toDGA).M :=
  (idempotentSummandSubmodule _ (cornerIdem (cellPL i) (cellPR i))).subtype ∘ₗ ofC i

lemma cellValL_apply (i : DCell T) (x : (cellPiece T (R₀ T) (R₀ T) i).M) :
    cellValL i x = cellVal i x := ofC_val i x

/-- The inverse of the pairing. -/
noncomputable def invLin0 : CellCarrier T (R₀ T) (R₀ T) →ₗ[k]
    ((tensorCompFunctor (colsB T.toDGA)).obj (resRight hT)).M :=
  ∑ i, bcLift (invPiece hT i) ∘ₗ cellValL i ∘ₗ LinearMap.proj i

/-- The inverse of the pairing, on the diagonal resolution. -/
noncomputable def invLin : (DiagRes T).rightModule.M →ₗ[k]
    ((tensorCompFunctor (colsB T.toDGA)).obj (resRight hT)).M := invLin0 hT

lemma invLin_single (i : DCell T) (c : (cornerMod (cellPL i) (cellPR i)).M) :
    invLin0 hT (Pi.single (M := fun j ↦ (cellPiece T (R₀ T) (R₀ T) j).M) i (toC i c)) =
      bcLift (invPiece hT i) c.1 := by
  rw [invLin0, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, cellValL_apply,
      cellVal_toC]
  · intro j _ hj
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hj, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The map out of the tensor product induced by the pairing. -/
noncomputable def tensorHom : (tensorCompFunctor (colsB T.toDGA)).obj (resRight hT) ⟶
    (DiagRes T).rightModule :=
  ((tensorDGFunctor (colsB T.toDGA)).universal (resRight hT) (DiagRes T).rightModule
    (resBlm hT)).choose

lemma tensorHom_pure (x : (resRight hT).M) (y : (colsB T.toDGA).rightModule.M) :
    (tensorHom hT).toFun (pureR hT x y) = blmFun hT x y :=
  ((tensorDGFunctor (colsB T.toDGA)).universal (resRight hT) (DiagRes T).rightModule
    (resBlm hT)).choose_spec.1 x y

lemma tensorHom_bcLift (i : DCell T) (x : (DifferentialGraded.baseChangeModule T.toDGA T.toDGA).M) :
    (tensorHom hT).toFun (bcLift (invPiece hT i) x) =
      Pi.single (M := fun j ↦ (cellPiece T (R₀ T) (R₀ T) j).M) i
        (toC i (cornerProj (cellPL i) (cellPR i) x)) := by
  refine baseChange_induction (fun a t ↦ ?_) (fun x y hx hy ↦ ?_) x
  · rw [bcLift_tmul, invPiece_apply, tensorHom_pure, singleR_apply, colSingle_apply,
      blmFun_single_genL, Pi.single_eq_same, cornerProj_tmul]
  · rw [map_add, map_add, hx, hy, map_add, map_add, Pi.single_add]
    rfl

lemma tensorHom_invLin0 (y : CellCarrier T (R₀ T) (R₀ T)) : (tensorHom hT).toFun (invLin0 hT y) = y := by
  rw [invLin0, LinearMap.sum_apply, map_sum]
  conv_rhs => rw [← Finset.univ_sum_single y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorHom_bcLift, LinearMap.proj_apply,
    cellValL_apply, ← ofC_val, cornerProj_val, toC_ofC]

lemma tensorHom_invLin (y : (DiagRes T).rightModule.M) : (tensorHom hT).toFun (invLin hT y) = y :=
  tensorHom_invLin0 hT y

lemma genL_op_idem (i : DCell T) (a : T.toDGA.A) :
    MulOpposite.op (Window.idem (cellW hT i) (cellPR i)).val • genL hT i a = genL hT i a := by
  apply Subtype.ext
  change MulOpposite.op _ • (genL hT i a).1 = (genL hT i a).1
  rw [genL_val, bcTmul_smul_right, (Window.idem (cellW hT i) (cellPR i)).idem]

lemma singleR_op_smul (i : DCell T) (b : (Window.dga T.toDGA).A) (x : (resPiece hT i).M) :
    singleR hT i (MulOpposite.op b • x) = MulOpposite.op b • singleR hT i x := by
  funext j
  change Pi.single (M := fun j ↦ (resPiece hT j).M) i (MulOpposite.op b • x) j =
    MulOpposite.op b • (Pi.single (M := fun j ↦ (resPiece hT j).M) i x j)
  by_cases hj : j = i
  · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, smul_zero]

/-- Evaluation of a column. -/
def colEval (T : FreeGradedQuiverDGA k) (w : Fin 3) : (colsB T.toDGA).rightModule.M →ₗ[k] T.toDGA.A :=
  LinearMap.proj (R := k) (φ := fun _ : Fin 3 ↦ T.toDGA.A) w

lemma colsAct_idem (w : Fin 3) (q : DGIdem T.toDGA) (v : (colsB T.toDGA).rightModule.M) :
    colsAct (Window.idem w q).val v = colSingle T w (q.val * colEval T w v) := funext fun l ↦ by
  change ∑ j, Window.mat (Window.idem w q).val l j * v j =
    Pi.single (M := fun _ : Fin 3 ↦ T.toDGA.A) w (q.val * v w) l
  rw [Window.mat_idem]
  by_cases hl : l = w
  · subst hl
    rw [Pi.single_eq_same, Finset.sum_eq_single l (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · rw [Pi.single_eq_of_ne hl]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hl]

lemma pureR_single_genL (i : DCell T) (a : T.toDGA.A) (v : (colsB T.toDGA).rightModule.M) :
    pureR hT (singleR hT i (genL hT i a)) v =
      pureR hT (singleR hT i (genL hT i a)) (colSingle T (cellW hT i) ((cellPR i).val * colEval T (cellW hT i) v)) := by
  calc pureR hT (singleR hT i (genL hT i a)) v
      = pureR hT (singleR hT i (MulOpposite.op (Window.idem (cellW hT i) (cellPR i)).val •
          genL hT i a)) v := by rw [genL_op_idem]
    _ = pureR hT (singleR hT i (genL hT i a)) (colsAct (Window.idem (cellW hT i) (cellPR i)).val v) :=
        (congrArg (fun z ↦ pureR hT z v) (singleR_op_smul hT i _ _)).trans (pureR_bal hT _ _ v)
    _ = _ := by rw [colsAct_idem]

lemma invLin_blmFun_genL (i : DCell T) (a : T.toDGA.A) (v : (colsB T.toDGA).rightModule.M) :
    invLin hT ((resBlm hT).toLinearMap (singleR hT i (genL hT i a)) v) =
      pureR hT (singleR hT i (genL hT i a)) v := by
  refine (congrArg (invLin0 hT) (blmFun_single_genL hT i a v)).trans ?_
  refine (invLin_single hT i _).trans ?_
  refine Eq.trans ?_ (pureR_single_genL hT i a v).symm
  change bcLift (invPiece hT i) (bcTmul (a * (cellPL i).val) ((cellPR i).val * colEval T (cellW hT i) v)) = _
  rw [bcLift_tmul, invPiece_apply, genL_mul_idem]

lemma resBlm_single_op_smul (i : DCell T) (b : (Window.dga T.toDGA).A) (x : (resPiece hT i).M)
    (u : (colsB T.toDGA).rightModule.M) :
    (resBlm hT).toLinearMap (singleR hT i (MulOpposite.op b • x)) u =
      (resBlm hT).toLinearMap (singleR hT i x) (colsAct b u) :=
  (congrArg (fun z ↦ (resBlm hT).toLinearMap z u) (singleR_op_smul hT i b x)).trans
    (blmFun_op_smul' hT b _ u)

lemma pureR_single_op_smul (i : DCell T) (b : (Window.dga T.toDGA).A) (x : (resPiece hT i).M)
    (u : (colsB T.toDGA).rightModule.M) :
    pureR hT (singleR hT i (MulOpposite.op b • x)) u = pureR hT (singleR hT i x) (colsAct b u) :=
  (congrArg (fun z ↦ pureR hT z u) (singleR_op_smul hT i b x)).trans (pureR_bal hT _ b u)

lemma invLin_resBlm (z : (resRight hT).M) (u : (colsB T.toDGA).rightModule.M) :
    invLin hT ((resBlm hT).toLinearMap z u) = pureR hT z u := by
  let G : ∀ i : DCell T, (DifferentialGraded.baseChangeModule T.toDGA (Window.dga T.toDGA)).M →ₗ[k]
      (resRight hT).M := fun i ↦
    singleR hT i ∘ₗ (cornerProj (cellPL i) (Window.idem (cellW hT i) (cellPR i)) :
      _ →ₗ[k] (resPiece hT i).M)
  have key : ∀ (i : DCell T) (x : (DifferentialGraded.baseChangeModule T.toDGA (Window.dga T.toDGA)).M)
      (u : (colsB T.toDGA).rightModule.M),
      invLin hT ((resBlm hT).toLinearMap (G i x) u) = pureR hT (G i x) u := by
    intro i x
    refine baseChange_induction (fun a b ↦ ?_) (fun x y hx hy ↦ ?_) x
    · intro u
      have hg : cornerProj (cellPL i) (Window.idem (cellW hT i) (cellPR i)) (bcTmul a b) =
          MulOpposite.op b • genL hT i a := by
        rw [cornerProj_tmul]
        apply Subtype.ext
        change bcTmul _ _ = MulOpposite.op b • (genL hT i a).1
        rw [genL_val, bcTmul_smul_right]
      have hG : G i (bcTmul a b) = singleR hT i (MulOpposite.op b • genL hT i a) :=
        congrArg (singleR hT i) hg
      rw [hG, resBlm_single_op_smul, pureR_single_op_smul]
      exact invLin_blmFun_genL hT i a _
    · intro u
      rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy, map_add, LinearMap.add_apply]
  have hz : z = ∑ i, G i (z i).1 := by
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ ↦ (congrArg (singleR hT i) (cornerProj_val _ _ _)).symm)
    exact (Finset.univ_sum_single (show Π j, (resPiece hT j).M from z)).symm
  rw [hz, map_sum, LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ key i _ u

/-- The tensor product of the window resolution with the columns is the diagonal resolution. -/
noncomputable def tensorIsoDiag : (tensorCompFunctor (colsB T.toDGA)).obj (resRight hT) ≅
    (DiagRes T).rightModule :=
  dgModuleIsoFromBalanced (colsB T.toDGA) (resRight hT) (DiagRes T).rightModule (resBlm hT) (invLin hT)
    (invLin_resBlm hT) (tensorHom_invLin hT)

lemma tensorIsoDiag_hom_pure (x : (resRight hT).M) (y : (colsB T.toDGA).rightModule.M) :
    (tensorIsoDiag hT).hom.toFun (pureR hT x y) = blmFun hT x y :=
  dgModuleIsoFromBalanced_hom_pure _ _ _ _ _ _ _ x y

/-! #### The comparison with the regular bimodule -/

/-- The totalized left action on a homogeneous element is determined by the raw action. -/
lemma leftActionTotal_eq_of {A B : DifferentialGradedAlgebra.{u, u} k}
    (N : DifferentialGraded.Bimodule A B) {n : ℤ} (a : A.grading n)
    (g : N.rightModule.M →+ N.rightModule.M)
    (h : ∀ (q : ℤ) (y : N.rightModule.grading q),
      ((show N.rightModule.grading (q + n) from
        (N.leftAction.val.action n a).v q (q + n) (by omega) y) : N.rightModule.M) = g y)
    (y : N.rightModule.M) :
    DifferentialGraded.leftActionTotal A B N.rightModule N.leftAction.val (a : A.A) y = g y := by
  induction y using DirectSum.Decomposition.inductionOn N.rightModule.grading with
  | zero => rw [map_zero, map_zero]
  | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | @homogeneous q y => exact (leftAction_val A B N n q a y).symm.trans (h q y)

/-- The regular bimodule acts by multiplication. -/
lemma leftActionTotal_regularRight (b y : T.toDGA.A) :
    DifferentialGraded.leftActionTotal T.toDGA T.toDGA (regularRight T.toDGA.idHom).rightModule
      (regularRight T.toDGA.idHom).leftAction.val b y = b * y := by
  induction b using DirectSum.Decomposition.inductionOn T.toDGA.grading with
  | zero => rw [map_zero, LinearMap.zero_apply, zero_mul]
  | add b₁ b₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_mul]
  | @homogeneous n b =>
    refine leftActionTotal_eq_of (regularRight T.toDGA.idHom) b (AddMonoidHom.mulLeft b.1)
      (fun q y ↦ ?_) y
    exact regularBimoduleStructure_action T.toDGA.idHom n q b y

/-- The window resolution bimodule acts componentwise. -/
lemma leftActionTotal_resBimod (b : T.toDGA.A) (z : (resBimod hT).rightModule.M) :
    DifferentialGraded.leftActionTotal T.toDGA (Window.dga T.toDGA) (resBimod hT).rightModule
      (resBimod hT).leftAction.val b z =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (resLeftModule hT).toSMul) b z := by
  induction b using DirectSum.Decomposition.inductionOn T.toDGA.grading with
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact ((@zero_smul _ _ _ _ (resLeftModule hT).toMulActionWithZero.toSMulWithZero) z).symm
  | add b₁ b₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, h₁, h₂]
    exact ((@add_smul _ _ _ _ (resLeftModule hT) b₁ b₂ z)).symm
  | @homogeneous n b =>
    let g : (resRight hT).M →+ (resRight hT).M :=
      { toFun := fun z ↦ @HSMul.hSMul _ _ _ (@instHSMul _ _ (resLeftModule hT).toSMul) b.1 z
        map_zero' := @smul_zero _ _ _ (resLeftModule hT).toDistribMulAction.toDistribSMul.toSMulZeroClass b.1
        map_add' := fun z z' ↦ @smul_add _ _ _ (resLeftModule hT).toDistribMulAction.toDistribSMul b.1 z z' }
    exact leftActionTotal_eq_of (resBimod hT) b g (fun q y ↦ rfl) z

lemma dAug_op_smul (c : T.toDGA.A) (X : CellCarrier T (R₀ T) (R₀ T)) :
    dAug T (MulOpposite.op c • X) = dAug T X * c := (diagAug T).map_smul X c

lemma dAug_blmFun_left (b : T.toDGA.A) (z : Π i, (resPiece hT i).M) (u : Fin 3 → T.toDGA.A) :
    dAug T (blmFun hT (@HSMul.hSMul _ _ _ (@instHSMul _ _ (resLeftModule hT).toSMul) b z) u) =
      b * dAug T (blmFun hT z u) := by
  simp only [blmFun, map_sum, dAug_op_smul, Finset.mul_sum, resPhi_left, rowsLeft_apply,
    diagAug_cellLeftSMul, mul_assoc]

/-- The augmentation of the diagonal resolution, into the regular bimodule. -/
def diagAugR (T : FreeGradedQuiverDGA k) :
    (DiagRes T).rightModule ⟶ (regularRight T.toDGA.idHom).rightModule where
  toFun := (diagAug T).toFun
  map_smul := (diagAug T).map_smul
  map_grading := (diagAug T).map_grading
  map_d := (diagAug T).map_d

lemma quasiIso_diagAugR : QuasiIso ((forgetToCochainComplex T.toDGA).map (diagAugR T)) :=
  quasiIso_diagAug T

/-- The comparison of the window resolution tensored with columns and the regular bimodule. -/
noncomputable def resColsAug : compTensor (resBimod hT) (colsB T.toDGA) ⟶ regularRight T.toDGA.idHom :=
  homOfLeftActionTotal T.toDGA T.toDGA ((tensorIsoDiag hT).hom ≫ diagAugR T) fun b y ↦ by
    induction b using DirectSum.Decomposition.inductionOn T.toDGA.grading with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
    | add b₁ b₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, LinearMap.add_apply]
    | @homogeneous n b =>
      refine LinearMap.congr_fun (tensorObj_linearMap_ext (colsB T.toDGA) (resBimod hT).rightModule
        (((tensorIsoDiag hT).hom ≫ diagAugR T).toFun ∘ₗ
          DifferentialGraded.leftActionTotal T.toDGA T.toDGA
            (compTensor (resBimod hT) (colsB T.toDGA)).rightModule
            (compTensor (resBimod hT) (colsB T.toDGA)).leftAction.val b.1)
        (DifferentialGraded.leftActionTotal T.toDGA T.toDGA (regularRight T.toDGA.idHom).rightModule
            (regularRight T.toDGA.idHom).leftAction.val b.1 ∘ₗ
          ((tensorIsoDiag hT).hom ≫ diagAugR T).toFun) fun x y ↦ ?_) y
      refine (congrArg ((tensorIsoDiag hT).hom ≫ diagAugR T).toFun
        (compTensor_leftActionTotal_tensorPure (resBimod hT) (colsB T.toDGA) b x y)).trans ?_
      refine Eq.trans ?_ (leftActionTotal_regularRight b.1 _).symm
      refine (congrArg (fun x' ↦ ((tensorIsoDiag hT).hom ≫ diagAugR T).toFun
        (((colsB T.toDGA).tensorPure (resBimod hT).rightModule).toLinearMap x' y))
        (leftActionTotal_resBimod hT b.1 x)).trans ?_
      change dAug T ((tensorIsoDiag hT).hom.toFun (pureR hT _ y)) =
        b.1 * dAug T ((tensorIsoDiag hT).hom.toFun (pureR hT x y))
      refine (congrArg (dAug T) (tensorIsoDiag_hom_pure hT _ y)).trans ?_
      refine Eq.trans ?_ (congrArg (fun t ↦ b.1 * dAug T t) (tensorIsoDiag_hom_pure hT x y)).symm
      exact dAug_blmFun_left hT b.1 x y

lemma quasiIso_resColsAug :
    QuasiIso ((forgetToCochainComplex T.toDGA).map (resColsAug hT).rightHom) := by
  change QuasiIso ((forgetToCochainComplex T.toDGA).map ((tensorIsoDiag hT).hom ≫ diagAugR T))
  rw [Functor.map_comp]
  have := quasiIso_diagAugR (T := T)
  infer_instance

end TensorIso

end GorensteinSymmetry.Part4
