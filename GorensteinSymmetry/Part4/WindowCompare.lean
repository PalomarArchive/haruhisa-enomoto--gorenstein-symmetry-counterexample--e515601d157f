module

public import GorensteinSymmetry.Part4.WindowBimodule
public import GorensteinSymmetry.Part4.WindowJ
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocInverse
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleVariable

/-! # The window of a bimodule against the columns

For a dg `(L, L)`-bimodule `C` with `U = colsB L`, the map
`φ : win C ⊗_B U → U ⊗_L C`, `w ⊗ u ↦ Σ_i e_i ⊗ Σ_h w_{ih} u_h`, is a map of `(B, L)`-bimodules.
When the right `L`-module of `C` has a finite dual basis of degree-zero cocycles it is an
isomorphism (`WinCmp.phiIso`). -/

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

open Part23

universe u

namespace WinCmp

variable {k : Type u} [Field k] {L : DifferentialGradedAlgebra.{u, u} k} (C : Bimodule L L)

/-- The entries of a column. -/
abbrev cv (u : (colsB L).rightModule.M) (h : Fin 3) : L.A := (show Fin 3 → L.A from u) h

/-- The matrix of an element of the window. -/
abbrev wm (w : (winBim C).rightModule.M) : Matrix (Fin 3) (Fin 3) C.rightModule.M :=
  WinBim.mt C.rightModule (show WinBim.Wm C.rightModule from w)

/-- Pure tensors of the target `U ⊗_L C`. -/
abbrev pT : (colsB L).rightModule.M →ₗ[k] C.rightModule.M →ₗ[k]
    (compTensor (colsB L) C).rightModule.M :=
  (tensorPure C (colsB L).rightModule).toLinearMap

/-- Pure tensors of the source `win C ⊗_B U`. -/
abbrev pS : (winBim C).rightModule.M →ₗ[k] (colsB L).rightModule.M →ₗ[k]
    (compTensor (winBim C) (colsB L)).rightModule.M :=
  (tensorPure (colsB L) (winBim C).rightModule).toLinearMap

variable {C}

lemma cv_smul (u : (colsB L).rightModule.M) (a : L.A) (h : Fin 3) :
    cv (MulOpposite.op a • u) h = cv u h * a := rfl

lemma cv_d (u : (colsB L).rightModule.M) (h : Fin 3) :
    cv ((colsB L).rightModule.d u) h = L.d (cv u h) := rfl

lemma wm_rsmul (w : (winBim C).rightModule.M) (b : (Window.dga L).A) (i j : Fin 3) :
    wm C (MulOpposite.op b • w) i j = ∑ h, MulOpposite.op (Window.mat b h j) • wm C w i h := rfl

lemma wm_d (w : (winBim C).rightModule.M) (i j : Fin 3) :
    wm C ((winBim C).rightModule.d w) i j = C.rightModule.d (wm C w i j) := rfl

lemma latN_colsB (b : (Window.dga L).A) (u : (colsB L).rightModule.M) (h : Fin 3) :
    cv (latN (colsB L) b u) h = ∑ l, Window.mat b h l * cv u l := by
  unfold colsB latN
  erw [leftActionTotal_mk]
  rfl

lemma unitCol_d (i : Fin 3) : (colsB L).rightModule.d (unitCol L i) = 0 := by
  funext h
  change L.d (Pi.single (M := fun _ : Fin 3 ↦ L.A) i 1 h) = 0
  by_cases hh : h = i
  · subst hh; rw [Pi.single_eq_same]
    exact (L.d_mem 0 1 SetLike.GradedOne.one_mem) |> fun _ ↦ by
      simpa using L.leibniz 0 0 1 1 SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem |>
        fun h ↦ by
          have h' : L.d 1 = L.d 1 + L.d 1 := by simpa using h
          exact left_eq_add.mp h' |>.symm ▸ rfl
  · rw [Pi.single_eq_of_ne hh, map_zero]

/-- The right Leibniz rule for an arbitrary scalar. -/
lemma rleib (M : DifferentialGradedModule.{u, u, u} L) {p : ℤ} {x : M.M} (hx : x ∈ M.grading p)
    (a : L.A) : M.d (MulOpposite.op a • x) =
      MulOpposite.op a • M.d x + (p.negOnePow : ℤ) • MulOpposite.op (L.d a) • x := by
  induction a using DirectSum.Decomposition.inductionOn L.grading with
  | zero => simp
  | add a a' ha ha' =>
    simp only [MulOpposite.op_add, add_smul, map_add, ha, ha', smul_add]
    abel
  | @homogeneous q a => exact M.leibniz p q x a hx a.2

lemma pT_mem {q : ℤ} (i : Fin 3) {m : C.rightModule.M} (hm : m ∈ C.rightModule.grading q) :
    pT C (unitCol L i) m ∈ (compTensor (colsB L) C).rightModule.grading q := by
  have := (tensorPure C (colsB L).rightModule).map_grading 0 q ⟨_, unitCol_mem L i⟩ ⟨m, hm⟩
  rw [zero_add] at this
  exact this

lemma pT_d (i : Fin 3) (m : C.rightModule.M) :
    (compTensor (colsB L) C).rightModule.d (pT C (unitCol L i) m) =
      pT C (unitCol L i) (C.rightModule.d m) := by
  have := (tensorPure C (colsB L).rightModule).map_d 0 ⟨_, unitCol_mem L i⟩ m
  rw [show (colsB L).rightModule.d (unitCol L i) = 0 from unitCol_d i, map_zero,
    LinearMap.zero_apply, zero_add, Int.negOnePow_zero, Units.val_one, one_smul] at this
  exact this

lemma wm_add (w w' : (winBim C).rightModule.M) (i j : Fin 3) :
    wm C (w + w') i j = wm C w i j + wm C w' i j := rfl

lemma wm_smulk (c : k) (w : (winBim C).rightModule.M) (i j : Fin 3) :
    wm C (c • w) i j = c • wm C w i j := rfl

lemma cv_add (u u' : (colsB L).rightModule.M) (h : Fin 3) : cv (u + u') h = cv u h + cv u' h := rfl

lemma cv_smulk (c : k) (u : (colsB L).rightModule.M) (h : Fin 3) : cv (c • u) h = c • cv u h :=
  rfl

variable (C)

/-- The value of `φ` on `w ⊗ u`. -/
def phiFun (w : (winBim C).rightModule.M) (u : (colsB L).rightModule.M) :
    (compTensor (colsB L) C).rightModule.M :=
  ∑ i, ∑ h, pT C (unitCol L i) (MulOpposite.op (cv u h) • wm C w i h)

/-- `φ` as a bilinear map. -/
def phiBil : (winBim C).rightModule.M →ₗ[k] (colsB L).rightModule.M →ₗ[k]
    (compTensor (colsB L) C).rightModule.M :=
  LinearMap.mk₂ k (phiFun C)
    (fun w w' u ↦ by
      simp only [phiFun, wm_add, smul_add, map_add, Finset.sum_add_distrib])
    (fun c w u ↦ by
      simp only [phiFun, wm_smulk, smul_comm _ c, map_smul, Finset.smul_sum])
    (fun w u u' ↦ by
      simp only [phiFun, cv_add, MulOpposite.op_add, add_smul, map_add, Finset.sum_add_distrib])
    (fun c w u ↦ by
      simp only [phiFun, cv_smulk, MulOpposite.op_smul, smul_assoc, map_smul, Finset.smul_sum])

lemma phiBil_apply (w : (winBim C).rightModule.M) (u : (colsB L).rightModule.M) :
    phiBil C w u = phiFun C w u := rfl

/-- `φ` is balanced. -/
def phiBal : BalancedBilinearMap (winBim C).rightModule (colsB L)
    (compTensor (colsB L) C).rightModule where
  toLinearMap := phiBil C
  map_grading p q x y := by
    rw [phiBil_apply]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun h _ ↦ pT_mem i ?_
    exact C.rightModule.smul_mem p q _ _ (x.2 i h) (y.2 h)
  map_d p x y := by
    rw [phiBil_apply, phiBil_apply, phiBil_apply, phiFun, phiFun, phiFun, map_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [pT_d, rleib C.rightModule (x.2 i h), map_add, map_zsmul]
    rfl
  balance p q n x y a := by
    rw [leftAction_val _ _ (colsB L) n q a y, phiBil_apply, phiBil_apply, phiFun, phiFun]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_sum, ← map_sum]
    congr 1
    simp only [wm_rsmul, latN_colsB, Finset.smul_sum, Finset.op_sum, Finset.sum_smul,
      MulOpposite.op_mul, mul_smul]
    exact Finset.sum_comm
  map_right x y b := by
    rw [phiBil_apply, phiBil_apply, phiFun, phiFun, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [cv_smul, MulOpposite.op_mul, mul_smul]
    exact (tensorPure C (colsB L).rightModule).map_right _ _ _

/-- `φ` on the right modules. -/
def phiR : (compTensor (winBim C) (colsB L)).rightModule ⟶ (compTensor (colsB L) C).rightModule :=
  ((tensorDGFunctor (colsB L)).universal _ _ (phiBal C)).exists.choose

lemma phiR_pure (w : (winBim C).rightModule.M) (u : (colsB L).rightModule.M) :
    (phiR C).toFun (pS C w u) = phiFun C w u :=
  ((tensorDGFunctor (colsB L)).universal _ _ (phiBal C)).exists.choose_spec w u

/-- The unit column as an element of `U`. -/
abbrev uc (i : Fin 3) : (colsB L).rightModule.M := unitCol L i

lemma cv_uc (i h : Fin 3) : cv (uc (L := L) i) h = if h = i then 1 else 0 := by
  change Pi.single (M := fun _ : Fin 3 ↦ L.A) i 1 h = _
  by_cases hh : h = i
  · subst hh; rw [Pi.single_eq_same, if_pos rfl]
  · rw [Pi.single_eq_of_ne hh, if_neg hh]

lemma latN_uc (b : (Window.dga L).A) (i : Fin 3) :
    latN (colsB L) b (uc i) = ∑ l, MulOpposite.op (Window.mat b l i) • uc (L := L) l := by
  funext j
  change cv (latN (colsB L) b (uc i)) j = ∑ l, cv (MulOpposite.op (Window.mat b l i) • uc l) j
  rw [latN_colsB]
  simp only [cv_smul, cv_uc, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma latN_unitCol_pT (b : (Window.dga L).A) {n : ℤ} (hb : b ∈ (Window.dga L).grading n)
    (i : Fin 3) (m : C.rightModule.M) :
    pT C (latN (colsB L) b (uc i)) m =
      ∑ l, pT C (uc l) (latN C (Window.mat b l i) m) := by
  rw [latN_uc, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact tensorPure_balance_total C (colsB L).rightModule ⟨_, hb l i⟩ _ m

lemma phiR_lat (b : (Window.dga L).A) :
    (phiR C).toFun ∘ₗ latN (compTensor (winBim C) (colsB L)) b =
      latN (compTensor (colsB L) C) b ∘ₗ (phiR C).toFun := by
  induction b using DirectSum.Decomposition.inductionOn (Window.dga L).grading with
  | zero => simp
  | add b c hb hc => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hb, hc]
  | @homogeneous n b =>
    refine tensorObj_linearMap_ext (colsB L) (winBim C).rightModule _ _ fun w u ↦ ?_
    change (phiR C).toFun (leftActionTotal _ _ (compTensor (winBim C) (colsB L)).rightModule
        (compTensor (winBim C) (colsB L)).leftAction.val b (pS C w u)) =
      leftActionTotal _ _ (compTensor (colsB L) C).rightModule
        (compTensor (colsB L) C).leftAction.val b ((phiR C).toFun (pS C w u))
    erw [compTensor_leftActionTotal_tensorPure (winBim C) (colsB L) b w u]
    erw [phiR_pure, phiR_pure]
    rw [phiFun, phiFun, map_sum]
    simp_rw [map_sum]
    have key : ∀ (i h : Fin 3), leftActionTotal _ _ (compTensor (colsB L) C).rightModule
        (compTensor (colsB L) C).leftAction.val b
          (pT C (uc i) (MulOpposite.op (cv u h) • wm C w i h)) =
        ∑ l, pT C (uc l) (latN C (Window.mat b l i)
          (MulOpposite.op (cv u h) • wm C w i h)) := fun i h ↦ by
      erw [compTensor_leftActionTotal_tensorPure (colsB L) C b]
      exact latN_unitCol_pT (C := C) (b : (Window.dga L).A) b.2 i _
    simp_rw [key]
    have e : ∀ F : Fin 3 → Fin 3 → Fin 3 → (compTensor (colsB L) C).rightModule.M,
        ∑ i, ∑ h, ∑ l, F i h l = ∑ l, ∑ h, ∑ i, F i h l := fun F ↦
      calc ∑ i, ∑ h, ∑ l, F i h l = ∑ i, ∑ l, ∑ h, F i h l :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ h, F i h l := Finset.sum_comm
        _ = ∑ l, ∑ h, ∑ i, F i h l := Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    rw [e]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← map_sum]
    congr 1
    change MulOpposite.op (cv u h) • WinBim.mt C.rightModule (latN (winBim C) b w) l h = _
    rw [latN_winBim, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (latN_op_smul C _ _ _).symm

/-- **`φ : win C ⊗_B U → U ⊗_L C` as a map of `(B, L)`-bimodules.** -/
def phi : compTensor (winBim C) (colsB L) ⟶ compTensor (colsB L) C :=
  homOfLeftActionTotal (Window.dga L) L (phiR C) (fun b y ↦ LinearMap.congr_fun (phiR_lat C b) y)

/-! ### The inverse, from a dual basis -/

end WinCmp

/-- A finite dual basis of degree-zero cocycles for the right `L`-module of `C`. -/
structure DualBasis {k : Type u} [Field k] {L : DifferentialGradedAlgebra.{u, u} k}
    (C : Bimodule L L) where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  b : ι → C.rightModule.M
  b_mem : ∀ β, b β ∈ C.rightModule.grading 0
  b_d : ∀ β, C.rightModule.d (b β) = 0
  c : ι → C.rightModule.M →ₗ[k] L.A
  c_mem : ∀ β (n : ℤ) x, x ∈ C.rightModule.grading n → c β x ∈ L.grading n
  c_d : ∀ β x, c β (C.rightModule.d x) = L.d (c β x)
  c_smul : ∀ β x (a : L.A), c β (MulOpposite.op a • x) = c β x * a
  sum_eq : ∀ x, ∑ β, MulOpposite.op (c β x) • b β = x

attribute [instance] DualBasis.fintype DualBasis.decEq

namespace WinCmp

variable {k : Type u} [Field k] {L : DifferentialGradedAlgebra.{u, u} k} {C : Bimodule L L}
  (D : DualBasis C)

lemma latN_sum_any (a : L.A) (s : Finset (Fin 3)) (f : Fin 3 → C.rightModule.M) :
    latN C a (∑ i ∈ s, f i) = ∑ i ∈ s, latN C a (f i) := map_sum _ _ _

/-- Balance of the pure tensors of `U ⊗_L C` for an arbitrary scalar. -/
lemma pT_balance (a : L.A) (x : (colsB L).rightModule.M) (m : C.rightModule.M) :
    pT C (MulOpposite.op a • x) m = pT C x (latN C a m) := by
  induction a using DirectSum.Decomposition.inductionOn L.grading with
  | zero =>
    rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply, WinBim.latN_zero',
      map_zero]
  | add a a' ha ha' =>
    rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, ha, ha', WinBim.latN_add',
      map_add]
  | @homogeneous n a => exact tensorPure_balance_total C (colsB L).rightModule a x m

/-- Balance of the pure tensors of `win C ⊗_B U` for an arbitrary scalar. -/
lemma pS_balance (b : (Window.dga L).A) (w : (winBim C).rightModule.M)
    (u : (colsB L).rightModule.M) :
    pS C (MulOpposite.op b • w) u = pS C w (latN (colsB L) b u) := by
  induction b using DirectSum.Decomposition.inductionOn (Window.dga L).grading with
  | zero =>
    rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply,
      show latN (colsB L) 0 = 0 from map_zero _, LinearMap.zero_apply, map_zero]
  | add b b' hb hb' =>
    rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, hb, hb',
      show latN (colsB L) (b + b') = latN (colsB L) b + latN (colsB L) b' from map_add _ _ _,
      LinearMap.add_apply, map_add]
  | @homogeneous n b => exact tensorPure_balance_total (colsB L) (winBim C).rightModule b w u

lemma col_eq (u : (colsB L).rightModule.M) :
    u = ∑ i, MulOpposite.op (cv u i) • uc (L := L) i := by
  funext j
  change cv u j = ∑ i, cv (MulOpposite.op (cv u i) • uc i) j
  simp only [cv_smul, cv_uc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

lemma c_mem_windowSub (β : D.ι) {h : ℤ} {x : C.rightModule.M} (hx : x ∈ WinBim.sub C.rightModule h) :
    D.c β x ∈ windowSub L h := by
  induction hx using Submodule.iSup_induction' with
  | mem n x hx => exact mem_windowSub_of_mem n.2 (D.c_mem β n x hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- The diagonal matrix with entry `b β`. -/
def dg (β : D.ι) : (winBim C).rightModule.M :=
  (⟨Matrix.diagonal fun _ ↦ D.b β, fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]
      exact WinBim.mem_sub_of_mem (by simp) (D.b_mem β)
    · rw [Matrix.diagonal_apply_ne _ hij]; exact Submodule.zero_mem _⟩ : WinBim.Wm C.rightModule)

lemma wm_dg (β : D.ι) (i j : Fin 3) : wm C (dg D β) i j = if i = j then D.b β else 0 := by
  change Matrix.diagonal (fun _ ↦ D.b β) i j = _
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, if_pos rfl]
  · rw [Matrix.diagonal_apply_ne _ hij, if_neg hij]

lemma dg_mem (β : D.ι) : dg D β ∈ (winBim C).rightModule.grading 0 := fun i j ↦ by
  rw [show WinBim.mt C.rightModule (show WinBim.Wm C.rightModule from dg D β) i j =
    wm C (dg D β) i j from rfl, wm_dg]
  split_ifs
  · exact D.b_mem β
  · exact Submodule.zero_mem _

lemma dg_d (β : D.ι) : (winBim C).rightModule.d (dg D β) = 0 := by
  apply Subtype.ext
  ext i j
  change C.rightModule.d (wm C (dg D β) i j) = 0
  rw [wm_dg]
  split_ifs
  · exact D.b_d β
  · exact map_zero _

/-- The coefficient matrix `C_β(w) ∈ B` of an element of the window. -/
def cmat (β : D.ι) (w : (winBim C).rightModule.M) : (Window.dga L).A :=
  (⟨fun i j ↦ D.c β (wm C w i j), fun i j ↦ c_mem_windowSub D β
    ((show WinBim.Wm C.rightModule from w).2 i j)⟩ : Window.W L)

lemma mat_cmat (β : D.ι) (w : (winBim C).rightModule.M) (i j : Fin 3) :
    Window.mat (cmat D β w) i j = D.c β (wm C w i j) := rfl

lemma sum_cmat (w : (winBim C).rightModule.M) :
    ∑ β, MulOpposite.op (cmat D β w) • dg D β = w := by
  apply Subtype.ext
  ext i j
  change WinBim.entry C.rightModule i j (∑ β, MulOpposite.op (cmat D β w) • dg D β) =
    wm C w i j
  refine (map_sum (WinBim.entry C.rightModule i j) (fun β ↦ (show WinBim.Wm C.rightModule from
    MulOpposite.op (cmat D β w) • dg D β)) Finset.univ).trans ?_
  change ∑ β, wm C (MulOpposite.op (cmat D β w) • dg D β) i j = wm C w i j
  simp only [wm_rsmul, mat_cmat, wm_dg, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  exact D.sum_eq _

/-- The column `i ↦ c_β(u_i · m)`. -/
def colF (β : D.ι) (u : (colsB L).rightModule.M) (m : C.rightModule.M) :
    (colsB L).rightModule.M :=
  (show Fin 3 → L.A from fun i ↦ D.c β (latN C (cv u i) m))

lemma cv_colF (β : D.ι) (u : (colsB L).rightModule.M) (m : C.rightModule.M) (i : Fin 3) :
    cv (colF D β u m) i = D.c β (latN C (cv u i) m) := rfl

lemma colF_add_left (β : D.ι) (u u' : (colsB L).rightModule.M) (m : C.rightModule.M) :
    colF D β (u + u') m = colF D β u m + colF D β u' m := by
  funext i
  change D.c β (latN C (cv u i + cv u' i) m) = D.c β (latN C (cv u i) m) + D.c β (latN C (cv u' i) m)
  rw [WinBim.latN_add', map_add]

lemma colF_smul_left (β : D.ι) (c : k) (u : (colsB L).rightModule.M) (m : C.rightModule.M) :
    colF D β (c • u) m = c • colF D β u m := by
  funext i
  change D.c β (latN C (c • cv u i) m) = c • D.c β (latN C (cv u i) m)
  rw [show latN C (c • cv u i) = c • latN C (cv u i) from map_smul _ _ _, LinearMap.smul_apply,
    map_smul]

lemma colF_add_right (β : D.ι) (u : (colsB L).rightModule.M) (m m' : C.rightModule.M) :
    colF D β u (m + m') = colF D β u m + colF D β u m' := by
  funext i
  change D.c β (latN C (cv u i) (m + m')) = D.c β (latN C (cv u i) m) + D.c β (latN C (cv u i) m')
  rw [map_add, map_add]

lemma colF_smul_right (β : D.ι) (c : k) (u : (colsB L).rightModule.M) (m : C.rightModule.M) :
    colF D β u (c • m) = c • colF D β u m := by
  funext i
  change D.c β (latN C (cv u i) (c • m)) = c • D.c β (latN C (cv u i) m)
  rw [map_smul, map_smul]

/-- The value of `ψ` on `u ⊗ m`. -/
def psiFun (u : (colsB L).rightModule.M) (m : C.rightModule.M) :
    (compTensor (winBim C) (colsB L)).rightModule.M :=
  ∑ β, pS C (dg D β) (colF D β u m)

/-- `ψ` as a bilinear map. -/
def psiBil : (colsB L).rightModule.M →ₗ[k] C.rightModule.M →ₗ[k]
    (compTensor (winBim C) (colsB L)).rightModule.M :=
  LinearMap.mk₂ k (psiFun D)
    (fun u u' m ↦ by simp only [psiFun, colF_add_left, map_add, Finset.sum_add_distrib])
    (fun c u m ↦ by simp only [psiFun, colF_smul_left, map_smul, Finset.smul_sum])
    (fun u m m' ↦ by simp only [psiFun, colF_add_right, map_add, Finset.sum_add_distrib])
    (fun c u m ↦ by simp only [psiFun, colF_smul_right, map_smul, Finset.smul_sum])

lemma psiBil_apply (u : (colsB L).rightModule.M) (m : C.rightModule.M) :
    psiBil D u m = psiFun D u m := rfl

lemma pS_dg_mem (β : D.ι) {q : ℤ} {v : (colsB L).rightModule.M}
    (hv : v ∈ (colsB L).rightModule.grading q) :
    pS C (dg D β) v ∈ (compTensor (winBim C) (colsB L)).rightModule.grading q := by
  have := (tensorPure (colsB L) (winBim C).rightModule).map_grading 0 q ⟨_, dg_mem D β⟩ ⟨v, hv⟩
  rw [zero_add] at this
  exact this

lemma pS_dg_d (β : D.ι) (v : (colsB L).rightModule.M) :
    (compTensor (winBim C) (colsB L)).rightModule.d (pS C (dg D β) v) =
      pS C (dg D β) ((colsB L).rightModule.d v) := by
  have := (tensorPure (colsB L) (winBim C).rightModule).map_d 0 ⟨_, dg_mem D β⟩ v
  rw [show (winBim C).rightModule.d (dg D β) = 0 from dg_d D β, map_zero,
    LinearMap.zero_apply, zero_add, Int.negOnePow_zero, Units.val_one, one_smul] at this
  exact this

/-- `ψ` is balanced. -/
def psiBal : BalancedBilinearMap (colsB L).rightModule C
    (compTensor (winBim C) (colsB L)).rightModule where
  toLinearMap := psiBil D
  map_grading p q u m := by
    rw [psiBil_apply]
    refine Submodule.sum_mem _ fun β _ ↦ pS_dg_mem D β fun i ↦ ?_
    change D.c β (latN C (cv u i) m) ∈ L.grading (p + q)
    refine D.c_mem β _ _ ?_
    rw [add_comm]
    exact leftActionTotal_apply_mem L L C.rightModule C.leftAction.val ⟨_, u.2 i⟩ m
  map_d p u m := by
    rw [psiBil_apply, psiBil_apply, psiBil_apply, psiFun, psiFun, psiFun, map_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [pS_dg_d, ← map_zsmul, ← map_add]
    congr 1
    funext i
    change L.d (D.c β (latN C (cv u i) m)) =
      D.c β (latN C (L.d (cv u i)) m) + (p.negOnePow : ℤ) • D.c β (latN C (cv u i)
        (C.rightModule.d m))
    rw [← D.c_d, leftActionTotal_leibniz L L C.rightModule C.leftAction.val ⟨_, u.2 i⟩, map_add,
      map_zsmul]
  balance p q n u m a := by
    rw [leftAction_val _ _ C n q a m, psiBil_apply, psiBil_apply, psiFun, psiFun]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    funext i
    change D.c β (latN C (cv (u : (colsB L).rightModule.M) i * a) m) =
      D.c β (latN C (cv (u : (colsB L).rightModule.M) i) (latN C a m))
    rw [WinBim.latN_mul']
  map_right u m a := by
    rw [psiBil_apply, psiBil_apply, psiFun, psiFun, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    refine Eq.trans ?_ ((tensorPure (colsB L) (winBim C).rightModule).map_right _ _ a)
    congr 1
    funext i
    change D.c β (latN C (cv u i) (MulOpposite.op a • m)) = D.c β (latN C (cv u i) m) * a
    rw [latN_op_smul, D.c_smul]

/-- `ψ` on the right modules. -/
def psiR : (compTensor (colsB L) C).rightModule ⟶ (compTensor (winBim C) (colsB L)).rightModule :=
  ((tensorDGFunctor C).universal _ _ (psiBal D)).exists.choose

lemma psiR_pure (u : (colsB L).rightModule.M) (m : C.rightModule.M) :
    (psiR D).toFun (pT C u m) = psiFun D u m :=
  ((tensorDGFunctor C).universal _ _ (psiBal D)).exists.choose_spec u m

lemma phiFun_dg (β : D.ι) (v : (colsB L).rightModule.M) :
    phiFun C (dg D β) v = ∑ i, pT C (uc i) (MulOpposite.op (cv v i) • D.b β) := by
  rw [phiFun]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_sum]
  congr 1
  simp only [wm_dg, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma phi_psi : (phiR C).toFun ∘ₗ (psiR D).toFun = LinearMap.id := by
  refine tensorObj_linearMap_ext C (colsB L).rightModule _ _ fun u m ↦ ?_
  change (phiR C).toFun ((psiR D).toFun (pT C u m)) = pT C u m
  erw [psiR_pure]
  rw [psiFun, map_sum]
  have h1 : ∀ β, (phiR C).toFun (pS C (dg D β) (colF D β u m)) =
      ∑ i, pT C (uc i) (MulOpposite.op (D.c β (latN C (cv u i) m)) • D.b β) := fun β ↦ by
    erw [phiR_pure]
    rw [phiFun_dg]
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  conv_rhs => rw [col_eq u, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_sum, D.sum_eq, pT_balance]

lemma colF_uc (β : D.ι) (i : Fin 3) (m : C.rightModule.M) :
    colF D β (uc i) m = MulOpposite.op (D.c β m) • uc (L := L) i := by
  funext j
  change D.c β (latN C (cv (uc i) j) m) = cv (MulOpposite.op (D.c β m) • uc i) j
  rw [cv_smul, cv_uc]
  split_ifs
  · rw [WinBim.latN_one', one_mul]
  · rw [WinBim.latN_zero', map_zero, zero_mul]

lemma psi_phi : (psiR D).toFun ∘ₗ (phiR C).toFun = LinearMap.id := by
  refine tensorObj_linearMap_ext (colsB L) (winBim C).rightModule _ _ fun w u ↦ ?_
  change (psiR D).toFun ((phiR C).toFun (pS C w u)) = pS C w u
  erw [phiR_pure]
  rw [phiFun, map_sum]
  simp_rw [map_sum]
  have h1 : ∀ i h, (psiR D).toFun (pT C (uc i) (MulOpposite.op (cv u h) • wm C w i h)) =
      ∑ β, pS C (dg D β) (MulOpposite.op (D.c β (wm C w i h) * cv u h) • uc (L := L) i) :=
    fun i h ↦ by
      erw [psiR_pure]
      rw [psiFun]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [colF_uc, D.c_smul]
  simp_rw [h1]
  have e : ∀ F : Fin 3 → Fin 3 → D.ι → (compTensor (winBim C) (colsB L)).rightModule.M,
      ∑ i, ∑ h, ∑ β, F i h β = ∑ β, ∑ i, ∑ h, F i h β := fun F ↦
    calc ∑ i, ∑ h, ∑ β, F i h β = ∑ i, ∑ β, ∑ h, F i h β :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ β, ∑ i, ∑ h, F i h β := Finset.sum_comm
  rw [e]
  have h2 : ∀ β, ∑ i, ∑ h, pS C (dg D β)
      (MulOpposite.op (D.c β (wm C w i h) * cv u h) • uc (L := L) i) =
      pS C (MulOpposite.op (cmat D β w) • dg D β) u := fun β ↦ by
    rw [pS_balance]
    simp_rw [← map_sum]
    congr 1
    funext j
    change cv (∑ i, ∑ h, MulOpposite.op (D.c β (wm C w i h) * cv u h) • uc (L := L) i) j =
      cv (latN (colsB L) (cmat D β w) u) j
    rw [latN_colsB]
    simp only [cv, Finset.sum_apply]
    change ∑ i, ∑ h, cv (MulOpposite.op (D.c β (wm C w i h) * cv u h) • uc (L := L) i) j = _
    simp only [cv_smul, cv_uc, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, mat_cmat]
  simp_rw [h2]
  rw [← LinearMap.sum_apply, ← map_sum, sum_cmat]

/-- `φ` on the right modules is an isomorphism. -/
def phiRIso : (compTensor (winBim C) (colsB L)).rightModule ≅
    (compTensor (colsB L) C).rightModule where
  hom := phiR C
  inv := psiR D
  hom_inv_id := Hom.ext (psi_phi D)
  inv_hom_id := Hom.ext (phi_psi D)

/-- **`win C ⊗_B U ≅ U ⊗_L C` as `(B, L)`-bimodules**, for `C` with a dual basis. -/
def phiIso : compTensor (winBim C) (colsB L) ≅ compTensor (colsB L) C :=
  isoOfRightIso (Window.dga L) L (phiRIso D) (fun b y ↦ LinearMap.congr_fun (phiR_lat C b) y)

lemma phiIso_hom : (phiIso D).hom = phi C := rfl

/-! ### `win C` is a retract of a finite free module -/

/-- The free module `B^ι`. -/
abbrev freeB : DifferentialGradedModule.{u, u, u} (Window.dga L) :=
  finitePiDGModule (fun _ : D.ι ↦ regularModule (Window.dga L))

lemma cmat_add (β : D.ι) (w w' : (winBim C).rightModule.M) :
    cmat D β (w + w') = cmat D β w + cmat D β w' := by
  apply Subtype.ext; ext i j
  exact map_add (D.c β) _ _

lemma cmat_smulk (β : D.ι) (c : k) (w : (winBim C).rightModule.M) :
    cmat D β (c • w) = c • cmat D β w := by
  apply Subtype.ext; ext i j
  exact map_smul (D.c β) _ _

/-- The coefficient map `win C → B^ι`. -/
def rR : (winBim C).rightModule ⟶ freeB D where
  toFun :=
    { toFun := fun w β ↦ cmat D β w
      map_add' := fun w w' ↦ funext fun β ↦ cmat_add D β w w'
      map_smul' := fun c w ↦ funext fun β ↦ cmat_smulk D β c w }
  map_smul w b := funext fun β ↦ by
    apply Subtype.ext; ext i j
    change D.c β (wm C (MulOpposite.op b • w) i j) = Window.mat (cmat D β w * b) i j
    rw [wm_rsmul, map_sum, Window.mat_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun h _ ↦ D.c_smul β _ _
  map_grading n w hw β i j := D.c_mem β n _ (hw i j)
  map_d := LinearMap.ext fun w ↦ funext fun β ↦ by
    apply Subtype.ext; ext i j
    exact D.c_d β _

/-- The map `B^ι → win C`, `(x_β) ↦ Σ_β b_β x_β`. -/
def iR : freeB D ⟶ (winBim C).rightModule where
  toFun :=
    { toFun := fun x ↦ ∑ β, MulOpposite.op (x β) • dg D β
      map_add' := fun x y ↦ by
        change ∑ β, MulOpposite.op (x β + y β) • dg D β = _
        simp only [MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        change ∑ β, MulOpposite.op (c • x β) • dg D β = _
        simp only [MulOpposite.op_smul, smul_assoc, Finset.smul_sum, RingHom.id_apply] }
  map_smul x b := by
    change ∑ β, MulOpposite.op ((x β) * b) • dg D β = MulOpposite.op b • ∑ β, _
    simp only [MulOpposite.op_mul, mul_smul, Finset.smul_sum]
  map_grading n x hx := by
    refine Submodule.sum_mem _ fun β _ ↦ ?_
    have := (winBim C).rightModule.smul_mem 0 n _ _ (dg_mem D β) (hx β)
    rwa [zero_add] at this
  map_d := LinearMap.ext fun x ↦ by
    change ∑ β, MulOpposite.op ((Window.dga L).d (x β)) • dg D β =
      (winBim C).rightModule.d (∑ β, MulOpposite.op (x β) • dg D β)
    rw [map_sum]
    symm
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [rleib _ (dg_mem D β), dg_d, smul_zero, zero_add, Int.negOnePow_zero, Units.val_one,
      one_smul]

lemma rR_iR : rR D ≫ iR D = 𝟙 _ :=
  Hom.ext (LinearMap.ext fun w ↦ sum_cmat D w)

lemma leftOrthogonal_freeB :
    (acyclic' (Window.dga L)).leftOrthogonal ((toHomotopyCategory _).obj (freeB D)) :=
  ObjectProperty.prop_of_iso _ ((toHomotopyCategory _).mapIso
      (finitePiIsoDirectSum (fun _ : D.ι ↦ regularModule (Window.dga L))).symm)
    (leftOrthogonal_acyclic_directSumObj _
      fun _ ↦ leftOrthogonal_acyclic_toHomotopyCategory_regularModule _)

include D in
/-- **`win C` is K-projective** as a right module over the window. -/
lemma leftOrthogonal_win :
    (acyclic' (Window.dga L)).leftOrthogonal ((toHomotopyCategory _).obj (winBim C).rightModule) := by
  intro Y f hY
  have hret : (toHomotopyCategory (Window.dga L)).map (rR D) ≫
      (toHomotopyCategory (Window.dga L)).map (iR D) = 𝟙 _ := by
    rw [← Functor.map_comp, rR_iR, CategoryTheory.Functor.map_id]
  have h0 := leftOrthogonal_freeB D ((toHomotopyCategory (Window.dga L)).map (iR D) ≫ f) hY
  rw [← Category.id_comp f, ← hret, Category.assoc, h0, Limits.comp_zero]

include D in
/-- **`win C` is finite-dimensional** when the window is. -/
lemma finiteDimensional_win [FiniteDimensional k (Window.dga L).A] :
    FiniteDimensional k (winBim C).rightModule.M := by
  have h1 : FiniteDimensional k (D.ι → (Window.dga L).A) := Module.Finite.pi
  have : FiniteDimensional k (freeB D).M := h1
  refine FiniteDimensional.of_injective (V₂ := (freeB D).M)
    (rR D).toFun fun w w' h ↦ ?_
  have e := fun x ↦ congrArg (fun φ : (winBim C).rightModule ⟶ (winBim C).rightModule ↦ φ.toFun x)
    (rR_iR D)
  have := congrArg (iR D).toFun h
  simpa [show ∀ x, (iR D).toFun ((rR D).toFun x) = x from e] using this

/-! ### `θ` for the window -/

/-- **`G_{win C} ⋙ π ≅ π ⋙ (- ⊗^L_L C)`**, for `C` with a dual basis. -/
def thetaWin : derivedTensorFunctor (winBim C) ⋙ derivedTensorFunctor (colsB L) ≅
    derivedTensorFunctor (colsB L) ⋙ derivedTensorFunctor C :=
  haveI : IsIso (derivedTensorNatTrans (phiIso D).hom) :=
    Part5.isIso_derivedTensorNatTrans_of_quasiIso _ (by
      change QuasiIso ((forgetToCochainComplex L).map (phiRIso D).hom)
      infer_instance)
  Part5.derivedTensorFunctorCompTensorIso_local (winBim C) (colsB L)
      (isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal _ _ (leftOrthogonal_win D)) ≪≫
    asIso (derivedTensorNatTrans (phiIso D).hom) ≪≫
    (Part5.derivedTensorFunctorCompTensorIso_local (colsB L) C
      (isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal _ _ (leftOrthogonal_colsBase L))).symm

end WinCmp

end GorensteinSymmetry.Part4

end
