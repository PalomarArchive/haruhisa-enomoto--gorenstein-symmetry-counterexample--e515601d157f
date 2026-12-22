module

public import GorensteinSymmetry.Part4.LeftFree

/-! # The window of a bimodule

For a dg `(L, L)`-bimodule `M`, the window `win M` is the dg `(B, B)`-bimodule of `3 × 3`
matrices over `M` whose `(i, j)` entry has all homogeneous components in degrees at least
`i - j`; here `B` is the window of `L`. For `M = L` it is `B`. -/

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
open scoped TensorProduct

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part4

open Part23

universe u

variable {k : Type u} [Field k] {L : DifferentialGradedAlgebra.{u, u} k}

namespace WinBim

variable (M : DifferentialGradedModule.{u, u, u} L)

/-- The elements of `M` all of whose homogeneous components have degree at least `-h`. -/
def sub (h : ℤ) : Submodule k M.M := ⨆ n : {n : ℤ // -h ≤ n}, M.grading n

variable {M}

lemma mem_sub_of_mem {h n : ℤ} (hn : -h ≤ n) {x : M.M} (hx : x ∈ M.grading n) : x ∈ sub M h :=
  Submodule.mem_iSup_of_mem (⟨n, hn⟩ : {n : ℤ // -h ≤ n}) hx

lemma sub_mono {h h' : ℤ} (hh : h ≤ h') : sub M h ≤ sub M h' :=
  iSup_le fun n ↦ fun _ hx ↦ mem_sub_of_mem (by have := n.2; omega) hx

lemma smul_mem_sub {h h' : ℤ} {x : M.M} {a : L.A} (hx : x ∈ sub M h)
    (ha : a ∈ windowSub L h') : MulOpposite.op a • x ∈ sub M (h + h') := by
  induction hx using Submodule.iSup_induction' with
  | mem n x hx =>
    induction ha using Submodule.iSup_induction' with
    | mem m a ha =>
      exact mem_sub_of_mem (by have := n.2; have := m.2; omega) (M.smul_mem n m x a hx ha)
    | zero => rw [MulOpposite.op_zero, zero_smul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [MulOpposite.op_add, add_smul]; exact Submodule.add_mem _ ha hb
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy

lemma d_mem_sub {h : ℤ} {x : M.M} (hx : x ∈ sub M h) : M.d x ∈ sub M h := by
  induction hx using Submodule.iSup_induction' with
  | mem n x hx => exact mem_sub_of_mem (by have := n.2; omega) (M.d_mem _ _ hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

lemma latN_mem_sub {C : Bimodule L L} {h h' : ℤ} {x : C.rightModule.M} {a : L.A}
    (ha : a ∈ windowSub L h) (hx : x ∈ sub C.rightModule h') :
    latN C a x ∈ sub C.rightModule (h + h') := by
  induction hx using Submodule.iSup_induction' with
  | mem n x hx =>
    induction ha using Submodule.iSup_induction' with
    | mem m a ha =>
      refine mem_sub_of_mem (n := n + m) (by have := n.2; have := m.2; omega) ?_
      exact leftActionTotal_apply_mem L L C.rightModule C.leftAction.val ⟨a, ha⟩ ⟨x, hx⟩
    | zero =>
      rw [show latN C 0 = 0 from map_zero _, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [show latN C (a + b) = latN C a + latN C b from map_add _ _ _, LinearMap.add_apply]
      exact Submodule.add_mem _ ha hb
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

variable (M)

/-- Matrices over `M` in the window. -/
def carrier : Submodule k (Matrix (Fin 3) (Fin 3) M.M) where
  carrier := {x | ∀ i j : Fin 3, x i j ∈ sub M ((j : ℤ) - i)}
  add_mem' hx hy i j := Submodule.add_mem _ (hx i j) (hy i j)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c _ hx i j := Submodule.smul_mem _ c (hx i j)

/-- The underlying type of the window of `M`. -/
abbrev Wm := carrier M

/-- The matrix of an element. -/
abbrev mt (x : Wm M) : Matrix (Fin 3) (Fin 3) M.M := (x : Matrix (Fin 3) (Fin 3) M.M)

/-- The degree-`n` part: all entries of degree `n`. -/
def grading (n : ℤ) : Submodule k (Wm M) where
  carrier := {x | ∀ i j : Fin 3, mt M x i j ∈ M.grading n}
  add_mem' hx hy i j := Submodule.add_mem _ (hx i j) (hy i j)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c _ hx i j := Submodule.smul_mem _ c (hx i j)

/-- A single-entry element. -/
def single (i j : Fin 3) {x : M.M} (hx : x ∈ sub M ((j : ℤ) - i)) : Wm M :=
  ⟨Matrix.single i j x, fun i' j' ↦ by
    rw [Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact hx
    · exact Submodule.zero_mem _⟩

lemma single_mem_iSup (i j : Fin 3) {x : M.M} (hx : x ∈ sub M ((j : ℤ) - i)) :
    single M i j hx ∈ ⨆ n, grading M n := by
  induction hx using Submodule.iSup_induction' with
  | mem n a ha' =>
    refine Submodule.mem_iSup_of_mem (n : ℤ) fun i' j' ↦ ?_
    change Matrix.single i j a i' j' ∈ _
    rw [Matrix.single_apply]
    split_ifs
    · exact ha'
    · exact Submodule.zero_mem _
  | zero =>
    convert Submodule.zero_mem _
    apply Subtype.ext
    exact Matrix.single_zero i j
  | add a b ha hb iha ihb =>
    convert Submodule.add_mem _ iha ihb
    apply Subtype.ext
    exact Matrix.single_add i j a b

lemma iSup_grading : ⨆ n, grading M n = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : x = ∑ i, ∑ j, single M i j (x.2 i j) := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, single]
    exact Matrix.matrix_eq_sum_single _
  rw [hx]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ single_mem_iSup M i j _

/-- The entry map. -/
def entry (i j : Fin 3) : Wm M →ₗ[k] M.M where
  toFun x := mt M x i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma iSupIndep_grading : iSupIndep (grading M) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro x hx hx'
  apply Subtype.ext
  ext i j
  exact Grading.map_eq_zero (grading M) M.grading
    (DirectSum.Decomposition.isInternal M.grading).submodule_iSupIndep
    (entry M i j) (fun _ _ h ↦ h i j) n x hx hx'

/-- The decomposition by degree. -/
@[instance_reducible]
def decomposition : DirectSum.Decomposition (grading M) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_grading M) (iSup_grading M)).chooseDecomposition

/-- The differential, entrywise. -/
def d : Wm M →ₗ[k] Wm M where
  toFun x := ⟨(mt M x).map M.d, fun i j ↦ d_mem_sub (x.2 i j)⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    exact map_add M.d _ _
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    exact map_smul M.d c _

lemma d_apply (x : Wm M) (i j : Fin 3) : mt M (d M x) i j = M.d (mt M x i j) := rfl

/-- The right action of the window: matrix product. -/
def rsmul (b : (Window.dga L).A) (x : Wm M) : Wm M :=
  ⟨fun i j ↦ ∑ h, MulOpposite.op (Window.mat b h j) • mt M x i h, fun i j ↦ by
    refine Submodule.sum_mem _ fun h _ ↦ ?_
    have := smul_mem_sub (x.2 i h) ((show Window.W L from b).2 h j)
    simpa using this⟩

lemma rsmul_apply (b : (Window.dga L).A) (x : Wm M) (i j : Fin 3) :
    mt M (rsmul M b x) i j = ∑ h, MulOpposite.op (Window.mat b h j) • mt M x i h := rfl

/-- The right module structure. -/
@[instance_reducible]
def rmodule : Module (Window.dga L).Aᵐᵒᵖ (Wm M) where
  smul b x := rsmul M b.unop x
  one_smul x := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, MulOpposite.op ((1 : Matrix (Fin 3) (Fin 3) L.A) h j) • mt M x i h = mt M x i j
    simp only [Matrix.one_apply]
    rw [Finset.sum_eq_single j (fun h _ hh ↦ by simp [hh])
      (fun hh ↦ absurd (Finset.mem_univ j) hh)]
    simp
  mul_smul x y z := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, MulOpposite.op ((Window.mat y.unop * Window.mat x.unop) h j) • mt M z i h =
      ∑ l, MulOpposite.op (Window.mat x.unop l j) •
        ∑ h, MulOpposite.op (Window.mat y.unop h l) • mt M z i h
    simp only [Matrix.mul_apply, Finset.op_sum, Finset.sum_smul, Finset.smul_sum, smul_smul,
      MulOpposite.op_mul]
    exact Finset.sum_comm
  smul_zero b := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, MulOpposite.op (Window.mat b.unop h j) • (0 : M.M) = 0
    simp
  smul_add b x y := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, MulOpposite.op (Window.mat b.unop h j) • (mt M x i h + mt M y i h) =
      ∑ h, MulOpposite.op (Window.mat b.unop h j) • mt M x i h +
        ∑ h, MulOpposite.op (Window.mat b.unop h j) • mt M y i h
    simp [smul_add, Finset.sum_add_distrib]
  add_smul b b' x := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, MulOpposite.op ((Window.mat b.unop + Window.mat b'.unop) h j) • mt M x i h =
      ∑ h, MulOpposite.op (Window.mat b.unop h j) • mt M x i h +
        ∑ h, MulOpposite.op (Window.mat b'.unop h j) • mt M x i h
    simp [add_smul, Finset.sum_add_distrib]
  zero_smul x := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, MulOpposite.op ((0 : Matrix (Fin 3) (Fin 3) L.A) h j) • mt M x i h = 0
    simp

/-- **The window of `M` as a right dg module over the window.** -/
def rmod : DifferentialGradedModule.{u, u, u} (Window.dga L) :=
  letI : Module (Window.dga L).Aᵐᵒᵖ (Wm M) := rmodule M
  { M := Wm M
    rmodule := rmodule M
    isScalarTower := ⟨fun c b x ↦ Subtype.ext <| funext fun i ↦ funext fun j ↦ by
      change ∑ h, MulOpposite.op (Window.mat (c • b).unop h j) • mt M x i h =
        c • ∑ h, MulOpposite.op (Window.mat b.unop h j) • mt M x i h
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      change MulOpposite.op (c • Window.mat b.unop h j) • mt M x i h = _
      rw [MulOpposite.op_smul, smul_assoc]⟩
    grading := grading M
    decomposition := decomposition M
    smul_mem := fun n m x b hx hb i j ↦ by
      change ∑ h, MulOpposite.op (Window.mat b h j) • mt M x i h ∈ M.grading (n + m)
      exact Submodule.sum_mem _ fun h _ ↦ M.smul_mem n m _ _ (hx i h) (hb h j)
    d := d M
    d_comp_d := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      ext i j
      change M.d (M.d _) = 0
      exact congrArg (fun f ↦ f (mt M x i j)) M.d_comp_d
    d_mem := fun n x hx i j ↦ M.d_mem n _ (hx i j)
    leibniz := fun n m x b hx hb ↦ Subtype.ext <| funext fun i ↦ funext fun j ↦ by
      change M.d (∑ h, MulOpposite.op (Window.mat b h j) • mt M x i h) =
        ∑ h, MulOpposite.op (Window.mat b h j) • M.d (mt M x i h) +
          (n.negOnePow : ℤ) • ∑ h, MulOpposite.op (Window.mat ((Window.dga L).d b) h j) •
            mt M x i h
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [M.leibniz n m _ _ (hx i h) (hb h j), Window.mat_d] }

lemma rmod_smul_apply (b : (Window.dga L).A) (x : (rmod M).M) (i j : Fin 3) :
    mt M (MulOpposite.op b • x : (rmod M).M) i j =
      ∑ h, MulOpposite.op (Window.mat b h j) • mt M x i h := rfl

lemma rmod_d_apply (x : (rmod M).M) (i j : Fin 3) : mt M ((rmod M).d x) i j = M.d (mt M x i j) :=
  rfl

lemma mem_rmod_grading {n : ℤ} {x : (rmod M).M} :
    x ∈ (rmod M).grading n ↔ ∀ i j, mt M x i j ∈ M.grading n := Iff.rfl

/-! ### The left action -/

variable (C : Bimodule L L)

/-- The left action of the window: matrix product, with `L` acting on the left of `C`. -/
def lsmul (b : (Window.dga L).A) (x : Wm C.rightModule) : Wm C.rightModule :=
  ⟨fun i j ↦ ∑ h, latN C (Window.mat b i h) (mt C.rightModule x h j), fun i j ↦ by
    refine Submodule.sum_mem _ fun h _ ↦ ?_
    have := latN_mem_sub ((show Window.W L from b).2 i h) (x.2 h j)
    simpa using this⟩

lemma lsmul_apply (b : (Window.dga L).A) (x : Wm C.rightModule) (i j : Fin 3) :
    mt C.rightModule (lsmul C b x) i j =
      ∑ h, latN C (Window.mat b i h) (mt C.rightModule x h j) := rfl

lemma latN_one' (x : C.rightModule.M) : latN C 1 x = x :=
  congrArg (fun f ↦ f x) (map_one (leftActionAlgHom L L C.rightModule C.leftAction.val))

lemma latN_mul' (a a' : L.A) (x : C.rightModule.M) :
    latN C (a * a') x = latN C a (latN C a' x) :=
  congrArg (fun f ↦ f x) (map_mul (leftActionAlgHom L L C.rightModule C.leftAction.val) a a')

lemma latN_add' (a a' : L.A) (x : C.rightModule.M) :
    latN C (a + a') x = latN C a x + latN C a' x := by
  rw [show latN C (a + a') = latN C a + latN C a' from map_add _ _ _, LinearMap.add_apply]

lemma latN_zero' (x : C.rightModule.M) : latN C 0 x = 0 := by
  rw [show latN C 0 = 0 from map_zero _, LinearMap.zero_apply]

lemma latN_sum' (s : Finset (Fin 3)) (f : Fin 3 → L.A) (w : C.rightModule.M) :
    latN C (∑ l ∈ s, f l) w = ∑ l ∈ s, latN C (f l) w := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, latN_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, latN_add', ih]

/-- The left module structure. -/
@[instance_reducible]
def lmodule : Module (Window.dga L).A (Wm C.rightModule) where
  smul := lsmul C
  one_smul x := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, latN C ((1 : Matrix (Fin 3) (Fin 3) L.A) i h) (mt C.rightModule x h j) = _
    rw [Finset.sum_eq_single i (fun h _ hh ↦ by
      rw [Matrix.one_apply_ne (Ne.symm hh), latN_zero'])
      (fun hh ↦ absurd (Finset.mem_univ i) hh), Matrix.one_apply_eq, latN_one']
  mul_smul x y z := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, latN C ((Window.mat x * Window.mat y) i h) (mt C.rightModule z h j) =
      ∑ l, latN C (Window.mat x i l) (∑ h, latN C (Window.mat y l h) (mt C.rightModule z h j))
    simp_rw [Matrix.mul_apply, latN_sum' C, latN_mul' C, map_sum]
    exact Finset.sum_comm
  smul_zero b := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, latN C (Window.mat b i h) (0 : C.rightModule.M) = 0
    simp
  smul_add b x y := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, latN C (Window.mat b i h) (mt C.rightModule x h j + mt C.rightModule y h j) =
      ∑ h, latN C (Window.mat b i h) (mt C.rightModule x h j) +
        ∑ h, latN C (Window.mat b i h) (mt C.rightModule y h j)
    simp [map_add, Finset.sum_add_distrib]
  add_smul b b' x := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, latN C ((Window.mat b + Window.mat b') i h) (mt C.rightModule x h j) =
      ∑ h, latN C (Window.mat b i h) (mt C.rightModule x h j) +
        ∑ h, latN C (Window.mat b' i h) (mt C.rightModule x h j)
    simp only [Matrix.add_apply, latN_add', Finset.sum_add_distrib]
  zero_smul x := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    change ∑ h, latN C ((0 : Matrix (Fin 3) (Fin 3) L.A) i h) (mt C.rightModule x h j) = 0
    simp only [Matrix.zero_apply, latN_zero', Finset.sum_const_zero]

end WinBim

open WinBim in
/-- **The window `win C` of a dg `(L, L)`-bimodule**, a dg bimodule over the window `B`. -/
def winBim (C : Bimodule L L) : Bimodule (Window.dga L) (Window.dga L) :=
  mkBimoduleOfLeftModule (rmod C.rightModule) (lmodule C)
    (@IsScalarTower.mk k (Window.dga L).A (Wm C.rightModule) _ (lmodule C).toSMul _
      fun c b x ↦ Subtype.ext <| funext fun i ↦ funext fun j ↦ by
        change ∑ h, latN C (Window.mat (c • b) i h) (mt C.rightModule x h j) =
          c • ∑ h, latN C (Window.mat b i h) (mt C.rightModule x h j)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        change latN C (c • Window.mat b i h) _ = _
        rw [show latN C (c • Window.mat b i h) = c • latN C (Window.mat b i h) from
          map_smul _ _ _, LinearMap.smul_apply])
    (fun m n b x hb hx i j ↦ by
      change ∑ h, latN C (Window.mat b i h) (mt C.rightModule x h j) ∈
        C.rightModule.grading (m + n)
      refine Submodule.sum_mem _ fun h _ ↦ ?_
      rw [add_comm]
      exact leftActionTotal_apply_mem L L C.rightModule C.leftAction.val ⟨_, hb i h⟩
        ⟨_, hx h j⟩)
    (fun m n b x hb hx ↦ Subtype.ext <| funext fun i ↦ funext fun j ↦ by
      change C.rightModule.d (∑ h, latN C (Window.mat b i h) (mt C.rightModule x h j)) =
        ∑ h, latN C (Window.mat ((Window.dga L).d b) i h) (mt C.rightModule x h j) +
          (m.negOnePow : ℤ) • ∑ h, latN C (Window.mat b i h)
            (C.rightModule.d (mt C.rightModule x h j))
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Window.mat_d]
      exact leftActionTotal_leibniz L L C.rightModule C.leftAction.val ⟨_, hb i h⟩ _)
    (fun b x c ↦ Subtype.ext <| funext fun i ↦ funext fun j ↦ by
      change ∑ h, latN C (Window.mat b i h)
          (∑ l, MulOpposite.op (Window.mat c l j) • mt C.rightModule x h l) =
        ∑ l, MulOpposite.op (Window.mat c l j) •
          ∑ h, latN C (Window.mat b i h) (mt C.rightModule x h l)
      simp only [map_sum, latN_op_smul, Finset.smul_sum]
      exact Finset.sum_comm)

lemma winBim_rightModule (C : Bimodule L L) : (winBim C).rightModule = WinBim.rmod C.rightModule :=
  rfl

lemma latN_winBim (C : Bimodule L L) (b : (Window.dga L).A) (x : (winBim C).rightModule.M)
    (i j : Fin 3) : WinBim.mt C.rightModule (latN (winBim C) b x) i j =
      ∑ h, latN C (Window.mat b i h) (WinBim.mt C.rightModule x h j) := by
  let _ := WinBim.lmodule C
  unfold winBim latN
  erw [leftActionTotal_mk]
  rfl

end GorensteinSymmetry.Part4

end
