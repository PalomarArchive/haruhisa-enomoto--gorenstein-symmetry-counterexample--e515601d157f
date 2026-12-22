module

public import GorensteinSymmetry.Part4.WindowAlgebra
public import GorensteinSymmetry.Part23.DiagonalResolution

/-! # Row and column modules over the window

For a dg algebra `L` with window `B = Window.dga L`:

* `rowsMod M` is the right dg `B`-module of row vectors `Fin 3 → M` over a right dg
  `L`-module `M`, with `(z · b)_h = Σ_i z_i · b_{ih}`; `rowsB` adds a compatible left
  action, giving an `(A, B)`-bimodule.
* `colsB L` is the `(B, L)`-bimodule of column vectors `Fin 3 → L`, with the matrix
  action on the left. It represents the localization `π = - ⊗^L_B colsB L`. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule

namespace GorensteinSymmetry.Part4

open Part23

universe u

variable {k : Type u} [Field k] {L : DifferentialGradedAlgebra.{u, u} k}

namespace Window

/-- The matrix of a window element. -/
abbrev mat (b : (dga L).A) : Matrix (Fin 3) (Fin 3) L.A := ((show W L from b) : Matrix (Fin 3) (Fin 3) L.A)

@[simp] lemma mat_one : mat (1 : (dga L).A) = 1 := rfl

@[simp] lemma mat_mul (b b' : (dga L).A) : mat (b * b') = mat b * mat b' := rfl

@[simp] lemma mat_add (b b' : (dga L).A) : mat (b + b') = mat b + mat b' := rfl

@[simp] lemma mat_smul (c : k) (b : (dga L).A) : mat (c • b) = c • mat b := rfl

@[simp] lemma mat_zero : mat (0 : (dga L).A) = 0 := rfl

lemma mat_d (b : (dga L).A) (i j : Fin 3) : mat ((dga L).d b) i j = L.d (mat b i j) := rfl

lemma mat_mem_grading {m : ℤ} {b : (dga L).A} (hb : b ∈ (dga L).grading m) (i j : Fin 3) :
    mat b i j ∈ L.grading m := hb i j

end Window

/-! ### Row vectors -/

section Rows

variable (M : DifferentialGradedModule.{u, u, u} L)

/-- The right action of the window on row vectors. -/
def rowsSMul (b : (Window.dga L).Aᵐᵒᵖ) (z : Fin 3 → M.M) : Fin 3 → M.M :=
  fun h ↦ ∑ i, MulOpposite.op (Window.mat b.unop i h) • z i

lemma rowsSMul_apply (b : (Window.dga L).Aᵐᵒᵖ) (z : Fin 3 → M.M) (h : Fin 3) :
    rowsSMul M b z h = ∑ i, MulOpposite.op (Window.mat b.unop i h) • z i := rfl

/-- Row vectors over `M` as a right module over the window. -/
@[instance_reducible]
def rowsModule : Module (Window.dga L).Aᵐᵒᵖ (Fin 3 → M.M) where
  smul := rowsSMul M
  one_smul z := funext fun h ↦ by
    change ∑ i, MulOpposite.op ((1 : Matrix (Fin 3) (Fin 3) L.A) i h) • z i = z h
    simp only [Matrix.one_apply]
    rw [Finset.sum_eq_single h (fun i _ hi ↦ by simp [hi])
      (fun hh ↦ absurd (Finset.mem_univ h) hh)]
    simp
  mul_smul x y z := funext fun h ↦ by
    change ∑ i, MulOpposite.op ((Window.mat y.unop * Window.mat x.unop) i h) • z i =
      ∑ j, MulOpposite.op (Window.mat x.unop j h) • ∑ i, MulOpposite.op (Window.mat y.unop i j) • z i
    simp only [Matrix.mul_apply, Finset.op_sum, Finset.sum_smul, Finset.smul_sum, smul_smul,
      MulOpposite.op_mul]
    exact Finset.sum_comm
  smul_zero b := funext fun h ↦ by
    change ∑ i, MulOpposite.op (Window.mat b.unop i h) • (0 : M.M) = 0
    simp
  smul_add b z w := funext fun h ↦ by
    change ∑ i, MulOpposite.op (Window.mat b.unop i h) • (z i + w i) =
      ∑ i, MulOpposite.op (Window.mat b.unop i h) • z i +
        ∑ i, MulOpposite.op (Window.mat b.unop i h) • w i
    simp [smul_add, Finset.sum_add_distrib]
  add_smul b b' z := funext fun h ↦ by
    change ∑ i, MulOpposite.op ((Window.mat b.unop + Window.mat b'.unop) i h) • z i =
      ∑ i, MulOpposite.op (Window.mat b.unop i h) • z i +
        ∑ i, MulOpposite.op (Window.mat b'.unop i h) • z i
    simp [add_smul, Finset.sum_add_distrib]
  zero_smul z := funext fun h ↦ by
    change ∑ i, MulOpposite.op ((0 : Matrix (Fin 3) (Fin 3) L.A) i h) • z i = 0
    simp

/-- The untwisted product of three copies of `M`, over `L`. -/
abbrev rowsBase : DifferentialGradedModule.{u, u, u} L :=
  finitePiDGModule (fun _ : Fin 3 ↦ M)

/-- **Row vectors** `Fin 3 → M` as a right dg module over the window. -/
def rowsMod : DifferentialGradedModule.{u, u, u} (Window.dga L) :=
  letI : Module (Window.dga L).Aᵐᵒᵖ (Fin 3 → M.M) := rowsModule M
  { M := Fin 3 → M.M
    rmodule := rowsModule M
    isScalarTower := ⟨fun c b z ↦ funext fun h ↦ by
      change ∑ i, MulOpposite.op (Window.mat (c • b).unop i h) • z i =
        c • ∑ i, MulOpposite.op (Window.mat b.unop i h) • z i
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change MulOpposite.op (c • Window.mat b.unop i h) • z i = _
      rw [MulOpposite.op_smul, smul_assoc]⟩
    grading := (rowsBase M).grading
    decomposition := (rowsBase M).decomposition
    smul_mem := fun n m z b hz hb h ↦ by
      change ∑ i, MulOpposite.op (Window.mat b i h) • z i ∈ M.grading (n + m)
      exact Submodule.sum_mem _ fun i _ ↦ M.smul_mem n m (z i) _ (hz i) (hb i h)
    d := (rowsBase M).d
    d_comp_d := (rowsBase M).d_comp_d
    d_mem := (rowsBase M).d_mem
    leibniz := fun n m z b hz hb ↦ funext fun h ↦ by
      change M.d (∑ i, MulOpposite.op (Window.mat b i h) • z i) =
        ∑ i, MulOpposite.op (Window.mat b i h) • M.d (z i) +
          (n.negOnePow : ℤ) • ∑ i, MulOpposite.op (Window.mat ((Window.dga L).d b) i h) • z i
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [M.leibniz n m (z i) _ (hz i) (hb i h), Window.mat_d] }

lemma rowsMod_smul_apply (b : (Window.dga L).A) (z : (rowsMod M).M) (h : Fin 3) :
    (MulOpposite.op b • z : (rowsMod M).M) h = ∑ i, MulOpposite.op (Window.mat b i h) • z i := rfl

lemma rowsMod_d_apply (z : (rowsMod M).M) (h : Fin 3) : (rowsMod M).d z h = M.d (z h) := rfl

lemma mem_rowsMod_grading {n : ℤ} {z : (rowsMod M).M} :
    z ∈ (rowsMod M).grading n ↔ ∀ i, z i ∈ M.grading n := Iff.rfl

end Rows

/-! ### Column vectors -/

section Cols

variable (L)

/-- The underlying right `L`-module of the column bimodule: `L ⊕ L ⊕ L`. -/
abbrev colsBase : DifferentialGradedModule.{u, u, u} L :=
  finitePiDGModule (fun _ : Fin 3 ↦ regularModule L)

variable {L}

/-- The left action of the window on columns: matrix times column. -/
def colsSMul (b : (Window.dga L).A) (u : Fin 3 → L.A) : Fin 3 → L.A :=
  fun i ↦ ∑ j, Window.mat b i j * u j

/-- Columns as a left module over the window. -/
@[instance_reducible]
def colsModule : Module (Window.dga L).A (Fin 3 → L.A) where
  smul := colsSMul
  one_smul u := funext fun i ↦ by
    change ∑ j, (1 : Matrix (Fin 3) (Fin 3) L.A) i j * u j = u i
    simp [Matrix.one_apply]
  mul_smul x y u := funext fun i ↦ by
    change ∑ j, (Window.mat x * Window.mat y) i j * u j =
      ∑ l, Window.mat x i l * ∑ j, Window.mat y l j * u j
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  smul_zero b := funext fun i ↦ by
    change ∑ j, Window.mat b i j * (0 : L.A) = 0
    simp
  smul_add b u w := funext fun i ↦ by
    change ∑ j, Window.mat b i j * (u j + w j) =
      ∑ j, Window.mat b i j * u j + ∑ j, Window.mat b i j * w j
    simp [mul_add, Finset.sum_add_distrib]
  add_smul b b' u := funext fun i ↦ by
    change ∑ j, (Window.mat b + Window.mat b') i j * u j =
      ∑ j, Window.mat b i j * u j + ∑ j, Window.mat b' i j * u j
    simp [add_mul, Finset.sum_add_distrib]
  zero_smul u := funext fun i ↦ by
    change ∑ j, (0 : Matrix (Fin 3) (Fin 3) L.A) i j * u j = 0
    simp

lemma colsSMul_apply (b : (Window.dga L).A) (u : Fin 3 → L.A) (i : Fin 3) :
    @SMul.smul _ _ (colsModule (L := L)).toSMul b u i = ∑ j, Window.mat b i j * u j := rfl

variable (L)

/-- **The column bimodule** `U = L³`, a `(B, L)`-bimodule over the window `B`. -/
def colsB : DifferentialGraded.Bimodule (Window.dga L) L :=
  mkBimoduleOfLeftModule (colsBase L) colsModule
    (@IsScalarTower.mk k (Window.dga L).A (Fin 3 → L.A) _ colsModule.toSMul _ fun c b u ↦
      funext fun i ↦ by
      change ∑ j, Window.mat (c • b) i j * u j = c • ∑ j, Window.mat b i j * u j
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (c • Window.mat b) i j * u j = _
      rw [Matrix.smul_apply, smul_mul_assoc])
    (fun m n b u hb hu i ↦ by
      change ∑ j, Window.mat b i j * u j ∈ L.grading (m + n)
      exact Submodule.sum_mem _ fun j _ ↦ SetLike.mul_mem_graded (hb i j) (hu j))
    (fun m n b u hb hu ↦ funext fun i ↦ by
      change L.d (∑ j, Window.mat b i j * u j) =
        ∑ j, Window.mat ((Window.dga L).d b) i j * u j +
          (m.negOnePow : ℤ) • ∑ j, Window.mat b i j * L.d (u j)
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [L.leibniz m n _ _ (hb i j) (hu j), Window.mat_d])
    (fun b u c ↦ funext fun i ↦ by
      change ∑ j, Window.mat b i j * (u j * c) = (∑ j, Window.mat b i j * u j) * c
      simp only [Finset.sum_mul, mul_assoc])

end Cols

end GorensteinSymmetry.Part4
