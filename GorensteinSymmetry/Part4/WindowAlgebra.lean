module

public import GorensteinSymmetry.DG.Grading
public import GorensteinSymmetry.Part4.DirectedProper

/-! # The three-layer window of a dg algebra

For a dg algebra `L`, the window is the dg algebra of `3 × 3` matrices over `L` whose
`(i, j)` entry has all homogeneous components in degrees at least `i - j`. When `L` is
connective the entries below the diagonal vanish, the diagonal entries have degree zero,
and the window is finite-dimensional when the graded pieces of `L` are. -/

@[expose] public noncomputable section

open CategoryTheory

namespace GorensteinSymmetry.Part4

universe u

variable {k : Type u} [Field k] (L : DifferentialGradedAlgebra.{u, u} k)

/-! ### Weight truncations -/

/-- The elements of `L` all of whose homogeneous components have degree at least `-h`. -/
def windowSub (h : ℤ) : Submodule k L.A := ⨆ n : {n : ℤ // -h ≤ n}, L.grading n

variable {L}

lemma mem_windowSub_of_mem {h n : ℤ} (hn : -h ≤ n) {a : L.A} (ha : a ∈ L.grading n) :
    a ∈ windowSub L h :=
  Submodule.mem_iSup_of_mem (⟨n, hn⟩ : {n : ℤ // -h ≤ n}) ha

lemma windowSub_mono {h h' : ℤ} (hh : h ≤ h') : windowSub L h ≤ windowSub L h' :=
  iSup_le fun n ↦ fun _ ha ↦ mem_windowSub_of_mem (by have := n.2; omega) ha

lemma mul_mem_windowSub {h h' : ℤ} {a b : L.A} (ha : a ∈ windowSub L h)
    (hb : b ∈ windowSub L h') : a * b ∈ windowSub L (h + h') := by
  induction ha using Submodule.iSup_induction' with
  | mem n a ha =>
    induction hb using Submodule.iSup_induction' with
    | mem m b hb =>
      exact mem_windowSub_of_mem (by have := n.2; have := m.2; omega)
        (SetLike.mul_mem_graded ha hb)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy

lemma d_mem_windowSub {h : ℤ} {a : L.A} (ha : a ∈ windowSub L h) : L.d a ∈ windowSub L h := by
  induction ha using Submodule.iSup_induction' with
  | mem n a ha => exact mem_windowSub_of_mem (by have := n.2; omega) (L.d_mem _ _ ha)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

lemma proj_mem_windowSub {h : ℤ} (m : ℤ) {a : L.A} (ha : a ∈ windowSub L h) :
    GradedAlgebra.proj L.grading m a ∈ windowSub L h := by
  induction ha using Submodule.iSup_induction' with
  | mem n a ha =>
    rw [GradedAlgebra.proj_apply]
    by_cases hmn : m = n
    · subst hmn
      rw [DirectSum.decompose_of_mem_same _ ha]
      exact mem_windowSub_of_mem n.2 ha
    · rw [DirectSum.decompose_of_mem_ne _ ha (Ne.symm hmn)]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

lemma proj_eq_zero_of_mem_windowSub {h m : ℤ} (hm : m < -h) {a : L.A} (ha : a ∈ windowSub L h) :
    GradedAlgebra.proj L.grading m a = 0 := by
  induction ha using Submodule.iSup_induction' with
  | mem n a ha =>
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _ ha
      (by have := n.2; omega)]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]

lemma one_mem_windowSub : (1 : L.A) ∈ windowSub L 0 :=
  mem_windowSub_of_mem (h := 0) (n := 0) (by simp) (SetLike.GradedOne.one_mem (A := L.grading))

lemma windowSub_eq_bot_of_neg (hL : ∀ n : ℤ, 0 < n → L.grading n = ⊥) {h : ℤ} (hh : h < 0) :
    windowSub L h = ⊥ :=
  iSup_eq_bot.mpr fun n ↦ hL n (by have := n.2; omega)

lemma windowSub_zero_le (hL : ∀ n : ℤ, 0 < n → L.grading n = ⊥) :
    windowSub L 0 ≤ L.grading 0 := by
  refine iSup_le fun n ↦ ?_
  by_cases hn : (n : ℤ) = 0
  · rw [hn]
  · rw [hL n (by have := n.2; omega)]
    exact bot_le

/-! ### The window subalgebra -/

variable (L)

/-- Three-by-three matrices whose `(i, j)` entry lies in the weight-`j - i` truncation. -/
def windowSubalgebra : Subalgebra k (Matrix (Fin 3) (Fin 3) L.A) where
  carrier := {x | ∀ i j : Fin 3, x i j ∈ windowSub L ((j : ℤ) - i)}
  mul_mem' {x y} hx hy i j := by
    rw [Matrix.mul_apply]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    have := mul_mem_windowSub (hx i l) (hy l j)
    simpa using this
  add_mem' hx hy i j := Submodule.add_mem _ (hx i j) (hy i j)
  algebraMap_mem' c i j := by
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs with hij
    · subst hij
      rw [Algebra.algebraMap_eq_smul_one]
      simpa using Submodule.smul_mem _ c one_mem_windowSub
    · exact Submodule.zero_mem _

variable {L}

lemma mem_windowSubalgebra {x : Matrix (Fin 3) (Fin 3) L.A} :
    x ∈ windowSubalgebra L ↔ ∀ i j : Fin 3, x i j ∈ windowSub L ((j : ℤ) - i) := Iff.rfl

/-! ### The window dg algebra -/

namespace Window

variable (L)

/-- The underlying type of the window. -/
abbrev W := windowSubalgebra L

/-- The degree-`n` part of the window: matrices with all entries of degree `n`. -/
def grading (n : ℤ) : Submodule k (W L) where
  carrier := {x | ∀ i j : Fin 3, (x : Matrix (Fin 3) (Fin 3) L.A) i j ∈ L.grading n}
  add_mem' hx hy i j := Submodule.add_mem _ (hx i j) (hy i j)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c _ hx i j := Submodule.smul_mem _ c (hx i j)

variable {L}

lemma mem_grading {n : ℤ} {x : W L} :
    x ∈ grading L n ↔ ∀ i j : Fin 3, (x : Matrix (Fin 3) (Fin 3) L.A) i j ∈ L.grading n := Iff.rfl

lemma one_mem_grading : (1 : W L) ∈ grading L 0 := by
  intro i j
  change (1 : Matrix (Fin 3) (Fin 3) L.A) i j ∈ _
  rw [Matrix.one_apply]
  split_ifs
  · exact SetLike.GradedOne.one_mem
  · exact Submodule.zero_mem _

lemma mul_mem_grading {n m : ℤ} {x y : W L} (hx : x ∈ grading L n) (hy : y ∈ grading L m) :
    x * y ∈ grading L (n + m) := by
  intro i j
  change ((x : Matrix (Fin 3) (Fin 3) L.A) * y) i j ∈ _
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun l _ ↦ SetLike.mul_mem_graded (hx i l) (hy l j)

/-- A single-entry matrix of the window. -/
def singleW (i j : Fin 3) {a : L.A} (ha : a ∈ windowSub L ((j : ℤ) - i)) : W L :=
  ⟨Matrix.single i j a, fun i' j' ↦ by
    rw [Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact ha
    · exact Submodule.zero_mem _⟩

lemma singleW_mem_iSup (i j : Fin 3) {a : L.A} (ha : a ∈ windowSub L ((j : ℤ) - i)) :
    singleW i j ha ∈ ⨆ n, grading L n := by
  induction ha using Submodule.iSup_induction' with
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

lemma iSup_grading : ⨆ n, grading L n = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : x = ∑ i, ∑ j, singleW i j (x.2 i j) := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, singleW]
    exact Matrix.matrix_eq_sum_single _
  rw [hx]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ singleW_mem_iSup i j _

/-- The entry map of the window. -/
def entry (i j : Fin 3) : W L →ₗ[k] L.A where
  toFun x := (x : Matrix (Fin 3) (Fin 3) L.A) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma iSupIndep_grading : iSupIndep (grading L) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro x hx hx'
  apply Subtype.ext
  ext i j
  exact Grading.map_eq_zero (grading L) L.grading
    (DirectSum.Decomposition.isInternal L.grading).submodule_iSupIndep
    (entry i j) (fun _ _ h ↦ h i j) n x hx hx'

instance gradedAlgebra : GradedAlgebra (grading L) where
  one_mem := one_mem_grading
  mul_mem _ _ _ _ hx hy := mul_mem_grading hx hy
  toDecomposition := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    iSupIndep_grading iSup_grading).chooseDecomposition

/-- The differential of the window, entrywise. -/
def d : W L →ₗ[k] W L where
  toFun x := ⟨(x : Matrix (Fin 3) (Fin 3) L.A).map L.d, fun i j ↦ d_mem_windowSub (x.2 i j)⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    exact map_add L.d _ _
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    exact map_smul L.d c _

lemma d_apply (x : W L) (i j : Fin 3) :
    ((d x : W L) : Matrix (Fin 3) (Fin 3) L.A) i j = L.d ((x : Matrix (Fin 3) (Fin 3) L.A) i j) :=
  rfl

variable (L)

/-- **The window dg algebra.** -/
def dga : DifferentialGradedAlgebra.{u, u} k where
  A := W L
  grading := grading L
  d := d
  d_comp_d := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext i j
    change L.d (L.d _) = 0
    exact congrArg (fun f ↦ f ((x : Matrix (Fin 3) (Fin 3) L.A) i j)) L.d_comp_d
  d_mem n x hx i j := L.d_mem n _ (hx i j)
  leibniz n m x y hx hy := by
    apply Subtype.ext
    ext i j
    change L.d (((x : Matrix (Fin 3) (Fin 3) L.A) * y) i j) =
      (((d x : W L) : Matrix (Fin 3) (Fin 3) L.A) * (y : Matrix (Fin 3) (Fin 3) L.A) +
        (n.negOnePow : ℤ) • ((x : Matrix (Fin 3) (Fin 3) L.A) * ((d y : W L) :
          Matrix (Fin 3) (Fin 3) L.A))) i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.mul_apply, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [L.leibniz n m _ _ (hx i l) (hy l j), d_apply, d_apply]

end Window

/-! ### Vertex data and directedness of the window -/

/-- Vertex idempotents of a connective, degreewise finite dg algebra whose degree-zero part
is directed. -/
structure VertexData (L : DifferentialGradedAlgebra.{u, u} k) where
  V : Type
  [fintype : Fintype V]
  [decEq : DecidableEq V]
  ord : V → ℕ
  e : V → L.A
  e_mem : ∀ v, e v ∈ L.grading 0
  d_e : ∀ v, L.d (e v) = 0
  e_mul_self : ∀ v, e v * e v = e v
  e_mul_ne : ∀ v w, v ≠ w → e v * e w = 0
  sum_e : ∑ v, e v = 1
  e_ne_zero : ∀ v, e v ≠ 0
  corner0 : ∀ v w (x : L.A), x ∈ L.grading 0 → e v * x * e w ≠ 0 → v = w ∨ ord v < ord w
  diag0 : ∀ v (x : L.A), x ∈ L.grading 0 → ∃ c : k, e v * x * e v = c • e v
  connective : ∀ n : ℤ, 0 < n → L.grading n = ⊥
  findim : ∀ n : ℤ, FiniteDimensional k (L.grading n)

attribute [instance] VertexData.fintype VertexData.decEq

namespace VertexData

variable (T : VertexData L)
include T

lemma windowSub_le_finite (h : ℤ) :
    windowSub L h ≤ ⨆ n : Finset.Icc (-h) 0, L.grading n := by
  refine iSup_le fun n ↦ ?_
  by_cases hn : (n : ℤ) ≤ 0
  · exact le_iSup (fun n : Finset.Icc (-h) 0 ↦ L.grading n)
      ⟨n, Finset.mem_Icc.mpr ⟨n.2, hn⟩⟩
  · rw [T.connective n (by omega)]
    exact bot_le

lemma finiteDimensional_windowSub (h : ℤ) : FiniteDimensional k (windowSub L h) := by
  have := T.findim
  have : FiniteDimensional k ((⨆ n : Finset.Icc (-h) (0 : ℤ), L.grading n : Submodule k L.A)) :=
    Submodule.finiteDimensional_iSup _
  exact Submodule.finiteDimensional_of_le (T.windowSub_le_finite h)

lemma finiteDimensional_window : FiniteDimensional k (Window.W L) := by
  have := T.finiteDimensional_windowSub 2
  let φ : Window.W L →ₗ[k] (Fin 3 → Fin 3 → windowSub L 2) :=
    { toFun := fun x i j ↦ ⟨(x : Matrix (Fin 3) (Fin 3) L.A) i j,
        windowSub_mono (by omega) (x.2 i j)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective φ fun x y hxy ↦ ?_
  apply Subtype.ext
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun hxy i) j)

/-- The vertex idempotents of the window. -/
def we (p : Fin 3 × T.V) : Window.W L :=
  Window.singleW p.1 p.1 (a := T.e p.2) (by
    rw [sub_self]; exact mem_windowSub_of_mem le_rfl (by simpa using T.e_mem p.2))

lemma we_val (p : Fin 3 × T.V) :
    (T.we p : Matrix (Fin 3) (Fin 3) L.A) = Matrix.single p.1 p.1 (T.e p.2) := rfl

/-- The rank of a window vertex: layer first, then the order of `L`. -/
def wrank (p : Fin 3 × T.V) : ℕ :=
  (p.1 : ℕ) * ((Finset.univ : Finset T.V).sup T.ord + 1) + T.ord p.2

lemma ord_le_sup (v : T.V) : T.ord v ≤ (Finset.univ : Finset T.V).sup T.ord :=
  Finset.le_sup (f := T.ord) (Finset.mem_univ v)

lemma entry_eq_zero_of_lt (x : Window.W L) {a b : Fin 3} (hab : b < a) :
    (x : Matrix (Fin 3) (Fin 3) L.A) a b = 0 := by
  have := x.2 a b
  rw [windowSub_eq_bot_of_neg T.connective (by have : (b : ℕ) < a := hab; omega)] at this
  exact this

lemma entry_mem_zero (x : Window.W L) (a : Fin 3) :
    (x : Matrix (Fin 3) (Fin 3) L.A) a a ∈ L.grading 0 := by
  have := x.2 a a
  rw [sub_self] at this
  exact windowSub_zero_le T.connective this

/-- **The window of a dg algebra with vertex data is a finite directed dg algebra.** -/
def windowDirected : DirectedStructure (Window.dga L) where
  ι := Fin 3 × T.V
  rank := T.wrank
  e := T.we
  e_mem p i j := by
    change Matrix.single p.1 p.1 (T.e p.2) i j ∈ _
    rw [Matrix.single_apply]
    split_ifs
    · exact T.e_mem p.2
    · exact Submodule.zero_mem _
  d_e p := by
    apply Subtype.ext
    ext i j
    change L.d (Matrix.single p.1 p.1 (T.e p.2) i j) = 0
    rw [Matrix.single_apply]
    split_ifs
    · exact T.d_e p.2
    · exact map_zero _
  e_mul_self p := by
    apply Subtype.ext
    change Matrix.single p.1 p.1 (T.e p.2) * Matrix.single p.1 p.1 (T.e p.2) =
      Matrix.single p.1 p.1 (T.e p.2)
    rw [Matrix.single_mul_single_same, T.e_mul_self]
  e_mul_ne p q hpq := by
    apply Subtype.ext
    change Matrix.single p.1 p.1 (T.e p.2) * Matrix.single q.1 q.1 (T.e q.2) = 0
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      rw [h1, Matrix.single_mul_single_same, T.e_mul_ne _ _ h2, Matrix.single_zero]
    · exact Matrix.single_mul_single_of_ne _ _ _ _ h1 _
  sum_e := by
    apply Subtype.ext
    change ((∑ p : Fin 3 × T.V, T.we p : Window.W L) : Matrix (Fin 3) (Fin 3) L.A) = 1
    simp only [AddSubmonoidClass.coe_finsetSum, we_val]
    rw [Fintype.sum_prod_type]
    have : ∀ a : Fin 3, ∑ v, Matrix.single a a (T.e v) = Matrix.single a a (1 : L.A) := by
      intro a
      rw [← T.sum_e]
      exact (map_sum (Matrix.singleAddMonoidHom (m := Fin 3) (n := Fin 3) (α := L.A) a a) _ _).symm
    simp_rw [this]
    exact Matrix.sum_single_one
  e_ne_zero p h := by
    have := congrArg (fun x : Window.W L ↦ (x : Matrix (Fin 3) (Fin 3) L.A) p.1 p.1) h
    simp only [we_val, Matrix.single_apply_same] at this
    exact T.e_ne_zero p.2 this
  corner p q (x : Window.W L) h := by
    have hval : ((T.we p * x * T.we q : Window.W L) : Matrix (Fin 3) (Fin 3) L.A) =
        Matrix.single p.1 q.1 (T.e p.2 * (x : Matrix (Fin 3) (Fin 3) L.A) p.1 q.1 * T.e q.2) := by
      change Matrix.single p.1 p.1 (T.e p.2) * (x : Matrix (Fin 3) (Fin 3) L.A) *
        Matrix.single q.1 q.1 (T.e q.2) = _
      rw [Matrix.single_mul_mul_single]
    have hne : T.e p.2 * (x : Matrix (Fin 3) (Fin 3) L.A) p.1 q.1 * T.e q.2 ≠ 0 := by
      intro h0
      apply h
      apply Subtype.ext
      change ((T.we p * x * T.we q : Window.W L) : Matrix (Fin 3) (Fin 3) L.A) = 0
      rw [hval, h0, Matrix.single_zero]
    have hp := T.ord_le_sup p.2
    have hq := T.ord_le_sup q.2
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · right
      have : (p.1 : ℕ) + 1 ≤ q.1 := hlt
      unfold wrank
      nlinarith
    · rcases p with ⟨a, v⟩
      rcases q with ⟨b, w⟩
      simp only at heq hne
      subst heq
      rcases T.corner0 v w _ (T.entry_mem_zero x a) hne with h' | h'
      · left; rw [h']
      · right; unfold wrank; simp only; omega
    · exact absurd (by rw [T.entry_eq_zero_of_lt x hgt, mul_zero, zero_mul]) hne
  diag p (x : Window.W L) := by
    obtain ⟨c, hc⟩ := T.diag0 p.2 _ (T.entry_mem_zero x p.1)
    refine ⟨c, Subtype.ext ?_⟩
    change Matrix.single p.1 p.1 (T.e p.2) * (x : Matrix (Fin 3) (Fin 3) L.A) *
      Matrix.single p.1 p.1 (T.e p.2) = c • Matrix.single p.1 p.1 (T.e p.2)
    rw [Matrix.single_mul_mul_single, hc, Matrix.smul_single]
  findim := T.finiteDimensional_window

end VertexData

end GorensteinSymmetry.Part4
