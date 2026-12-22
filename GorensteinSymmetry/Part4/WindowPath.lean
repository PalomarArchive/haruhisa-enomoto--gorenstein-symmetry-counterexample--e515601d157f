module

public import GorensteinSymmetry.Part4.WindowAlgebra
public import GorensteinSymmetry.Part23.GradedPaths

/-! # Vertex data of a free graded quiver dg algebra

The path dg algebra of a free graded quiver whose degree-zero arrows are directed has
vertex data: its degree-zero paths go up in the order, so the degree-zero corners
are directed and the degree-zero loops at a vertex are scalars. Hence its window is a
finite directed dg algebra: proper, Serre and silting. -/

@[expose] public noncomputable section

open CategoryTheory

namespace GorensteinSymmetry.Part4

open Part23

universe u

variable {k : Type u} [Field k]

namespace PathFacts

variable {Q : FreeGradedQuiver}

/-- A degree-zero path goes up in the order, unless it is trivial. -/
lemma deg_zero_path {u v : Q.V} (p : GPath Q u v) (h : p.deg = 0) :
    Q.ord u < Q.ord v ∨ (⟨u, v, p⟩ : PathWord Q) = PathWord.nilWord v := by
  induction p with
  | nil v => exact Or.inr rfl
  | @cons w g p ih =>
    have hg := Q.deg_nonpos g
    have hp := GPath.deg_nonpos p
    rw [GPath.deg_cons] at h
    have hg0 : Q.deg g = 0 := by omega
    have hlt := Q.directed_zero g hg0
    left
    rcases ih (by omega) with h' | h'
    · omega
    · have : Q.tgt g = w := congrArg PathWord.src h'
      rw [← this]; exact hlt

lemma word_deg_zero (w : PathWord Q) (h : w.path.deg = 0) :
    Q.ord w.src < Q.ord w.tgt ∨ w = PathWord.nilWord w.tgt :=
  deg_zero_path w.path h

lemma e_mul_mul_e (v w : Q.V) (x : PathAlg k Q) :
    PathAlg.e v * x * PathAlg.e w = ∑ w' ∈ x.toFinsupp.support,
      x.coeff w' • (if v = w'.src ∧ w'.tgt = w then PathAlg.ofWord w' else 0) := by
  conv_lhs => rw [← PathAlg.sum_coeff_smul_ofWord x]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w' _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, PathAlg.e_mul_ofWord]
  by_cases h1 : v = w'.src
  · rw [ite_eq_left h1, PathAlg.ofWord_mul_e]
    by_cases h2 : w'.tgt = w
    · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2)]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 h.1)]

lemma corner0 (v w : Q.V) (x : PathAlg k Q) (hx : x ∈ PathAlg.grading 0)
    (h : PathAlg.e v * x * PathAlg.e w ≠ 0) : v = w ∨ Q.ord v < Q.ord w := by
  rw [e_mul_mul_e] at h
  obtain ⟨w', hw', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hc : x.coeff w' ≠ 0 := Finsupp.mem_support_iff.mp hw'
  have hst : v = w'.src ∧ w'.tgt = w := by
    by_contra hst
    rw [ite_eq_right hst, smul_zero] at hne
    exact hne rfl
  obtain ⟨rfl, rfl⟩ := hst
  rcases word_deg_zero w' (hx w' hc) with h' | h'
  · exact Or.inr h'
  · left; exact congrArg PathWord.src h'

lemma diag0 (v : Q.V) (x : PathAlg k Q) (hx : x ∈ PathAlg.grading 0) :
    PathAlg.e v * x * PathAlg.e v = x.coeff (PathWord.nilWord v) • PathAlg.e v := by
  classical
  rw [e_mul_mul_e]
  have hterm : ∀ w' ∈ x.toFinsupp.support,
      x.coeff w' • (if v = w'.src ∧ w'.tgt = v then PathAlg.ofWord (k := k) w' else 0) =
        if PathWord.nilWord v = w' then x.coeff w' • PathAlg.e v else 0 := by
    intro w' hw'
    by_cases hnil : PathWord.nilWord v = w'
    · subst hnil
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right hnil]
      by_cases hst : v = w'.src ∧ w'.tgt = v
      · exfalso
        rcases word_deg_zero w' (hx w' (Finsupp.mem_support_iff.mp hw')) with h' | h'
        · rw [← hst.1, hst.2] at h'; exact lt_irrefl _ h'
        · rw [hst.2] at h'; exact hnil h'.symm
      · rw [ite_eq_right hst, smul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · rw [show x.coeff (PathWord.nilWord v) = 0 from Finsupp.notMem_support_iff.mp hmem,
      zero_smul]

end PathFacts

namespace FreeGradedQuiverPathData

variable (T : FreeGradedQuiverDGA k)

/-- **The vertex data of a free graded quiver dg algebra.** -/
def vertexData : VertexData T.toDGA where
  V := T.V
  ord := T.ord
  e v := PathAlg.e v
  e_mem v := PathAlg.e_mem_grading_zero v
  d_e v := T.d_e v
  e_mul_self v := (PathAlg.e_mul_e (k := k) (Q := T.toFreeGradedQuiver) v v).trans (by simp)
  e_mul_ne v w h :=
    (PathAlg.e_mul_e (k := k) (Q := T.toFreeGradedQuiver) v w).trans (by simp only [h, ite_false]; rfl)
  sum_e := PathAlg.sum_e
  e_ne_zero v h := by
    have := congrArg (fun x : PathAlg k T.toFreeGradedQuiver ↦ x.coeff (PathWord.nilWord v)) h
    simp only [PathAlg.e, PathAlg.ofWord, PathAlg.coeff_single_self] at this
    exact one_ne_zero this
  corner0 v w x hx h := PathFacts.corner0 v w x hx h
  diag0 v x hx := ⟨_, PathFacts.diag0 v x hx⟩
  connective := T.toDGA_connective
  findim := T.toDGA_finiteDimensional

/-- The window of the path dg algebra. -/
abbrev window : DifferentialGradedAlgebra.{u, u} k := Window.dga T.toDGA

lemma window_connective (n : ℤ) (hn : 0 < n) : (window T).grading n = ⊥ := by
  refine eq_bot_iff.mpr fun (x : Window.W T.toDGA) hx ↦ ?_
  have hx' : ∀ i j : Fin 3, (x : Matrix (Fin 3) (Fin 3) T.toDGA.A) i j ∈
      T.toDGA.grading n := hx
  refine (Submodule.mem_bot k).mpr (Subtype.ext ?_)
  ext i j
  have := hx' i j
  rw [T.toDGA_connective n hn] at this
  exact this

/-- **The window of a free graded quiver dg algebra is proper.** -/
theorem window_proper : Part5.CompactHomProper k (window T) :=
  have := (vertexData T).windowDirected.findim
  compactHomProper_of_finiteDimensional _

/-- **The window of a free graded quiver dg algebra has a Serre equivalence.** -/
theorem window_serre : Part5.HasCompactSerreEquiv k (window T) :=
  (vertexData T).windowDirected.hasCompactSerreEquiv

/-- **The regular module of the window is silting.** -/
theorem window_silting (i : ℤ) (hi : 0 < i) :
    Subsingleton ((DifferentialGradedModule.toDerivedCategory' (window T)).obj
      (DifferentialGradedModule.regularModule (window T)) ⟶
      ((DifferentialGradedModule.toDerivedCategory' (window T)).obj
        (DifferentialGradedModule.regularModule (window T)))⟦i⟧) :=
  silting_of_connective _ (window_connective T) i hi

end FreeGradedQuiverPathData

end GorensteinSymmetry.Part4
