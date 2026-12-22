module

public import GorensteinSymmetry.Part1.LineOperators
public import GorensteinSymmetry.Part23.GradedPaths

/-! # The relation differential graded algebra

Adjoin one generator of degree minus one for each displayed relation of the
ordinary presentation. Its differential is the relation itself. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open GorensteinSymmetry.Part1

universe u

/-- An ordinary arrow with its endpoints, or a symbol for a displayed relation. -/
abbrev RelationGenerator := (Σ v : Vertex, Σ w : Vertex, CArrow m₀ v w) ⊕ ARel

/-- The graded quiver of the relation presentation. -/
abbrev relationGradedQuiver : FreeGradedQuiver where
  V := Vertex
  ord v := (Vertex.idx v).val
  G := RelationGenerator
  decEqG := Classical.decEq _
  src
    | .inl ⟨v, _, _⟩ => v
    | .inr r => r.src
  tgt
    | .inl ⟨_, w, _⟩ => w
    | .inr r => r.tgt
  deg
    | .inl _ => 0
    | .inr _ => -1
  deg_nonpos g := by
    cases g with
    | inl _ => exact le_rfl
    | inr _ => exact (show (-1 : ℤ) ≤ 0 by decide)
  directed_zero g h := by
    cases g with
    | inl g =>
      obtain ⟨v, w, a⟩ := g
      exact a.src_lt_tgt
    | inr r => change (-1 : ℤ) = 0 at h; omega

/-- Read an ordinary path in the graded quiver. Ordinary paths are written in
composition order and graded paths are written in traversal order. -/
def relationOrdinaryPath : ∀ {v w : Vertex}, CPath m₀ v w → GPath relationGradedQuiver v w
  | _, _, .nil => .nil _
  | _, _, .cons a p => (relationOrdinaryPath p).append (GPath.single (Q := relationGradedQuiver) (Sum.inl ⟨_, _, a⟩))

@[simp]
theorem degree_relationOrdinaryPath {v w : Vertex} (p : CPath m₀ v w) :
    (relationOrdinaryPath p).deg = 0 := by
  induction p with
  | nil => simp [relationOrdinaryPath]
  | cons a p ih =>
    rw [relationOrdinaryPath, GPath.deg_append, ih, zero_add]
    rfl

theorem relationOrdinaryPath_comp {u v w : Vertex}
    (q : CPath m₀ v w) (p : CPath m₀ u v) :
    relationOrdinaryPath (q.comp p) = (relationOrdinaryPath p).append (relationOrdinaryPath q) := by
  induction q with
  | nil => simp [relationOrdinaryPath]
  | cons a q ih => simp [CPath.comp, relationOrdinaryPath, ih, GPath.append_assoc]

variable (k : Type u) [Field k]

/-- The ordinary path polynomial viewed in the free graded path algebra. -/
def relationOrdinaryPoly {v w : Vertex} :
    PathPoly k m₀ v w →ₗ[k] PathAlg k relationGradedQuiver :=
  Finsupp.linearCombination k (fun p : CPath m₀ v w ↦ PathAlg.ofPath (relationOrdinaryPath p))

@[simp]
theorem relationOrdinaryPoly_single {v w : Vertex} (p : CPath m₀ v w) (c : k) :
    relationOrdinaryPoly k (Finsupp.single p c) = c • PathAlg.ofPath (relationOrdinaryPath p) :=
  Finsupp.linearCombination_single _ _ _

/-- Traversal order in the graded path algebra reverses the notation
for composition in the ordinary presentation. -/
theorem relationOrdinaryPoly_comp {u v w : Vertex}
    (q : PathPoly k m₀ v w) (p : PathPoly k m₀ u v) :
    relationOrdinaryPoly k (q.comp p) = relationOrdinaryPoly k p * relationOrdinaryPoly k q := by
  classical
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add q₁ q₂ h₁ h₂ =>
    rw [PathPoly.add_comp, map_add, map_add, mul_add, h₁, h₂]
  | single q c =>
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p₁ p₂ h₁ h₂ =>
      rw [PathPoly.comp_add, map_add, map_add, add_mul, h₁, h₂]
    | single p d =>
      rw [PathPoly.comp_single, relationOrdinaryPoly_single, relationOrdinaryPoly_single,
        relationOrdinaryPoly_single, relationOrdinaryPath_comp, ← PathAlg.ofPath_mul_ofPath,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm d c]

theorem relationOrdinaryPoly_mem_corner {v w : Vertex} (p : PathPoly k m₀ v w) :
    relationOrdinaryPoly k p ∈ PathAlg.corner v w := by
  classical
  change p.sum _ ∈ _
  exact Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ _ (PathAlg.ofPath_mem_corner (relationOrdinaryPath q))

theorem relationOrdinaryPoly_mem_grading {v w : Vertex} (p : PathPoly k m₀ v w) :
    relationOrdinaryPoly k p ∈ PathAlg.grading 0 := by
  classical
  change p.sum _ ∈ _
  refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
  simpa only [degree_relationOrdinaryPath] using
    (PathAlg.ofPath_mem_grading (k := k) (relationOrdinaryPath q))

/-- The generator differential of the relation presentation. -/
def relationDGA_dGen : RelationGenerator → PathAlg k relationGradedQuiver
  | .inl _ => 0
  | .inr r => relationOrdinaryPoly k (aRelPoly k r)

private theorem dPath_relationOrdinaryPath {v w : Vertex} (p : CPath m₀ v w) :
    PathAlg.dPath (relationDGA_dGen k) (relationOrdinaryPath p) = 0 := by
  have h : ∀ {u v : relationGradedQuiver.V} (p : GPath relationGradedQuiver u v), p.deg = 0 →
      PathAlg.dPath (relationDGA_dGen k) p = 0 := by
    intro u v p
    induction p with
    | nil v => intro; rfl
    | cons g p ih =>
      intro h
      have hsum : relationGradedQuiver.deg g + p.deg = 0 := h
      have hg := relationGradedQuiver.deg_nonpos g
      have hp := p.deg_nonpos
      have hg0 : relationGradedQuiver.deg g = 0 := by omega
      have hp0 : p.deg = 0 := by omega
      cases g with
      | inl g => simp [PathAlg.dPath, relationDGA_dGen, ih hp0]
      | inr r => change (-1 : ℤ) = 0 at hg0; omega
  exact h _ (degree_relationOrdinaryPath p)

/-- The relation differential graded algebra (R_1) of the displayed
ordinary presentation. -/
abbrev relationDGA : FreeGradedQuiverDGA k where
  toFreeGradedQuiver := relationGradedQuiver
  dGen := relationDGA_dGen k
  dGen_corner g := by
    cases g with
    | inl a => exact Submodule.zero_mem _
    | inr r => exact relationOrdinaryPoly_mem_corner k (aRelPoly k r)
  dGen_deg g := by
    cases g with
    | inl a => exact Submodule.zero_mem _
    | inr r => exact relationOrdinaryPoly_mem_grading k (aRelPoly k r)
  d_dGen g := by
    classical
    cases g with
    | inl a => exact map_zero _
    | inr r =>
      change (PathAlg.gradedLeibnizExtend (Q := relationGradedQuiver) (relationDGA_dGen k)) ((aRelPoly k r).sum _) = 0
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      change PathAlg.gradedLeibnizExtend (Q := relationGradedQuiver) (relationDGA_dGen k)
        (aRelPoly k r p • PathAlg.ofPath (relationOrdinaryPath p)) = 0
      rw [map_smul, PathAlg.gradedLeibnizExtend_ofPath, dPath_relationOrdinaryPath, smul_zero]

/-- A linear combination of displayed relations as a degree-minus-one
element of the relation algebra. -/
def relationSymbolPoly {v w : Vertex} :
    RelPoly k v w →ₗ[k] PathAlg k relationGradedQuiver :=
  Finsupp.linearCombination k (fun r : { r : ARel // r.src = v ∧ r.tgt = w } ↦
    PathAlg.gen (Q := relationGradedQuiver) (Sum.inr r.1))

theorem relationSymbolPoly_mem_corner {v w : Vertex} (p : RelPoly k v w) :
    relationSymbolPoly k p ∈ PathAlg.corner v w := by
  classical
  change p.sum _ ∈ _
  refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
  rcases r with ⟨r, rfl, rfl⟩
  exact PathAlg.ofPath_mem_corner (GPath.single (Q := relationGradedQuiver) (Sum.inr r))

theorem relationSymbolPoly_mem_grading {v w : Vertex} (p : RelPoly k v w) :
    relationSymbolPoly k p ∈ PathAlg.grading (-1) := by
  classical
  change p.sum _ ∈ _
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
    (PathAlg.gen_mem_grading (Q := relationGradedQuiver) (Sum.inr r.1))

@[simp]
theorem relationSymbolPoly_single {v w : Vertex}
    (r : { r : ARel // r.src = v ∧ r.tgt = w }) (c : k) :
    relationSymbolPoly k (Finsupp.single r c) =
      c • PathAlg.gen (Q := relationGradedQuiver) (Sum.inr r.1) :=
  Finsupp.linearCombination_single _ _ _

/-- Passage from the explicit module of relation symbols to the relation
DGA intertwines its displayed differential with `relDiff`. -/
theorem d_relationSymbolPoly {v w : Vertex} (p : RelPoly k v w) :
    (relationDGA k).d (relationSymbolPoly k p) = relationOrdinaryPoly k (relDiff k p) := by
  classical
  change PathAlg.gradedLeibnizExtend (Q := relationGradedQuiver) (relationDGA_dGen k)
    (relationSymbolPoly k p) = relationOrdinaryPoly k (relDiff k p)
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | single r c =>
    rcases r with ⟨r, rfl, rfl⟩
    rw [relationSymbolPoly_single, map_smul]
    have h := (relationDGA k).d_gen (Sum.inr r : RelationGenerator)
    change PathAlg.gradedLeibnizExtend (Q := relationGradedQuiver) (relationDGA_dGen k) (PathAlg.gen (Q := relationGradedQuiver) (Sum.inr r)) =
      relationOrdinaryPoly k (aRelPoly k r) at h
    have hdiff : relDiff k (Finsupp.single ⟨r, rfl, rfl⟩ c) = c • aRelPoly k r := by
      simp [relDiff]
    rw [hdiff, map_smul, h]

end GorensteinSymmetry.Part23
