module

public import GorensteinSymmetry.Part23.ConnectiveReduction

/-! # Adjoining generators of negative degree

A substitution of generators by elements of another path algebra extends to
an algebra map. We use it to adjoin finitely many generators of negative
degree to a free graded quiver dg algebra, with prescribed cycles as their
differentials, and to extend an ordinary quotient map to the larger algebra. -/

@[expose] public noncomputable section

namespace GorensteinSymmetry.Part23

open DifferentialGradedAlgebra

universe u

namespace PathAlg

variable {k : Type u} [Field k] {Q Q' : FreeGradedQuiver}

section Subst

variable (fV : Q.V → Q'.V) (s : Q.G → PathAlg k Q')

/-- Substitute every generator of a path. -/
def substPath : ∀ {u v : Q.V}, GPath Q u v → PathAlg k Q'
  | _, _, .nil v => e (fV v)
  | _, _, .cons g p => s g * substPath p

/-- The linear extension of `substPath`. -/
def substLin : PathAlg k Q →ₗ[k] PathAlg k Q' :=
  liftWord fun w ↦ substPath fV s w.path

@[simp] lemma substLin_ofPath {u v : Q.V} (p : GPath Q u v) :
    substLin fV s (ofPath (k := k) p) = substPath fV s p :=
  liftWord_ofWord _ ⟨u, v, p⟩

variable {fV s}
variable (hs : ∀ g, s g ∈ corner (fV (Q.src g)) (fV (Q.tgt g)))
include hs

lemma substPath_mem_corner {u v : Q.V} (p : GPath Q u v) :
    substPath fV s p ∈ corner (fV u) (fV v) := by
  induction p with
  | nil v => exact single_mem_corner rfl rfl 1
  | cons g p ih => exact corner_mul_mem (hs g) ih

lemma substPath_append {u v w : Q.V} (p : GPath Q u v) (q : GPath Q v w) :
    substPath fV s (p.append q) = substPath fV s p * substPath fV s q := by
  induction p with
  | nil v => exact (e_mul_of_mem_corner (substPath_mem_corner hs q)).symm
  | cons g p ih => simp only [GPath.append, substPath, ih, mul_assoc]

lemma substLin_gen (g : Q.G) : substLin fV s (gen (k := k) g) = s g := by
  change substLin fV s (ofPath (GPath.single g)) = s g
  rw [substLin_ofPath]
  exact mul_e_of_mem_corner (hs g)

omit hs in
lemma substLin_e (v : Q.V) : substLin fV s (e (k := k) v) = e (fV v) := by
  change substLin fV s (ofPath (GPath.nil v)) = _
  rw [substLin_ofPath]
  rfl

lemma substLin_mem_corner {u v : Q.V} (x : PathAlg k Q) (hx : x ∈ corner u v) :
    substLin fV s x ∈ corner (fV u) (fV v) := by
  rw [← sum_coeff_smul_ofWord x, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨hu, hv⟩ := hx w (Finsupp.mem_support_iff.mp hw)
  rcases w with ⟨u', v', p⟩
  dsimp only at hu hv
  subst hu hv
  change substLin fV s (ofPath p) ∈ _
  rw [substLin_ofPath]
  exact substPath_mem_corner hs p

variable (hfV : Function.Injective fV)
include hfV

lemma substLin_mul (x y : PathAlg k Q) :
    substLin fV s (x * y) = substLin fV s x * substLin fV s y := by
  induction x using induction_linear with
  | h0 => simp
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | hsingle w₁ a =>
    induction y using induction_linear with
    | h0 => simp
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
    | hsingle w₂ b =>
      rw [single_mul_single, single_eq_smul_ofWord, single_eq_smul_ofWord, map_smul, map_smul,
        map_smul, smul_mul_smul_comm]
      congr 1
      rcases w₁ with ⟨u₁, v₁, p₁⟩
      rcases w₂ with ⟨u₂, v₂, p₂⟩
      by_cases h : v₁ = u₂
      · subst h
        rw [← ofWord_mul_ofWord]
        change substLin fV s (ofPath p₁ * ofPath p₂) = substLin fV s (ofPath p₁) * substLin fV s (ofPath p₂)
        rw [ofPath_mul_ofPath, substLin_ofPath, substLin_ofPath, substLin_ofPath,
          substPath_append hs]
      · rw [← ofWord_mul_ofWord, ofWord_mul_ofWord_of_ne h, map_zero]
        change 0 = substLin fV s (ofPath p₁) * substLin fV s (ofPath p₂)
        rw [substLin_ofPath, substLin_ofPath]
        exact (corner_mul_corner_eq_zero (fun h' ↦ h (hfV h')) (substPath_mem_corner hs p₁)
          (substPath_mem_corner hs p₂)).symm

omit hs hfV in
lemma substLin_one (hbij : Function.Bijective fV) : substLin fV s (1 : PathAlg k Q) = 1 := by
  change substLin fV s (∑ v : Q.V, e v) = ∑ v : Q'.V, e v
  rw [map_sum]
  simp only [substLin_e]
  exact Function.Bijective.sum_comp hbij (fun v ↦ e (k := k) v)

end Subst

/-- The algebra map substituting generators, along a bijection of vertices. -/
def substAlgHom (fV : Q.V → Q'.V) (s : Q.G → PathAlg k Q')
    (hs : ∀ g, s g ∈ corner (fV (Q.src g)) (fV (Q.tgt g))) (hfV : Function.Bijective fV) :
    PathAlg k Q →ₐ[k] PathAlg k Q' where
  toFun := substLin fV s
  map_one' := substLin_one hfV
  map_mul' := substLin_mul hs hfV.1
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      substLin_one hfV]

@[simp] lemma substAlgHom_apply (fV : Q.V → Q'.V) (s : Q.G → PathAlg k Q') (hs) (hfV)
    (x : PathAlg k Q) : substAlgHom fV s hs hfV x = substLin fV s x := rfl

/-- Two algebra maps out of a path algebra agree once they agree on the
vertex idempotents and on the generators. -/
lemma algHom_ext {B : Type u} [Ring B] [Algebra k B] {f g : PathAlg k Q →ₐ[k] B}
    (he : ∀ v, f (e v) = g (e v)) (hgen : ∀ x, f (gen x) = g (gen x)) : f = g := by
  have hpath : ∀ {u v : Q.V} (p : GPath Q u v), f (ofPath p) = g (ofPath p) := by
    intro u v p
    induction p with
    | nil v => exact he v
    | cons x p ih => rw [← gen_mul_ofPath, map_mul, map_mul, hgen x, ih]
  refine AlgHom.toLinearMap_injective (linearMap_ext_word fun w ↦ ?_)
  rcases w with ⟨u, v, p⟩
  exact hpath p

/-- A graded substitution preserves the grading. -/
lemma substLin_mem_grading {fV : Q.V → Q'.V} {s : Q.G → PathAlg k Q'}
    (hdeg : ∀ g, s g ∈ grading (Q.deg g)) (n : ℤ) (x : PathAlg k Q) (hx : x ∈ grading n) :
    substLin fV s x ∈ grading n := by
  have hpath : ∀ {u v : Q.V} (p : GPath Q u v), substPath fV s p ∈ grading (k := k) p.deg := by
    intro u v p
    induction p with
    | nil v => exact e_mem_grading_zero _
    | cons g p ih => exact SetLike.mul_mem_graded (hdeg g) ih
  rw [← sum_coeff_smul_ofWord x, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hw' : w.path.deg = n := hx w (Finsupp.mem_support_iff.mp hw)
  rcases w with ⟨u, v, p⟩
  rw [← hw']
  change substLin fV s (ofPath p) ∈ _
  rw [substLin_ofPath]
  exact hpath p

/-- A graded substitution intertwining the generator differentials
intertwines the differentials. -/
lemma substLin_gradedLeibnizExtend {fV : Q.V → Q'.V} {s : Q.G → PathAlg k Q'}
    (hs : ∀ g, s g ∈ corner (fV (Q.src g)) (fV (Q.tgt g))) (hfV : Function.Injective fV)
    (hdeg : ∀ g, s g ∈ grading (Q.deg g))
    (dGen : Q.G → PathAlg k Q) (dGen' : Q'.G → PathAlg k Q')
    (hcorner' : ∀ g, dGen' g ∈ corner (Q'.src g) (Q'.tgt g))
    (hd : ∀ g, gradedLeibnizExtend dGen' (s g) = substLin fV s (dGen g)) (x : PathAlg k Q) :
    gradedLeibnizExtend dGen' (substLin fV s x) = substLin fV s (gradedLeibnizExtend dGen x) := by
  have hpath : ∀ {u v : Q.V} (p : GPath Q u v),
      gradedLeibnizExtend dGen' (substPath fV s p) = substLin fV s (dPath dGen p) := by
    intro u v p
    induction p with
    | nil v => simp [substPath, dPath]
    | cons g p ih =>
      have hp : substPath fV s p ∈ grading (k := k) p.deg :=
        (substLin_ofPath fV s p) ▸ substLin_mem_grading hdeg p.deg _ (ofPath_mem_grading p)
      rw [substPath, gradedLeibnizExtend_leibniz dGen' hcorner' (Q.deg g) p.deg _ _ (hdeg g) hp,
        hd g, ih, dPath, map_add, map_zsmul, substLin_mul hs hfV, substLin_mul hs hfV,
        substLin_ofPath, substLin_gen hs]
  have hlin : (gradedLeibnizExtend dGen').comp (substLin fV s) =
      (substLin fV s).comp (gradedLeibnizExtend dGen) := by
    refine linearMap_ext_word fun w ↦ ?_
    rcases w with ⟨u, v, p⟩
    change gradedLeibnizExtend dGen' (substLin fV s (ofPath p)) =
      substLin fV s (gradedLeibnizExtend dGen (ofPath p))
    rw [substLin_ofPath, gradedLeibnizExtend_ofPath]
    exact hpath p
  exact LinearMap.congr_fun hlin x

end PathAlg

/-! ### Extensions by generators of negative degree -/

variable (k : Type u) [Field k]

/-- Finitely many generators of negative degree, with cycles of `T` as
their differentials. -/
structure GenExt (T : FreeGradedQuiverDGA k) where
  X : Type
  [fintypeX : Fintype X]
  [decEqX : DecidableEq X]
  src : X → T.V
  tgt : X → T.V
  deg : X → ℤ
  deg_neg : ∀ x, deg x < 0
  dX : X → PathAlg k T.toFreeGradedQuiver
  dX_corner : ∀ x, dX x ∈ PathAlg.corner (src x) (tgt x)
  dX_deg : ∀ x, dX x ∈ PathAlg.grading (deg x + 1)
  dX_cycle : ∀ x, T.d (dX x) = 0

attribute [instance] GenExt.fintypeX GenExt.decEqX

namespace GenExt

variable {k} {T : FreeGradedQuiverDGA k} (E : GenExt k T)

/-- The graded quiver with the extra generators. -/
abbrev quiver : FreeGradedQuiver where
  V := T.V
  ord := T.ord
  G := T.G ⊕ E.X
  src := Sum.elim T.src E.src
  tgt := Sum.elim T.tgt E.tgt
  deg := Sum.elim T.deg E.deg
  deg_nonpos g := by
    cases g with
    | inl g => exact T.deg_nonpos g
    | inr x => exact (E.deg_neg x).le
  directed_zero g h := by
    cases g with
    | inl g => exact T.directed_zero g h
    | inr x => exact absurd h (E.deg_neg x).ne

/-- The inclusion of the old path algebra. -/
abbrev incl : PathAlg k T.toFreeGradedQuiver →ₐ[k] PathAlg k E.quiver :=
  PathAlg.substAlgHom (Q' := E.quiver) id (fun g ↦ PathAlg.gen (Sum.inl g))
    (fun g ↦ PathAlg.ofPath_mem_corner (GPath.single (Q := E.quiver) (Sum.inl g)))
    Function.bijective_id

lemma incl_gen (g : T.G) : E.incl (PathAlg.gen g) = PathAlg.gen (Sum.inl g) :=
  PathAlg.substLin_gen (fun g ↦ PathAlg.ofPath_mem_corner (GPath.single (Q := E.quiver) (Sum.inl g))) g

lemma incl_e (v : T.V) : E.incl (PathAlg.e v) = PathAlg.e (Q := E.quiver) v :=
  PathAlg.substLin_e v

lemma incl_mem_grading (n : ℤ) (x : PathAlg k T.toFreeGradedQuiver) (hx : x ∈ PathAlg.grading n) :
    E.incl x ∈ PathAlg.grading n :=
  PathAlg.substLin_mem_grading (fun g ↦ PathAlg.gen_mem_grading (Q := E.quiver) (Sum.inl g)) n x hx

lemma incl_mem_corner {u v : T.V} (x : PathAlg k T.toFreeGradedQuiver) (hx : x ∈ PathAlg.corner u v) :
    E.incl x ∈ PathAlg.corner (Q := E.quiver) u v :=
  PathAlg.substLin_mem_corner (fun g ↦ PathAlg.ofPath_mem_corner (GPath.single (Q := E.quiver) (Sum.inl g))) x hx

/-- The generator differential of the extension. -/
def dGen : E.quiver.G → PathAlg k E.quiver
  | .inl g => E.incl (T.dGen g)
  | .inr x => E.incl (E.dX x)

lemma dGen_corner (g : E.quiver.G) : E.dGen g ∈ PathAlg.corner (E.quiver.src g) (E.quiver.tgt g) := by
  cases g with
  | inl g => exact E.incl_mem_corner _ (T.dGen_corner g)
  | inr x => exact E.incl_mem_corner _ (E.dX_corner x)

lemma dGen_deg (g : E.quiver.G) : E.dGen g ∈ PathAlg.grading (E.quiver.deg g + 1) := by
  cases g with
  | inl g => exact E.incl_mem_grading _ _ (T.dGen_deg g)
  | inr x => exact E.incl_mem_grading _ _ (E.dX_deg x)

/-- The inclusion intertwines the differentials. -/
lemma d_incl (x : PathAlg k T.toFreeGradedQuiver) :
    PathAlg.gradedLeibnizExtend E.dGen (E.incl x) = E.incl (T.d x) :=
  PathAlg.substLin_gradedLeibnizExtend (Q := T.toFreeGradedQuiver) (Q' := E.quiver)
    (fun g ↦ PathAlg.ofPath_mem_corner (GPath.single (Q := E.quiver) (Sum.inl g))) Function.injective_id
    (fun g ↦ PathAlg.gen_mem_grading (Q := E.quiver) (Sum.inl g)) T.dGen E.dGen E.dGen_corner
    (fun g ↦ PathAlg.gradedLeibnizExtend_gen E.dGen (Sum.inl g) E.dGen_corner) x

/-- The extended free graded quiver dg algebra. -/
abbrev toDGA : FreeGradedQuiverDGA k where
  toFreeGradedQuiver := E.quiver
  dGen := E.dGen
  dGen_corner := E.dGen_corner
  dGen_deg := E.dGen_deg
  d_dGen g := by
    cases g with
    | inl g =>
      change PathAlg.gradedLeibnizExtend E.dGen (E.incl (T.dGen g)) = 0
      rw [E.d_incl, show T.d (T.dGen g) = 0 from T.d_dGen g, map_zero]
    | inr x =>
      change PathAlg.gradedLeibnizExtend E.dGen (E.incl (E.dX x)) = 0
      rw [E.d_incl, E.dX_cycle, map_zero]

lemma toDGA_d_incl (x : PathAlg k T.toFreeGradedQuiver) : E.toDGA.d (E.incl x) = E.incl (T.d x) :=
  E.d_incl x

lemma toDGA_d_gen_inr (x : E.X) : E.toDGA.toDGA.d (PathAlg.gen (Sum.inr x)) = E.incl (E.dX x) :=
  E.toDGA.d_gen (Sum.inr x)

lemma retr_hs (g : E.quiver.G) :
    Sum.elim (fun g ↦ PathAlg.gen (k := k) g) (fun _ ↦ 0) g ∈
      PathAlg.corner (Q := T.toFreeGradedQuiver) (E.quiver.src g) (E.quiver.tgt g) := by
  cases g with
  | inl g => exact PathAlg.ofPath_mem_corner (GPath.single g)
  | inr x => exact Submodule.zero_mem _

/-- The retraction killing the new generators. -/
abbrev retr : PathAlg k E.quiver →ₐ[k] PathAlg k T.toFreeGradedQuiver :=
  PathAlg.substAlgHom (Q := E.quiver) (Q' := T.toFreeGradedQuiver) id
    (Sum.elim (fun g ↦ PathAlg.gen g) (fun _ ↦ 0)) E.retr_hs Function.bijective_id

lemma retr_e (v : T.V) : E.retr (PathAlg.e (k := k) (Q := E.quiver) v) = PathAlg.e v :=
  PathAlg.substLin_e (k := k) (Q := E.quiver) (Q' := T.toFreeGradedQuiver) v

lemma retr_gen_inl (g : T.G) : E.retr (PathAlg.gen (k := k) (Sum.inl g)) = PathAlg.gen g :=
  PathAlg.substLin_gen (Q := E.quiver) (Q' := T.toFreeGradedQuiver) E.retr_hs (Sum.inl g)

lemma retr_incl (x : PathAlg k T.toFreeGradedQuiver) : E.retr (E.incl x) = x := by
  have h : E.retr.comp E.incl = AlgHom.id k _ := by
    refine PathAlg.algHom_ext (fun v ↦ ?_) (fun g ↦ ?_)
    · rw [AlgHom.comp_apply, E.incl_e]
      change PathAlg.substLin _ _ (PathAlg.e (k := k) (Q := E.quiver) v) = PathAlg.e v
      exact PathAlg.substLin_e (k := k) (Q := E.quiver) (Q' := T.toFreeGradedQuiver) v
    · rw [AlgHom.comp_apply, E.incl_gen]
      exact PathAlg.substLin_gen (Q := E.quiver) (Q' := T.toFreeGradedQuiver) E.retr_hs (Sum.inl g)
  exact AlgHom.congr_fun h x

lemma retr_gen_inr (x : E.X) : E.retr (PathAlg.gen (Sum.inr x)) = 0 :=
  PathAlg.substLin_gen (Q := E.quiver) (Q' := T.toFreeGradedQuiver) E.retr_hs (Sum.inr x)

lemma retr_mem_grading (n : ℤ) (x : PathAlg k E.quiver) (hx : x ∈ PathAlg.grading n) :
    E.retr x ∈ PathAlg.grading n :=
  PathAlg.substLin_mem_grading (Q := E.quiver) (Q' := T.toFreeGradedQuiver) (fun g ↦ by
    cases g with
    | inl g => exact PathAlg.gen_mem_grading g
    | inr x => exact Submodule.zero_mem _) n x hx

/-- In degree zero every element comes from the old algebra. -/
lemma incl_retr_of_mem_zero (x : PathAlg k E.quiver) (hx : x ∈ PathAlg.grading 0) :
    E.incl (E.retr x) = x := by
  have hpath : ∀ {u v : E.quiver.V} (p : GPath E.quiver u v), p.deg = 0 →
      E.incl (E.retr (PathAlg.ofPath (k := k) (Q := E.quiver) p)) = PathAlg.ofPath p := by
    intro u v p
    induction p with
    | nil v =>
      intro _
      change E.incl (E.retr (PathAlg.e v)) = PathAlg.e v
      rw [E.retr_e, E.incl_e]
    | cons g p ih =>
      intro hdeg
      have hg := E.quiver.deg_nonpos g
      have hp := p.deg_nonpos
      have hsum : E.quiver.deg g + p.deg = 0 := hdeg
      cases g with
      | inl g =>
        rw [← PathAlg.gen_mul_ofPath, map_mul, map_mul, ih (by
          have h1 : T.deg g + p.deg = 0 := hsum
          have h2 : T.deg g ≤ 0 := T.deg_nonpos g
          omega),
          E.retr_gen_inl, E.incl_gen]
      | inr x =>
        have := E.deg_neg x
        change E.deg x + p.deg = 0 at hsum
        omega
  rw [← PathAlg.sum_coeff_smul_ofWord x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  rcases w with ⟨u, v, p⟩
  exact hpath p (hx _ (Finsupp.mem_support_iff.mp hw))

variable {A : Type u} [Ring A] [Algebra k A]

lemma map_retr_d_eq_zero (π : T.toDGA.Hom (degreeZero k A))
    (hπ : ∀ x, π.toAlgebraHom (E.dX x) = 0) (a : PathAlg k E.quiver) :
    π.toAlgebraHom (E.retr (E.toDGA.d a)) = 0 := by
  have hgen : ∀ g : E.quiver.G, π.toAlgebraHom (E.retr (E.dGen g)) = 0 := by
    intro g
    cases g with
    | inl g =>
      change π.toAlgebraHom (E.retr (E.incl (T.dGen g))) = 0
      rw [E.retr_incl, ← T.d_gen]
      exact π.map_d (PathAlg.gen g)
    | inr x =>
      change π.toAlgebraHom (E.retr (E.incl (E.dX x))) = 0
      rw [E.retr_incl]
      exact hπ x
  let ψ : PathAlg k E.quiver →ₐ[k] A := π.toAlgebraHom.comp E.retr
  have hpath : ∀ {u v : E.quiver.V} (p : GPath E.quiver u v),
      ψ (PathAlg.dPath E.dGen p) = 0 := by
    intro u v p
    induction p with
    | nil v => exact map_zero ψ
    | cons g p ih =>
      have hg : ψ (E.dGen g) = 0 := hgen g
      simp only [PathAlg.dPath, map_add, map_zsmul, map_mul, hg, ih, zero_mul, mul_zero,
        smul_zero, add_zero]
  have hlin : (π.toAlgebraHom.toLinearMap.comp E.retr.toLinearMap).comp E.toDGA.d = 0 := by
    refine PathAlg.linearMap_ext_word fun w ↦ ?_
    rcases w with ⟨u, v, p⟩
    change π.toAlgebraHom (E.retr (PathAlg.gradedLeibnizExtend E.dGen (PathAlg.ofPath p))) = 0
    rw [PathAlg.gradedLeibnizExtend_ofPath]
    exact hpath p
  exact LinearMap.congr_fun hlin a

/-- Extend a map to degree zero by killing the new generators. -/
def extHom (π : T.toDGA.Hom (degreeZero k A)) (hπ : ∀ x, π.toAlgebraHom (E.dX x) = 0) :
    E.toDGA.toDGA.Hom (degreeZero k A) where
  toAlgebraHom := π.toAlgebraHom.comp E.retr
  map_grading n a ha := π.map_grading n _ (E.retr_mem_grading n a ha)
  map_d a := E.map_retr_d_eq_zero π hπ a

lemma extHom_apply (π : T.toDGA.Hom (degreeZero k A)) (hπ) (a : PathAlg k E.quiver) :
    (E.extHom π hπ).toAlgebraHom a = π.toAlgebraHom (E.retr a) := rfl

lemma extHom_incl (π : T.toDGA.Hom (degreeZero k A)) (hπ) (a : PathAlg k T.toFreeGradedQuiver) :
    (E.extHom π hπ).toAlgebraHom (E.incl a) = π.toAlgebraHom a := by
  rw [extHom_apply, E.retr_incl]

/-- The extension of an `H⁰` quotient is an `H⁰` quotient. -/
lemma isH0Quotient_extHom (π : T.toDGA.Hom (degreeZero k A)) (hπ)
    (hq : IsH0Quotient π) : IsH0Quotient (E.extHom π hπ) where
  surj_zero a := by
    obtain ⟨t, ht, hta⟩ := hq.surj_zero a
    exact ⟨E.incl t, E.incl_mem_grading 0 t ht, (E.extHom_incl π hπ t).trans hta⟩
  ker_zero t ht h := by
    obtain ⟨s, hs, hds⟩ := hq.ker_zero (E.retr t) (E.retr_mem_grading 0 t ht) h
    let s' : PathAlg k T.toFreeGradedQuiver := s
    refine ⟨E.incl s', E.incl_mem_grading (-1) s' hs, ?_⟩
    have h1 := E.d_incl s'
    have h2 : T.d s' = E.retr t := hds
    rw [h2, E.incl_retr_of_mem_zero t ht] at h1
    exact h1

end GenExt

end GorensteinSymmetry.Part23
