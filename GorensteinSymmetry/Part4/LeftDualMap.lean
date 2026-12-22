module

public import GorensteinSymmetry.Part4.LeftDual
public import GorensteinSymmetry.Part4.PresPrecomp

/-! # Functoriality of the left dual and the property `Good`

The left dual `Λ M = Hom_A(M, A)` depends only on the left `A`-module structure of `M`. A left
`A`-linear chain map `f : M → M'`, between bimodules with possibly different right algebras,
gives a map `Λ f : Λ M' → Λ M` of right dg `A`-modules, and the evaluation `ε` is natural.

`Good M` says that `Λ M` is K-projective over `A` and that `ε_M` is bijective. It passes to
retracts along left-linear chain maps, in particular along isomorphisms. -/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule DifferentialGradedAlgebra

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A C C' C'' : DifferentialGradedAlgebra.{u, u} R}

/-- A graded left `A`-linear map between bimodules with possibly different right algebras. -/
structure LGMap (M : Bimodule A C) (M' : Bimodule A C') where
  /-- The underlying linear map. -/
  toFun : M.rightModule.M →ₗ[R] M'.rightModule.M
  map_grading : ∀ n x, x ∈ M.rightModule.grading n → toFun x ∈ M'.rightModule.grading n
  map_lact : ∀ a x, toFun (lact M a x) = lact M' a (toFun x)

/-- A left `A`-linear chain map between bimodules with possibly different right algebras. -/
structure LMap (M : Bimodule A C) (M' : Bimodule A C') extends LGMap M M' where
  map_d : ∀ x, toFun (M.rightModule.d x) = M'.rightModule.d (toFun x)

variable {M : Bimodule A C} {M' : Bimodule A C'} {M'' : Bimodule A C''}

namespace LGMap

/-- The composite of graded left-linear maps. -/
def comp (g : LGMap M' M'') (f : LGMap M M') : LGMap M M'' where
  toFun := g.toFun ∘ₗ f.toFun
  map_grading n x hx := g.map_grading n _ (f.map_grading n x hx)
  map_lact a x := by simp only [LinearMap.comp_apply, f.map_lact, g.map_lact]

/-- The sum of graded left-linear maps. -/
def add (f g : LGMap M M') : LGMap M M' where
  toFun := f.toFun + g.toFun
  map_grading n x hx := Submodule.add_mem _ (f.map_grading n x hx) (g.map_grading n x hx)
  map_lact a x := by simp only [LinearMap.add_apply, f.map_lact, g.map_lact, map_add]

/-- The identity. -/
def id (M : Bimodule A C) : LGMap M M where
  toFun := LinearMap.id
  map_grading _ _ hx := hx
  map_lact _ _ := rfl

theorem op_smul (f : LGMap M M') (x : M.rightModule.M) (a : (oppAlgebra A).A) :
    f.toFun (MulOpposite.op a • (show (opBim M).rightModule.M from x)) =
      MulOpposite.op a • (show (opBim M').rightModule.M from f.toFun x) := by
  induction a using DirectSum.Decomposition.inductionOn (oppAlgebra A).grading with
  | zero => simp
  | add a b ha hb => rw [MulOpposite.op_add, add_smul, map_add, ha, hb, add_smul]
  | @homogeneous m a =>
    induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | @homogeneous p x =>
      rw [opBim_rsmul M _ x.property _ a.property,
        opBim_rsmul M' _ (f.map_grading p _ x.property) _ a.property, map_zsmul_unit,
        f.map_lact]

/-- A graded left-linear map, as a graded map of the right modules of the opposite
bimodules. -/
def opG (f : LGMap M M') :
    DifferentialGradedModule.GradedHom (opBim M).rightModule (opBim M').rightModule where
  toFun := f.toFun
  map_smul x a := f.op_smul x a
  map_grading := f.map_grading

end LGMap

namespace LMap

/-- The composite of left-linear chain maps. -/
def comp (g : LMap M' M'') (f : LMap M M') : LMap M M'' where
  toLGMap := g.toLGMap.comp f.toLGMap
  map_d x := by
    change g.toFun (f.toFun _) = _
    rw [f.map_d, g.map_d]; rfl

/-- A bimodule map is a left-linear chain map. -/
def ofHom {M M' : Bimodule A C} (f : M ⟶ M') : LMap M M' where
  toFun := f.rightHom.toFun
  map_grading := f.rightHom.map_grading
  map_d x := LinearMap.congr_fun f.rightHom.map_d x
  map_lact a x := by
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | @homogeneous n a =>
      induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | @homogeneous p x =>
        rw [lact_apply_grading M a x, f.map_left n p a x]
        exact (lact_apply_grading M' a ⟨_, f.rightHom.map_grading p x x.property⟩).symm

/-- A left-linear chain map, as a map of the right modules of the opposite bimodules. -/
def opHom (f : LMap M M') : (opBim M).rightModule ⟶ (opBim M').rightModule where
  toFun := f.toFun
  map_smul x a := f.toLGMap.op_smul x a
  map_grading := f.map_grading
  map_d := LinearMap.ext f.map_d

end LMap

/-! ### The left dual on maps -/

/-- The action of the opposite algebra on `Hom(Mᵒᵖ, Aᵒᵖ)` is postcomposition. -/
theorem lact_lMod (M : Bimodule A C) (c : (oppAlgebra A).A) {n : ℤ}
    (hc : c ∈ (oppAlgebra A).grading n) (φ : (lMod M).M) :
    lact (homBimod (opBim M) (regularBimodule (oppAlgebra A))) c φ =
      (homPostcompHomogeneousMap (oppAlgebra C) (oppAlgebra A) (opBim M).rightModule
        (opBim M).leftAction (lPres M) (lPres M) n
        (leftMulHomogeneous (regularBimodule (oppAlgebra A)) ⟨c, hc⟩)).val φ :=
  lact_homBimod _ _ c hc φ

/-- **The left dual of a left-linear chain map**, as a linear map. -/
def lDualL (f : LGMap M M') : (lMod M').M →ₗ[R] (lMod M).M :=
  pre f.opG (lPres M) (lPres M')

theorem lDualL_mem (f : LGMap M M') {n : ℤ} {φ : (lMod M').M} (hφ : φ ∈ (lMod M').grading n) :
    lDualL f φ ∈ (lMod M).grading n :=
  pre_mem _ _ _ hφ

theorem lv_lDualL (f : LGMap M M') {n : ℤ} {φ : (lMod M').M} (hφ : φ ∈ (lMod M').grading n)
    (x : M.rightModule.M) :
    lv M ⟨lDualL f φ, lDualL_mem f hφ⟩ x = lv M' ⟨φ, hφ⟩ (f.toFun x) :=
  pre_val f.opG (lPres M) (lPres M') hφ (lDualL_mem f hφ) x

theorem lev_lDualL (f : LGMap M M') {n : ℤ} {φ : (lMod M').M} (hφ : φ ∈ (lMod M').grading n)
    (x : M.rightModule.M) :
    lev M ⟨lDualL f φ, lDualL_mem f hφ⟩ x = lev M' ⟨φ, hφ⟩ (f.toFun x) := by
  rw [lev_apply, lev_apply, lv_lDualL]

/-- `lDualL` on the right modules of the left duals. -/
def lDualD (f : LGMap M M') : (lDual M').rightModule.M →ₗ[R] (lDual M).rightModule.M := lDualL f

theorem lDualD_smul (f : LGMap M M') (φ : (lDual M').rightModule.M) (a : A.A) :
    lDualD f (MulOpposite.op a • φ) = MulOpposite.op a • lDualD f φ := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a b ha hb => rw [MulOpposite.op_add, add_smul, map_add, ha, hb, add_smul]
  | @homogeneous m a =>
    induction φ using DirectSum.Decomposition.inductionOn (lDual M').rightModule.grading with
    | zero => simp
    | add φ ψ hφ hψ => rw [smul_add, map_add, hφ, hψ, map_add, smul_add]
    | @homogeneous p φ =>
      have ha' : (opposite R A).equiv.symm (a : A.A) ∈ (oppAlgebra A).grading m := by
        rw [(opposite R A).mem_grading_iff]; simpa using a.property
      have e1 := unopBim_rsmul (homBimod (opBim M') (regularBimodule (oppAlgebra A)))
        (show (lMod M').M from φ.1) φ.property _ a.property
      have e2 := unopBim_rsmul (homBimod (opBim M) (regularBimodule (oppAlgebra A)))
        (lDualL f (show (lMod M').M from φ.1)) (lDualL_mem f φ.property) _ a.property
      rw [lact_lMod M' _ ha'] at e1
      rw [lact_lMod M _ ha'] at e2
      change lDualL f (MulOpposite.op (a : A.A) • (show (lDual M').rightModule.M from
        (show (lMod M').M from φ.1))) = MulOpposite.op (a : A.A) • (show (lDual M).rightModule.M from
          lDualL f (show (lMod M').M from φ.1))
      rw [e1, e2]
      exact (map_zsmul_unit (lDualL f) _ _).trans
        (congrArg _ (pre_post (lPres M) (lPres M') f.opG _ _))

/-- The left dual of a graded left-linear map, as a graded map of right `A`-modules. -/
def lDualGH (f : LGMap M M') :
    DifferentialGradedModule.GradedHom (lDual M').rightModule (lDual M).rightModule where
  toFun := lDualD f
  map_smul φ a := lDualD_smul f φ a
  map_grading _ _ hφ := lDualL_mem f hφ

/-- **The left dual of a left-linear chain map**, as a map of right dg `A`-modules. -/
def lDualH (f : LMap M M') : (lDual M').rightModule ⟶ (lDual M).rightModule where
  toFun := lDualD f.toLGMap
  map_smul φ a := lDualD_smul f.toLGMap φ a
  map_grading _ _ hφ := lDualL_mem f.toLGMap hφ
  map_d := LinearMap.ext (pre_d (lPres M) (lPres M') f.opHom)

theorem lDualL_comp (f : LGMap M M') (g : LGMap M' M'') :
    lDualL (g.comp f) = lDualL f ∘ₗ lDualL g :=
  pre_comp (lPres M) (lPres M') (lPres M'') f.opG g.opG (g.comp f).opG fun _ => rfl

theorem lDualL_id (f : LGMap M M) (hf : ∀ x, f.toFun x = x) : lDualL f = LinearMap.id :=
  pre_id (lPres M) f.opG hf

theorem lDualL_add (f g : LGMap M M') : lDualL (f.add g) = lDualL f + lDualL g :=
  pre_add (lPres M) (lPres M') f.opG g.opG (f.add g).opG fun _ => rfl

theorem lDualL_zero (f : LGMap M M') (hf : ∀ x, f.toFun x = 0) : lDualL f = 0 :=
  pre_zero (lPres M) (lPres M') f.opG hf

/-! ### Naturality of the evaluation -/

/-- Precomposition with `Λ f` on the double duals. -/
def ddL (f : LGMap M M') : (ddPres M).module.M →ₗ[R] (ddPres M').module.M :=
  pre (lDualGH f) (ddPres M') (ddPres M)

theorem ddL_comp (f : LGMap M M') (g : LGMap M' M'') :
    ddL (g.comp f) = ddL g ∘ₗ ddL f :=
  pre_comp (ddPres M'') (ddPres M') (ddPres M) (lDualGH g) (lDualGH f)
    (lDualGH (g.comp f)) fun z => by
      change lDualL (g.comp f) z = lDualL f (lDualL g z)
      rw [lDualL_comp]; rfl

theorem ddL_id (f : LGMap M M) (hf : ∀ x, f.toFun x = x) : ddL f = LinearMap.id :=
  pre_id (ddPres M) (lDualGH f) fun z => by
    change lDualL f z = z
    rw [lDualL_id f hf]; rfl

theorem ddL_add (f g : LGMap M M') : ddL (f.add g) = ddL f + ddL g :=
  pre_add (ddPres M') (ddPres M) (lDualGH f) (lDualGH g) (lDualGH (f.add g)) fun z => by
    change lDualL (f.add g) z = lDualL f z + lDualL g z
    rw [lDualL_add]; rfl

/-- **Naturality of `ε`.** -/
theorem ddL_epsL (f : LGMap M M') (x : M.rightModule.M) :
    ddL f (epsL M x) = epsL M' (f.toFun x) := by
  induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous p x =>
    have hfx := f.map_grading p _ x.property
    refine pres_eq_of_val (pre_mem _ _ _ (epsL_mem M x.property)) (epsL_mem M' hfx) fun z => ?_
    induction z using DirectSum.Decomposition.inductionOn (lDual M').rightModule.grading with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | @homogeneous q z =>
      refine (pre_val (lDualGH f) (ddPres M') (ddPres M) (epsL_mem M x.property)
        _ _).trans ?_
      change ((ddPres M).homogeneousEquiv p ⟨_, epsL_mem M x.property⟩).val
        (lDualL f (show (lMod M').M from z.1)) = _
      have e1 := epsL_val M x.property (epsL_mem M x.property) _ (lDualL_mem f z.property)
      have e2 := epsL_val M' hfx (epsL_mem M' hfx) _ z.property
      rw [lev_lDualL f z.property] at e1
      exact e1.trans e2.symm

/-! ### The property `Good` -/

/-- `Λ M` is K-projective over `A` and `ε_M` is bijective. -/
def Good (M : Bimodule A C) : Prop :=
  (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj (lDual M).rightModule) ∧
    Function.Bijective (epsL M)

/-- **`Good` passes to retracts.** -/
theorem Good.of_retract (i : LMap M M') (r : LMap M' M) (hri : ∀ x, r.toFun (i.toFun x) = x)
    (h : Good M') : Good M := by
  have hcomp : lDualH r ≫ lDualH i = 𝟙 _ := by
    refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun x => ?_)
    exact LinearMap.congr_fun (show lDualL i.toLGMap ∘ₗ lDualL r.toLGMap = LinearMap.id by
      rw [← lDualL_comp, lDualL_id _ hri]) x
  have hdd : ∀ y, ddL r.toLGMap (ddL i.toLGMap y) = y := fun y => by
    rw [← LinearMap.comp_apply, ← ddL_comp, ddL_id _ hri]
    rfl
  refine ⟨fun N g hN => ?_, fun x y hxy => ?_, fun y => ?_⟩
  · have h0 := h.1 ((toHomotopyCategory A).map (lDualH i) ≫ g) hN
    rw [← Category.id_comp g, ← (toHomotopyCategory A).map_id, ← hcomp,
      (toHomotopyCategory A).map_comp, Category.assoc, h0, Limits.comp_zero]
  · have := congrArg (ddL i.toLGMap) hxy
    rw [ddL_epsL, ddL_epsL] at this
    have := congrArg r.toFun (h.2.1 this)
    rwa [hri, hri] at this
  · obtain ⟨x', hx'⟩ := h.2.2 (ddL i.toLGMap y)
    refine ⟨r.toFun x', ?_⟩
    rw [← ddL_epsL r.toLGMap, hx', hdd]

/-! ### Extensions -/

variable {C₁ C₂ C₃ : DifferentialGradedAlgebra.{u, u} R}

/-- A short exact sequence of left-linear chain maps, split by graded left-linear maps. -/
structure LSplit (M₁ : Bimodule A C₁) (M₂ : Bimodule A C₂) (M₃ : Bimodule A C₃) where
  f : LMap M₁ M₂
  g : LMap M₂ M₃
  s : LGMap M₃ M₂
  π : LGMap M₂ M₁
  hπf : ∀ x, π.toFun (f.toFun x) = x
  hgs : ∀ x, g.toFun (s.toFun x) = x
  hdec : ∀ x, f.toFun (π.toFun x) + s.toFun (g.toFun x) = x

namespace LSplit

variable {M₁ : Bimodule A C₁} {M₂ : Bimodule A C₂} {M₃ : Bimodule A C₃} (S : LSplit M₁ M₂ M₃)

theorem hgf (x : M₁.rightModule.M) : S.g.toFun (S.f.toFun x) = 0 := by
  have h := S.hdec (S.f.toFun x)
  rw [S.hπf] at h
  have h' := congrArg S.g.toFun h
  rw [map_add, S.hgs] at h'
  exact left_eq_add.mp h'.symm

theorem dec_id : ∀ x, ((S.f.toLGMap.comp S.π).add (S.s.comp S.g.toLGMap)).toFun x = x :=
  fun x => S.hdec x

/-- The dual sequence `Λ M₃ → Λ M₂ → Λ M₁` is admissible short exact. -/
theorem isAdmissibleShortExact :
    DifferentialGradedModule.IsAdmissibleShortExact (lDualH S.g) (lDualH S.f) := by
  have hsg : lDualL S.s ∘ₗ lDualL S.g.toLGMap = LinearMap.id := by
    rw [← lDualL_comp]; exact lDualL_id _ S.hgs
  have hfπ : lDualL S.f.toLGMap ∘ₗ lDualL S.π = LinearMap.id := by
    rw [← lDualL_comp]; exact lDualL_id _ S.hπf
  have hfg : lDualL S.f.toLGMap ∘ₗ lDualL S.g.toLGMap = 0 := by
    rw [← lDualL_comp]; exact lDualL_zero _ S.hgf
  have hdec : lDualL S.g.toLGMap ∘ₗ lDualL S.s + lDualL S.π ∘ₗ lDualL S.f.toLGMap =
      LinearMap.id := by
    rw [← lDualL_comp, ← lDualL_comp, add_comm, ← lDualL_add]
    exact lDualL_id _ S.dec_id
  refine
    { injective := fun x y h => ?_
      surjective := fun x => ⟨lDualL S.π x, LinearMap.congr_fun hfπ x⟩
      exact := ?_
      admissibleMono := ⟨lDualGH S.s, fun x => LinearMap.congr_fun hsg x⟩
      admissibleEpi := ⟨lDualGH S.π, fun x => LinearMap.congr_fun hfπ x⟩ }
  · have h1 := LinearMap.congr_fun hsg x
    have h2 := LinearMap.congr_fun hsg y
    exact h1.symm.trans ((congrArg (lDualL S.s) h).trans h2)
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact LinearMap.congr_fun hfg y
    · intro hx
      refine ⟨lDualL S.s x, ?_⟩
      have key : ∀ y : (lMod M₂).M, lDualL S.f.toLGMap y = 0 →
          lDualL S.g.toLGMap (lDualL S.s y) = y := by
        intro y hy
        have h3 := LinearMap.congr_fun hdec y
        simp only [LinearMap.add_apply, LinearMap.comp_apply, hy, map_zero, add_zero,
          LinearMap.id_apply] at h3
        exact h3
      exact key x hx

end LSplit

/-- **`Good` is closed under split extensions.** -/
theorem Good.of_split {M₁ : Bimodule A C₁} {M₂ : Bimodule A C₂} {M₃ : Bimodule A C₃}
    (S : LSplit M₁ M₂ M₃) (h₁ : Good M₁) (h₃ : Good M₃) : Good M₂ := by
  refine ⟨leftOrthogonal_acyclic_of_isAdmissibleShortExact A _ _ S.isAdmissibleShortExact h₃.1
    h₁.1, ?_⟩
  let e₁ := Equiv.ofBijective _ h₁.2
  let e₃ := Equiv.ofBijective _ h₃.2
  let inv : (ddPres M₂).module.M → M₂.rightModule.M := fun y =>
    S.f.toFun (e₁.symm (ddL S.π y)) + S.s.toFun (e₃.symm (ddL S.g.toLGMap y))
  have hddid : ddL S.f.toLGMap ∘ₗ ddL S.π + ddL S.s ∘ₗ ddL S.g.toLGMap = LinearMap.id := by
    rw [← ddL_comp, ← ddL_comp, ← ddL_add]
    exact ddL_id _ S.dec_id
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun x => ?_, fun y => ?_⟩
  · change S.f.toFun (e₁.symm (ddL S.π (epsL M₂ x))) +
      S.s.toFun (e₃.symm (ddL S.g.toLGMap (epsL M₂ x))) = x
    rw [ddL_epsL, ddL_epsL]
    rw [show e₁.symm (epsL M₁ (S.π.toFun x)) = S.π.toFun x from e₁.symm_apply_apply _,
      show e₃.symm (epsL M₃ (S.g.toFun x)) = S.g.toFun x from e₃.symm_apply_apply _]
    exact S.hdec x
  · change epsL M₂ (S.f.toFun (e₁.symm (ddL S.π y)) +
      S.s.toFun (e₃.symm (ddL S.g.toLGMap y))) = y
    rw [map_add, ← ddL_epsL, ← ddL_epsL]
    rw [show epsL M₁ (e₁.symm (ddL S.π y)) = ddL S.π y from e₁.apply_symm_apply _,
      show epsL M₃ (e₃.symm (ddL S.g.toLGMap y)) = ddL S.g.toLGMap y from e₃.apply_symm_apply _]
    exact LinearMap.congr_fun hddid y

end DifferentialGraded.Bimodule
