module

public import GorensteinSymmetry.Part1.QuiverAndK
public import GorensteinSymmetry.Part1.Recognition

@[expose] public section

namespace GorensteinSymmetry.Part1

universe u

section Extensions

variable (k : Type u) [Field k]

/-! # First extensions `Ext¹` and the Isomorphism `Ext¹_C(X, Y) ≃ₗ[k] Ext¹_{A'}(F' X, F' Y)` -/

/-- Vertex-level linear maps `X.X v →ₗ[k] Y.X v`. -/
abbrev CVertexMap (X Y : CRep k m₀) : Type u :=
  ∀ v : Vertex, X.X v →ₗ[k] Y.X v

/-- Arrow variations `CArrow m₀ v w → (X.X v →ₗ[k] Y.X w)` (1-cochains on `CQuiver m₀`). -/
abbrev CVariation (X Y : CRep k m₀) : Type u :=
  ∀ {v w : Vertex}, CArrow m₀ v w → (X.X v →ₗ[k] Y.X w)

/-- Coboundary `(δ₀ φ)(α) = Y(α) ∘ φ_v - φ_w ∘ X(α)` (matching `KVertexMap.coboundary`). -/
def CVertexMap.coboundary {X Y : CRep k m₀} (φ : CVertexMap k X Y) : CVariation k X Y :=
  fun {v w} α ↦ (Y.arrowMap α).comp (φ v) - (φ w).comp (X.arrowMap α)

def CVertexMap.coboundaryLM (X Y : CRep k m₀) :
    CVertexMap k X Y →ₗ[k] CVariation k X Y where
  toFun := CVertexMap.coboundary k
  map_add' φ₁ φ₂ := by
    funext v w α; simp [coboundary, LinearMap.comp_add, LinearMap.add_comp]; abel
  map_smul' c φ := by
    funext v w α; simp [coboundary, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]

/-- Linearized derivative of path evaluation along an arrow variation `ξ : CVariation k X Y`. -/
noncomputable def evalPathDeriv (X Y : CRep k m₀) (ξ : CVariation k X Y) :
    ∀ {u w : Vertex}, CPath m₀ u w → (X.X u →ₗ[k] Y.X w)
  | _, _, .nil => 0
  | _, _, .cons α p => (Y.arrowMap α).comp (evalPathDeriv X Y ξ p) + (ξ α).comp (X.evalPath p)

/-- Linearized derivative of polynomial evaluation along `ξ : CVariation k X Y`. -/
noncomputable def evalPolyDeriv (X Y : CRep k m₀) (ξ : CVariation k X Y)
    {u w : Vertex} (P : PathPoly k m₀ u w) : X.X u →ₗ[k] Y.X w :=
  P.sum fun p c ↦ c • evalPathDeriv k X Y ξ p

lemma evalPolyDeriv_add (X Y : CRep k m₀) (ξ₁ ξ₂ : CVariation k X Y) {u w : Vertex} (P : PathPoly k m₀ u w) :
    evalPolyDeriv k X Y (ξ₁ + ξ₂) P = evalPolyDeriv k X Y ξ₁ P + evalPolyDeriv k X Y ξ₂ P := by
  have hpath : ∀ {a b : Vertex} (p : CPath m₀ a b),
      evalPathDeriv k X Y (ξ₁ + ξ₂) p = evalPathDeriv k X Y ξ₁ p + evalPathDeriv k X Y ξ₂ p := by
    intro a b p
    induction p with
    | nil => simp [evalPathDeriv]
    | cons α p' ih =>
      simp only [evalPathDeriv, ih, Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp]
      abel
  unfold evalPolyDeriv
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hpath p, smul_add]

lemma evalPolyDeriv_smul (X Y : CRep k m₀) (c : k) (ξ : CVariation k X Y) {u w : Vertex}
    (P : PathPoly k m₀ u w) :
    evalPolyDeriv k X Y (c • ξ) P = c • evalPolyDeriv k X Y ξ P := by
  have hpath : ∀ {a b : Vertex} (p : CPath m₀ a b),
      evalPathDeriv k X Y (c • ξ) p = c • evalPathDeriv k X Y ξ p := by
    intro a b p
    induction p with
    | nil => simp [evalPathDeriv]
    | cons α p' ih =>
      simp only [evalPathDeriv, ih, Pi.smul_apply, LinearMap.comp_smul, LinearMap.smul_comp, smul_add]
  unfold evalPolyDeriv
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hpath p, smul_comm]

lemma evalPolyDeriv_zero (X Y : CRep k m₀) {u w : Vertex} (P : PathPoly k m₀ u w) :
    evalPolyDeriv k X Y 0 P = 0 := by
  have h := evalPolyDeriv_smul k X Y 0 0 P
  simpa using h

lemma evalPolyDeriv_coboundary (X Y : CRep k m₀) (φ : CVertexMap k X Y) {u w : Vertex}
    (P : PathPoly k m₀ u w) :
    evalPolyDeriv k X Y (CVertexMap.coboundary k φ) P =
      (Y.evalPoly P).comp (φ u) - (φ w).comp (X.evalPoly P) := by
  have hpath : ∀ {a b : Vertex} (p : CPath m₀ a b),
      evalPathDeriv k X Y (CVertexMap.coboundary k φ) p =
        (Y.evalPath p).comp (φ a) - (φ b).comp (X.evalPath p) := by
    intro a b p
    induction p with
    | nil => simp [evalPathDeriv, CRep.evalPath]
    | cons α p' ih =>
      simp only [evalPathDeriv, CRep.evalPath, ih, CVertexMap.coboundary, LinearMap.comp_sub,
        LinearMap.sub_comp, LinearMap.comp_assoc]
      abel
  unfold evalPolyDeriv CRep.evalPoly
  ext x
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, map_sum, map_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp := LinearMap.congr_fun (hpath p) x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hp
  rw [hp, smul_sub]

/-- Upper-triangular block `CRep` built from `X`, `Y`, and an arrow variation `ξ : CVariation k X Y`. -/
def triangCRep (X Y : CRep k m₀) (ξ : CVariation k X Y) : CRep k m₀ where
  X v := Y.X v × X.X v
  arrowMap α :=
    { toFun := fun p ↦ (Y.arrowMap α p.1 + ξ α p.2, X.arrowMap α p.2)
      map_add' := fun p q ↦ by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
        · simp only [Prod.snd_add, map_add]
      map_smul' := fun c p ↦ by apply Prod.ext <;> simp [smul_add] }

lemma triangCRep_arrowMap_apply (X Y : CRep k m₀) (ξ : CVariation k X Y) {u w : Vertex}
    (α : CArrow m₀ u w) (p : Y.X u × X.X u) :
    (triangCRep k X Y ξ).arrowMap α p = (Y.arrowMap α p.1 + ξ α p.2, X.arrowMap α p.2) := rfl

lemma triangCRep_evalPoly (X Y : CRep k m₀) (ξ : CVariation k X Y) {u w : Vertex}
    (P : PathPoly k m₀ u w) (p : Y.X u × X.X u) :
    (triangCRep k X Y ξ).evalPoly P p =
      (Y.evalPoly P p.1 + evalPolyDeriv k X Y ξ P p.2, X.evalPoly P p.2) := by
  have hpath : ∀ {a b : Vertex} (q : CPath m₀ a b) (z : Y.X a × X.X a),
      (triangCRep k X Y ξ).evalPath q z =
        (Y.evalPath q z.1 + evalPathDeriv k X Y ξ q z.2, X.evalPath q z.2) := by
    intro a b q
    induction q with
    | nil => intro z; simp [CRep.evalPath, evalPathDeriv]; rfl
    | cons α q' ih =>
      intro z
      rw [CRep.evalPath]
      change (triangCRep k X Y ξ).arrowMap α ((triangCRep k X Y ξ).evalPath q' z) = _
      rw [ih z, triangCRep_arrowMap_apply]
      apply Prod.ext
      · rw [CRep.evalPath, evalPathDeriv]
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
        abel
      · simp only [CRep.evalPath, LinearMap.comp_apply]
  have hL : (triangCRep k X Y ξ).evalPoly P p =
      ∑ a ∈ P.support, P a • (Y.evalPath a p.1 + evalPathDeriv k X Y ξ a p.2, X.evalPath a p.2) := by
    let p' : (triangCRep k X Y ξ).X u := p
    change (∑ a ∈ P.support, P a • (triangCRep k X Y ξ).evalPath a) p' = _
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change P a • (triangCRep k X Y ξ).evalPath a p = _
    rw [hpath a p]; rfl
  have hR1 : Y.evalPoly P p.1 = ∑ a ∈ P.support, P a • Y.evalPath a p.1 := by
    simp [CRep.evalPoly, Finsupp.sum]
  have hR2 : evalPolyDeriv k X Y ξ P p.2 = ∑ a ∈ P.support, P a • evalPathDeriv k X Y ξ a p.2 := by
    simp [evalPolyDeriv, Finsupp.sum]
  have hR3 : X.evalPoly P p.2 = ∑ a ∈ P.support, P a • X.evalPath a p.2 := by
    simp [CRep.evalPoly, Finsupp.sum]
  rw [hL, hR1, hR2, hR3]
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_add, Finset.sum_add_distrib]
  · simp only [Prod.snd_sum, Prod.smul_snd]

/-- An arrow variation `ξ` between `A'`-representations `M, N` is an `A'`-1-cocycle iff
it annihilates every structural relation under `evalPolyDeriv`. -/
def A'Cocycle (M N : A'Rep k) : Submodule k (CVariation k M.toCRep N.toCRep) where
  carrier := { ξ | ∀ r : StructRel, evalPolyDeriv k M.toCRep N.toCRep ξ (structRelPoly k r) = 0 }
  add_mem' {a b} h₁ h₂ r := by
    have h := evalPolyDeriv_add k M.toCRep N.toCRep a b (structRelPoly k r)
    exact h.trans (by rw [h₁ r, h₂ r, add_zero])
  zero_mem' r := evalPolyDeriv_zero k M.toCRep N.toCRep _
  smul_mem' c a h r := by
    have hs := evalPolyDeriv_smul k M.toCRep N.toCRep c a (structRelPoly k r)
    exact hs.trans (by rw [h r, smul_zero])

/-- Coboundary map into `A'Cocycle M N`. -/
def A'VertexMap.coboundaryLM (M N : A'Rep k) :
    CVertexMap k M.toCRep N.toCRep →ₗ[k] A'Cocycle k M N where
  toFun φ := ⟨CVertexMap.coboundary k φ, fun r ↦ by
    rw [evalPolyDeriv_coboundary, M.struct_rel r, N.struct_rel r, LinearMap.zero_comp,
      LinearMap.comp_zero, sub_self]⟩
  map_add' φ₁ φ₂ := Subtype.ext ((CVertexMap.coboundaryLM k M.toCRep N.toCRep).map_add φ₁ φ₂)
  map_smul' c φ := Subtype.ext ((CVertexMap.coboundaryLM k M.toCRep N.toCRep).map_smul c φ)

/-- `Ext¹_C(X, Y)` for representations of the free quiver `CQuiver m₀`. -/
abbrev Ext1_C (X Y : CRep k m₀) : Type u :=
  CVariation k X Y ⧸ LinearMap.range (CVertexMap.coboundaryLM k X Y)

/-- `Ext¹_{A'}(M, N)` for representations of `A'`. -/
abbrev Ext1_A' (M N : A'Rep k) : Type u :=
  A'Cocycle k M N ⧸ LinearMap.range (A'VertexMap.coboundaryLM k M N)

/-- Raw linearized matrix substitution on arrow variations `CVariation k X Y → CVariation k (F' X) (F' Y)`. -/
noncomputable def F'_variationFun (X Y : CRep k m₀) (η : CVariation k X Y) :
    CVariation k (F'_obj k X).toCRep (F'_obj k Y).toCRep := fun {v w} α ↦
  (matrixLinearEquiv v w (L := X.X) (L' := Y.X) (m := m₀)).symm
    (fun i j γ β ↦ evalPolyDeriv k X Y η (substArrow k α i j γ β))

/-- Coordinates for an extension on a matrix diagram. -/
def matrixProd (X Y : CRep k m₀) (v : Vertex) :
    MatrixSpace m₀ (fun i ↦ Y.X i × X.X i) v ≃ₗ[k]
      MatrixSpace m₀ Y.X v × MatrixSpace m₀ X.X v where
  toFun g := (fun i α ↦ (g i α).1, fun i α ↦ (g i α).2)
  invFun p i α := (p.1 i α, p.2 i α)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A cocycle cuts out an extension satisfying all the structural relations. -/
def triangA'Rep {M N : A'Rep k} (ξ : A'Cocycle k M N) : A'Rep k where
  toCRep := triangCRep k M.toCRep N.toCRep ξ.val
  struct_rel r := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    rw [triangCRep_evalPoly, N.struct_rel r, M.struct_rel r, ξ.property r]
    simp only [LinearMap.zero_apply, add_zero]
    rfl

/-- Matrix substitution commutes with the two blocks of a triangular extension. -/
noncomputable def F'_triangIso (X Y : CRep k m₀) (η : CVariation k X Y) :
    CRepIso (F'_obj k (triangCRep k X Y η)).toCRep
      (triangCRep k (F'_obj k X).toCRep (F'_obj k Y).toCRep (F'_variationFun k X Y η)) :=
  { equiv := matrixProd k X Y
    comm := fun {v w} α ↦ by
      apply LinearMap.ext; intro g
      let g' : MatrixSpace m₀ (fun i ↦ Y.X i × X.X i) v := g
      apply Prod.ext <;> funext j β
      · change (∑ i : Vertex, ∑ γ : CoordIdx m₀ v i,
            (triangCRep k X Y η).evalPoly (substArrow k α i j γ β) (g' i γ) : Y.X j × X.X j).1 =
          (∑ i : Vertex, ∑ γ : CoordIdx m₀ v i,
            Y.evalPoly (substArrow k α i j γ β) (g' i γ).1) +
          (∑ i : Vertex, ∑ γ : CoordIdx m₀ v i,
            evalPolyDeriv k X Y η (substArrow k α i j γ β) (g' i γ).2)
        simp only [triangCRep_evalPoly, Prod.fst_sum, Finset.sum_add_distrib]
      · change (∑ i : Vertex, ∑ γ : CoordIdx m₀ v i,
            (triangCRep k X Y η).evalPoly (substArrow k α i j γ β) (g' i γ) : Y.X j × X.X j).2 =
          ∑ i : Vertex, ∑ γ : CoordIdx m₀ v i,
            X.evalPoly (substArrow k α i j γ β) (g' i γ).2
        simp only [triangCRep_evalPoly, Prod.snd_sum] }

lemma F'_variationFun_mem_cocycle (X Y : CRep k m₀) (η : CVariation k X Y) :
    (F'_variationFun k X Y η : CVariation k (F'_obj k X).toCRep (F'_obj k Y).toCRep) ∈
      A'Cocycle k (F'_obj k X) (F'_obj k Y) := by
  let hIso := F'_triangIso k X Y η
  intro r
  have hcomm := hIso.toHom.comm_evalPoly (structRelPoly k r)
  rw [(F'_obj k (triangCRep k X Y η)).struct_rel r, LinearMap.comp_zero] at hcomm
  apply LinearMap.ext; intro f
  let p0 : (triangCRep k (F'_obj k X).toCRep (F'_obj k Y).toCRep (F'_variationFun k X Y η)).X r.src := (0, f)
  have h0 := LinearMap.congr_fun hcomm ((hIso.equiv r.src).symm p0)
  simp only [LinearMap.zero_apply, LinearMap.comp_apply, CRepIso.toHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h0
  have h1 : (0 : (F'_obj k Y).X r.tgt × (F'_obj k X).X r.tgt) =
      (triangCRep k (F'_obj k X).toCRep (F'_obj k Y).toCRep (F'_variationFun k X Y η)).evalPoly
        (structRelPoly k r) (0, f) := h0
  rw [triangCRep_evalPoly] at h1
  have h2 := (congrArg Prod.fst h1).symm
  simp only [map_zero, zero_add] at h2
  exact h2

lemma F'_variationFun_apply (X Y : CRep k m₀) (η : CVariation k X Y)
    {v w : Vertex} (α : CArrow m₀ v w) (f : (F'_obj k X).X v) :
    (F'_variationFun k X Y η α) f =
      (fun j β ↦ ∑ i : Vertex, ∑ γ : CoordIdx m₀ v i,
        evalPolyDeriv k X Y η (substArrow k α i j γ β)
          ((f : MatrixSpace m₀ X.X v) i γ) : MatrixSpace m₀ Y.X w) := rfl

lemma F'_obj_X_add (Y : CRep k m₀) (w : Vertex) (g₁ g₂ : (F'_obj k Y).X w) (j : Vertex)
    (β : CoordIdx m₀ w j) : (g₁ + g₂) j β = g₁ j β + g₂ j β := rfl

lemma F'_obj_X_smul (Y : CRep k m₀) (w : Vertex) (c : k) (g : (F'_obj k Y).X w) (j : Vertex)
    (β : CoordIdx m₀ w j) : (c • g) j β = c • g j β := rfl

/-- Raw linearized matrix substitution as a linear map `CVariation k X Y →ₗ[k] CVariation k (F' X) (F' Y)`. -/
noncomputable def F'_variationFunLM (X Y : CRep k m₀) :
    CVariation k X Y →ₗ[k] CVariation k (F'_obj k X).toCRep (F'_obj k Y).toCRep where
  toFun := F'_variationFun k X Y
  map_add' η₁ η₂ := by
    funext v w α; apply LinearMap.ext; intro f
    simp only [Pi.add_apply, LinearMap.add_apply]
    funext j β
    rw [F'_obj_X_add, F'_variationFun_apply, F'_variationFun_apply, F'_variationFun_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    exact LinearMap.congr_fun (evalPolyDeriv_add k X Y η₁ η₂ (substArrow k α i j γ β))
      ((f : MatrixSpace m₀ X.X v) i γ)
  map_smul' c η := by
    funext v w α; apply LinearMap.ext; intro f
    simp only [RingHom.id_apply, Pi.smul_apply, LinearMap.smul_apply]
    funext j β
    rw [F'_obj_X_smul, F'_variationFun_apply, F'_variationFun_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    exact LinearMap.congr_fun (evalPolyDeriv_smul k X Y c η (substArrow k α i j γ β))
      ((f : MatrixSpace m₀ X.X v) i γ)

/-- Linearized matrix substitution on arrow variations `CVariation k X Y →ₗ[k] A'Cocycle k (F' X) (F' Y)`. -/
noncomputable def F'_variationLM (X Y : CRep k m₀) :
    CVariation k X Y →ₗ[k] A'Cocycle k (F'_obj k X) (F'_obj k Y) :=
  LinearMap.codRestrict (A'Cocycle k (F'_obj k X) (F'_obj k Y))
    (F'_variationFunLM k X Y) (F'_variationFun_mem_cocycle k X Y)

lemma F'_variationLM_val_apply (X Y : CRep k m₀) (η : CVariation k X Y)
    {v w : Vertex} (α : CArrow m₀ v w) :
    (F'_variationLM k X Y η).1 α = F'_variationFun k X Y η α := rfl

/-- The off-diagonal block of the multiplication law on the restriction to `K`. -/
lemma cocycle_restrict_K (X Y : CRep k m₀) (ξ : A'Cocycle k (F'_obj k X) (F'_obj k Y))
    {u v w : Vertex} (huv : level u < level v) (hvw : level v < level w)
    (e₂ : KUnit m₀ v w) (e₁ : KUnit m₀ u v) :
    KVariation.coboundary (k := k) (L := X.X) (L' := Y.X)
      (fun _ _ h e ↦ ξ.val (.kUnit h e)) u v w huv hvw e₂ e₁ = 0 := by
  let T := (triangA'Rep k ξ).toKRep
  have hc := T.map_comp huv hvw e₂ e₁
  refine sub_eq_zero.mpr ?_
  apply LinearMap.ext
  intro x
  have h := congrArg Prod.fst (LinearMap.congr_fun hc (0, x))
  change (F'_obj k Y).arrowMap (.kUnit hvw e₂)
    ((F'_obj k Y).arrowMap (.kUnit huv e₁) 0 + ξ.val (.kUnit huv e₁) x) +
    ξ.val (.kUnit hvw e₂) ((F'_obj k X).arrowMap (.kUnit huv e₁) x) = _ at h
  rw [map_zero, zero_add, F'_kUnit, F'_kUnit] at h
  cases he : e₂.comp? e₁ <;> rw [he] at h
  · exact h
  · rename_i e
    change _ = (F'_obj k Y).arrowMap (.kUnit (lt_trans huv hvw) e) 0 +
      ξ.val (.kUnit (lt_trans huv hvw) e) x at h
    rw [map_zero, zero_add] at h
    exact h

/-- A cocycle zero on `K` has the canonical product coordinates on `K`. -/
def triangKEquiv (X Y : CRep k m₀) (ξ : A'Cocycle k (F'_obj k X) (F'_obj k Y))
    (hξ : ∀ {v w : Vertex} (h : level v < level w) (e : KUnit m₀ v w), ξ.val (.kUnit h e) = 0) :
    KRepIso (matrixDiag k m₀ (fun i ↦ Y.X i × X.X i)) (triangA'Rep k ξ).toKRep where
  equiv := matrixProd k X Y
  comm h e := by
    apply LinearMap.ext
    intro g
    change matrixProd k X Y _ (matrixUnitMap (k := k) e g) =
      ((F'_obj k Y).arrowMap (.kUnit h e) ((matrixProd k X Y _ g).1) +
        ξ.val (.kUnit h e) ((matrixProd k X Y _ g).2),
        (F'_obj k X).arrowMap (.kUnit h e) ((matrixProd k X Y _ g).2))
    erw [hξ, LinearMap.zero_apply, add_zero, F'_kUnit, F'_kUnit]
    exact Prod.ext
      (LinearMap.congr_fun ((matrixDiagMap (m := m₀) (fun i ↦ LinearMap.fst k (Y.X i) (X.X i))).comm h e) g)
      (LinearMap.congr_fun ((matrixDiagMap (m := m₀) (fun i ↦ LinearMap.snd k (Y.X i) (X.X i))).comm h e) g)

section Blocks

variable (X Y : CRep k m₀)

private abbrev BlockArrows :=
  ∀ {v w}, CArrow m₀ v w → (Y.X v × X.X v) →ₗ[k] (Y.X w × X.X w)

private def IsLift (ξ : A'Cocycle k (F'_obj k X) (F'_obj k Y)) (A : BlockArrows k X Y) : Prop :=
  ∀ {v w} (α : CArrow m₀ v w),
    (matrixProd k X Y w).toLinearMap.comp
        ((F'_obj k ⟨fun i ↦ Y.X i × X.X i, fun {_ _} α ↦ A α⟩).arrowMap α) =
      ((triangA'Rep k ξ).arrowMap α).comp (matrixProd k X Y v).toLinearMap

/-- A single entry determines the off-diagonal block for every lift of a fixed
cocycle, and forces the two diagonal blocks and the zero lower block. -/
private lemma lift_entry (ξ : A'Cocycle k (F'_obj k X) (F'_obj k Y))
    {u w : Vertex} (α : CArrow m₀ u w) :
    ∃ d : X.X u → Y.X w, ∀ A : BlockArrows k X Y, IsLift k X Y ξ A →
      ∀ p : Y.X u × X.X u, A α p = (Y.arrowMap α p.1 + d p.2, X.arrowMap α p.2) := by
  obtain ⟨y, h₁, h₂, he⟩ := exists_arrow_entry k α
  let c₁ : CoordIdx m₀ (.line ⟨0, by decide⟩) u := .common h₁
  let c₂ : CoordIdx m₀ (.line ⟨1, by decide⟩) w := .common h₂
  let γ := CArrow.step (m := m₀) ⟨0, by decide⟩ y rfl rfl
  refine ⟨fun x ↦ ξ.val γ (MatrixSpace.single (k := k) _ u c₁ x) w c₂, ?_⟩
  intro A hA p
  let Z : CRep k m₀ := ⟨fun i ↦ Y.X i × X.X i, fun {_ _} α ↦ A α⟩
  let g := MatrixSpace.single (L := Z.X) (k := k) _ u c₁ p
  have h := LinearMap.congr_fun (hA γ) g
  have hp : matrixProd k X Y _ g =
      (MatrixSpace.single (k := k) _ u c₁ p.1, MatrixSpace.single (k := k) _ u c₁ p.2) :=
    Prod.ext
      (matrixDiagMap_single k (fun i ↦ LinearMap.fst k (Y.X i) (X.X i)) _ u c₁ p)
      (matrixDiagMap_single k (fun i ↦ LinearMap.snd k (Y.X i) (X.X i)) _ u c₁ p)
  change matrixProd k X Y _ ((F'_obj k Z).arrowMap γ g) =
    (triangA'Rep k ξ).arrowMap γ (matrixProd k X Y _ g) at h
  erw [hp] at h
  have hentry (R : CRep k m₀) (a : R.X u) :
      (F'_obj k R).arrowMap γ (MatrixSpace.single (k := k) _ u c₁ a) w c₂ = R.arrowMap α a := by
    simpa only [he, CRep.evalPoly_ofArrow] using F'_obj_step0_single k R y u w h₁ h₂ a
  have h' := congrArg (fun q ↦ (q.1 w c₂, q.2 w c₂)) h
  change (F'_obj k Z).arrowMap γ (MatrixSpace.single (k := k) _ u c₁ p) w c₂ =
    ((F'_obj k Y).arrowMap γ (MatrixSpace.single (k := k) _ u c₁ p.1) w c₂ +
      ξ.val γ (MatrixSpace.single (k := k) _ u c₁ p.2) w c₂,
      (F'_obj k X).arrowMap γ (MatrixSpace.single (k := k) _ u c₁ p.2) w c₂) at h'
  erw [hentry, hentry, hentry] at h'
  exact h'


private lemma canonical_lift (η : CVariation k X Y) :
    IsLift k X Y (F'_variationLM k X Y η) (triangCRep k X Y η).arrowMap :=
  fun {_ _} α ↦ (F'_triangIso k X Y η).comm α

lemma F'_variation_injective : Function.Injective (F'_variationLM k X Y) := by
  intro η θ h
  have hθ : IsLift k X Y (F'_variationLM k X Y θ) (triangCRep k X Y θ).arrowMap := canonical_lift k X Y θ
  rw [← h] at hθ
  funext u w α
  obtain ⟨d, hd⟩ := lift_entry k X Y (F'_variationLM k X Y η) α
  apply LinearMap.ext
  intro x
  have h₁ := congrArg Prod.fst (hd _ (canonical_lift k X Y η) (0, x))
  have h₂ := congrArg Prod.fst (hd _ hθ (0, x))
  exact add_left_cancel (show Y.arrowMap α 0 + η α x = Y.arrowMap α 0 + θ α x from h₁.trans h₂.symm)

/-- The essential image on variations consists of the cocycles vanishing on
the matrix subquiver. Recognition respects the chosen splitting there. -/
lemma exists_variation_of_zero_restriction (ξ : A'Cocycle k (F'_obj k X) (F'_obj k Y))
    (hξ : ∀ {v w : Vertex} (h : level v < level w) (e : KUnit m₀ v w), ξ.val (.kUnit h e) = 0) :
    ∃ η : CVariation k X Y, F'_variationLM k X Y η = ξ := by
  obtain ⟨A, hA⟩ := lift_matrixDiag k (triangA'Rep k ξ) (triangKEquiv k X Y ξ hξ)
  have hl : IsLift k X Y ξ A := fun {_ _} α ↦ hA α
  let η : CVariation k X Y := fun {v w} α ↦
    (LinearMap.fst k (Y.X w) (X.X w)).comp ((A α).comp (LinearMap.inr k (Y.X v) (X.X v)))
  have ha : @A = @(triangCRep k X Y η).arrowMap := by
    funext u w α
    obtain ⟨d, hd⟩ := lift_entry k X Y ξ α
    apply LinearMap.ext
    intro p
    have hη := congrArg Prod.fst (hd _ hl (0, p.2))
    change η α p.2 = Y.arrowMap α 0 + d p.2 at hη
    rw [map_zero, zero_add] at hη
    rw [hd _ hl, ← hη]; rfl
  refine ⟨η, Subtype.ext ?_⟩
  rw [ha] at hl
  funext v w α
  apply LinearMap.ext
  intro g
  have h := LinearMap.congr_fun ((canonical_lift k X Y η α).symm.trans (hl α))
    (fun i β ↦ (0, g i β))
  exact add_left_cancel (show (F'_obj k Y).arrowMap α 0 + (F'_variationLM k X Y η).val α g =
    (F'_obj k Y).arrowMap α 0 + ξ.val α g from congrArg Prod.fst h)

end Blocks

/-- **Isomorphism on `Ext¹`:** `F'` induces a `k`-linear isomorphism
`Ext1_C k X Y ≃ₗ[k] Ext1_A' k (F'_obj k X) (F'_obj k Y)` (in arbitrary dimensions). -/
noncomputable def F'_ext1Equiv (X Y : CRep k m₀) :
    Ext1_C k X Y ≃ₗ[k] Ext1_A' k (F'_obj k X) (F'_obj k Y) := by
  -- Helper: F'_variationLM commutes with coboundaries
  have hCob : ∀ ψ : CVertexMap k X Y,
      F'_variationLM k X Y (CVertexMap.coboundary k ψ) =
        A'VertexMap.coboundaryLM k (F'_obj k X) (F'_obj k Y)
          (fun v ↦ (matrixDiagMap (k := k) (m := m₀) ψ).toFun v) := by
    intro ψ
    apply Subtype.ext
    funext v w α
    apply LinearMap.ext; intro f
    rw [F'_variationLM_val_apply, F'_variationFun_apply]
    funext j β
    have hR : ((A'VertexMap.coboundaryLM k (F'_obj k X) (F'_obj k Y)
        (fun v ↦ (matrixDiagMap (k := k) (m := m₀) ψ).toFun v)).1 α f) j β =
      (∑ i : Vertex, ∑ γ : CoordIdx m₀ v i,
        Y.evalPoly (substArrow k α i j γ β) (ψ i (f i γ))) -
      ψ j (∑ i : Vertex, ∑ γ : CoordIdx m₀ v i,
        X.evalPoly (substArrow k α i j γ β) (f i γ)) := rfl
    rw [hR]
    simp only [evalPolyDeriv_coboundary, LinearMap.sub_apply, LinearMap.comp_apply,
      Finset.sum_sub_distrib, map_sum]
  -- Helper: F'_variationLM vanishes on K-arrows
  have hKZero : ∀ (η : CVariation k X Y) {v w : Vertex} (hvw : level v < level w) (e : KUnit m₀ v w),
      (F'_variationLM k X Y η).1 (CArrow.kUnit hvw e) = 0 := by
    intro η v w hvw e
    apply LinearMap.ext; intro f
    rw [F'_variationLM_val_apply, F'_variationFun_apply]
    funext j β
    dsimp only [substArrow, LinearMap.zero_apply, Pi.zero_apply]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro γ _
    unfold kUnitPathMat
    split_ifs with h1 h2 h3
    · subst h1; subst h2
      simp [evalPolyDeriv, PathPoly.one, evalPathDeriv]
    · simp [evalPolyDeriv]
    · simp [evalPolyDeriv]
    · simp [evalPolyDeriv]
  -- Descend F'_variationLM to the quotient Ext1_C →ₗ[k] Ext1_A'
  let mapQ : Ext1_C k X Y →ₗ[k] Ext1_A' k (F'_obj k X) (F'_obj k Y) :=
    Submodule.mapQ _ _ (F'_variationLM k X Y) (by
      rintro _ ⟨ψ, rfl⟩
      rw [Submodule.mem_comap]
      change F'_variationLM k X Y (CVertexMap.coboundary k ψ) ∈ _
      rw [hCob ψ]
      exact LinearMap.mem_range_self _ _)
  -- Prove bijectivity of mapQ
  have hBij : Function.Bijective mapQ := by
    constructor
    · -- Injective
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      rcases hz with ⟨φ, hφ⟩
      -- φ intertwines K-arrows since F'_variationLM vanishes on K-arrows!
      let φK : KRepHom (matrixDiag k m₀ X.X) (matrixDiag k m₀ Y.X) :=
        { toFun := φ
          comm := fun hvw e ↦ by
            have hk : ((F'_obj k Y).arrowMap (CArrow.kUnit hvw e)).comp (φ _) -
                (φ _).comp ((F'_obj k X).arrowMap (CArrow.kUnit hvw e)) = 0 := by
              have h0 := congrFun (congrFun (congrFun (congrArg Subtype.val hφ) _) _) (CArrow.kUnit hvw e)
              rw [hKZero η hvw e] at h0
              exact h0
            rw [F'_kUnit, F'_kUnit] at hk
            exact (sub_eq_zero.mp hk).symm }
      let ψ : CVertexMap k X Y := matrixDiag_fullFaithful k m₀ X.X Y.X φK
      have hψ : ∀ v, φ v = (matrixDiagMap (k := k) (m := m₀) ψ).toFun v := fun v ↦ by
        have h := (matrixDiag_fullFaithful k m₀ X.X Y.X).symm_apply_apply φK
        exact congrArg (fun g : KRepHom _ _ ↦ g.toFun v) h.symm
      have hφ' : F'_variationLM k X Y η = F'_variationLM k X Y (CVertexMap.coboundary k ψ) := by
        rw [hCob ψ, ← hφ]
        apply Subtype.ext; funext v w α; simp [A'VertexMap.coboundaryLM, CVertexMap.coboundary, hψ]
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨ψ, (F'_variation_injective k X Y hφ').symm⟩
    · intro z
      obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      -- Subtract a coboundary to make the extension split in the given coordinates on K.
      let ξK : KVariation k m₀ X.X Y.X := fun _ _ h e ↦ ξ.val (.kUnit h e)
      obtain ⟨φ, hφ⟩ := exists_vertexMap_of_K_cocycle₁ m₀_pos ξK (cocycle_restrict_K k X Y ξ)
      let ξ' := ξ - A'VertexMap.coboundaryLM k (F'_obj k X) (F'_obj k Y) φ
      have hξ' : ∀ {v w : Vertex} (h : level v < level w) (e : KUnit m₀ v w),
          ξ'.val (.kUnit h e) = 0 := by
        intro v w h e
        let f : CVertexMap k (F'_obj k X).toCRep (F'_obj k Y).toCRep := φ
        change ξ.val (.kUnit h e) - (((F'_obj k Y).arrowMap (.kUnit h e)).comp (f v) -
          (f w).comp ((F'_obj k X).arrowMap (.kUnit h e))) = 0
        rw [F'_kUnit, F'_kUnit, sub_eq_zero]
        exact (congrFun (congrFun (congrFun (congrFun hφ v) w) h) e).symm
      obtain ⟨η, hη⟩ := exists_variation_of_zero_restriction k X Y ξ' hξ'
      refine ⟨Submodule.Quotient.mk η, ?_⟩
      rw [Submodule.mapQ_apply, hη, Submodule.Quotient.eq]
      simpa [ξ'] using Submodule.neg_mem _ (LinearMap.mem_range_self
        (A'VertexMap.coboundaryLM k (F'_obj k X) (F'_obj k Y)) φ)
  exact LinearEquiv.ofBijective mapQ hBij

/-- The first extension equivalence is induced by substitution on arrow variations. -/
theorem F'_ext1Equiv_mk (X Y : CRep k m₀) (η : CVariation k X Y) :
    F'_ext1Equiv k X Y (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk (F'_variationLM k X Y η) := rfl

end Extensions
end GorensteinSymmetry.Part1
