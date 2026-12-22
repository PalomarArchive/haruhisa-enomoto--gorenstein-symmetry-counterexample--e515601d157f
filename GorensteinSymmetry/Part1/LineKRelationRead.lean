module

public import GorensteinSymmetry.Part1.LineKProductRead

/-! # Classifying the recovered values of ordinary matrix-unit products -/

public noncomputable section

namespace GorensteinSymmetry.Part1

universe u

set_option maxRecDepth 12000

variable (k : Type u) [Field k]
variable {X Y : ARep k} {Φ : ARelAssign k (F_obj k X).toCRep (F_obj k Y).toCRep}

/-- Read an ordinary pair of composable matrix units in its test family. -/
@[expose] def readKPair : (c₁ c₂ : KUnitClass) → c₁.tgt = c₂.src → X.X c₁.src →ₗ[k] Y.X c₂.tgt
  | .scalar s₁, .scalar s₂, h =>
      readKProduct k (Φ := Φ) (.dd s₂ s₁ h) (posZero m₀_pos) (posZero m₀_pos)
  | .scalar s, .inFam f a, h =>
      readKProduct k (Φ := Φ) (.b_d f s h) (hIdxEquivPos m₀ a) (posZero m₀_pos)
  | .outFam f a, .scalar s, h =>
      readKProduct k (Φ := Φ) (.d_c s f h) (posZero m₀_pos) (hIdxEquivPos m₀ a)
  | .inFam f a, .outFam c b, h =>
      readKProduct k (Φ := Φ) (.c_b c f (Vertex.line.inj h)) (hIdxEquivPos m₀ a) (hIdxEquivPos m₀ b)
  | .scalar (.extraIn v a), .outFam f b, h =>
      readKProduct k (Φ := Φ) (.c_exIn f v a (Vertex.line.inj h)) (posZero m₀_pos) (hIdxEquivPos m₀ b)
  | .inFam f a, .scalar (.extraOut b w), h =>
      readKProduct k (Φ := Φ) (.exOut_b b w f (Vertex.line.inj h)) (hIdxEquivPos m₀ a) (posZero m₀_pos)
  | .scalar (.outside _ w _ _ _ _), .outFam f _, h => by
      have hw := w.2
      change w.1 = .line f.a at h
      rw [h] at hw
      simp [Vertex.isOutside, Vertex.isLine] at hw
  | .scalar (.extraOut _ w), .outFam f _, h => by
      exfalso
      change w.1 = .line f.a at h
      rcases w.2 with hw | hw <;> rw [hw] at h <;> cases h
  | .inFam f _, .scalar (.outside v _ _ _ _ _), h => by
      have hv := v.2
      change .line f.a = v.1 at h
      rw [← h] at hv
      simp [Vertex.isOutside, Vertex.isLine] at hv
  | .inFam f _, .scalar (.extraIn v _), h => by
      exfalso
      change .line f.a = v.1 at h
      rcases v.2 with hv | hv <;> rw [hv] at h <;> cases h
  | .inFam f _, .inFam g _, h => by
      exfalso
      change .line f.a = g.base.v.1 at h
      rcases g.base.v.2 with hg | hg <;> rw [hg] at h <;> cases h
  | .outFam f _, .inFam g _, h => by
      exfalso
      change f.base.w.1 = g.base.v.1 at h
      rcases f.base.w.2 with hf | hf <;> rcases g.base.v.2 with hg | hg <;> rw [hf, hg] at h <;> cases h
  | .outFam f _, .outFam g _, h => by
      exfalso
      change f.base.w.1 = .line g.a at h
      rcases f.base.w.2 with hf | hf <;> rw [hf] at h <;> cases h

/-- The recovered map assigned to a matrix-unit product relation. -/
@[expose] def readKComp {v₀ v₁ v₂ : Vertex} (h₁ : v₀.level < v₁.level) (h₂ : v₁.level < v₂.level)
    (e₂ : KUnit m₀ v₁ v₂) (e₁ : KUnit m₀ v₀ v₁) : X.X v₀ →ₗ[k] Y.X v₂ :=
  let c₁ := KUnitClass.ofKUnit h₁ e₁
  let c₂ := KUnitClass.ofKUnit h₂ e₂
  let h := (KUnitClass.ofKUnit_tgt h₁ e₁).trans (KUnitClass.ofKUnit_src h₂ e₂).symm
  KUnitClass.ofKUnit_src h₁ e₁ ▸ KUnitClass.ofKUnit_tgt h₂ e₂ ▸ readKPair k (Φ := Φ) c₁ c₂ h

private theorem KUnitClass.ofKUnit_castTarget {i j v : Vertex} (h : j = v)
    (hlt : i.level < j.level) (e : KUnit m₀ i j) :
    ofKUnit (h ▸ hlt) (h ▸ e) = ofKUnit hlt e := by
  cases h
  rfl

/-- Reading the product of already classified units uses the original
classes, independently of endpoint transports. -/
theorem readKComp_of_pair (c₁ c₂ : KUnitClass) (h : c₁.tgt = c₂.src) :
    readKComp k (Φ := Φ) (h ▸ c₁.level_lt) c₂.level_lt c₂.toKUnit (h ▸ c₁.toKUnit) =
      readKPair k (Φ := Φ) c₁ c₂ h := by
  have transport (d₁ d₂ : KUnitClass) (hs : d₁.src = c₁.src) (ht : d₂.tgt = c₂.tgt) (hm : d₁.tgt = d₂.src)
      (he₁ : d₁ = c₁) (he₂ : d₂ = c₂) :
      (hs ▸ ht ▸ readKPair k (Φ := Φ) d₁ d₂ hm) = readKPair k (Φ := Φ) c₁ c₂ h := by
    subst d₁ d₂
    rfl
  unfold readKComp
  apply transport
  · exact (KUnitClass.ofKUnit_castTarget h c₁.level_lt c₁.toKUnit).trans (KUnitClass.of_toKUnit c₁)
  · exact KUnitClass.of_toKUnit c₂

end GorensteinSymmetry.Part1
