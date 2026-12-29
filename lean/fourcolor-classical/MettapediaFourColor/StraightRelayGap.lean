import MettapediaFourColor.StraightBareCount

/-! # Passing a charge between opposite large neighbours of a six -/

namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Dual.Moment Port.Wheel.Parallel ExceptionalCoreCollision
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y z a b c e t p q r s : W} [Fintype W]
  (geo : WheelGeometricDomain.Data R) (h : StripRules R)

namespace Relay

def Separate (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃p q⦄, G.degree p = 5 → G.degree q = 5 → G.Adj p q → False

def Private (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  G.degree p = 5 ∧ ¬JointAt G p

/-- At p the side through z is available if neither z nor
the other corner across pz is a five. -/
def OpenSide (G : SimpleGraph W) [G.LocallyFinite] (p z : W) :=
  Private G p ∧ G.degree z ≠ 5 ∧
    ∀ ⦃t⦄, G.Adj p t → G.Adj z t → G.degree t ≠ 5

/-- Two private fives surround the source a on the six z. The
opposite vertex b has two clear flanks, each next to a private five. -/
structure Pass (G : SimpleGraph W) [G.LocallyFinite] (a b z : W) : Prop where
  src : 7 ≤ G.degree a
  dst : 7 ≤ G.degree b
  diff : a ≠ b
  middle : G.degree z = 6
  left : G.Adj z a
  right : G.Adj z b
  fromFive : ∃ p, G.Adj z p ∧ G.Adj a p ∧ Private G p
  sources : ∀ ⦃p⦄, G.Adj z p → G.degree p = 5 → G.Adj a p ∧ Private G p
  ends : ∀ ⦃t⦄, G.Adj z t → 7 ≤ G.degree t → t = a ∨ t = b
  next : ∀ ⦃t⦄, G.Adj z t → G.Adj b t → G.degree t = 6 ∧ ¬G.Adj a t ∧
    ∃ p, G.Adj t p ∧ G.Adj a p ∧ Private G p

omit [Fintype W] in
theorem Private.sole (v : Private G p) (h₁ : 7 ≤ G.degree a) (h₂ : 7 ≤ G.degree b)
    (l : G.Adj a p) (r : G.Adj b p) : a = b :=
  by_contra fun neq => v.2 ⟨_,_,neq,l.symm,h₁,r.symm,h₂⟩

include geo
omit [Fintype W] in
theorem directed {l : Fin 6 → W} (o : RimAt R z l)
    (size : G.degree z = 6) (big : 7 ≤ G.degree (l 0))
    (p₁ : OpenSide G (l 1) z) (p₅ : OpenSide G (l 5) z) (shared : JointAt G z) :
    Pass G (l 0) (l 3) z := by
  obtain ⟨p₁,_,c₁⟩ := p₁
  obtain ⟨p₅,_,c₅⟩ := p₅
  have t := geo.triangular
  have a1 : G.Adj (l 0) (l 1) := o.edge t 0
  have a5 : G.Adj (l 0) (l 5) := (o.edge t 5).symm
  have y1 : G.Adj (l 2) (l 1) := (o.edge t 1).symm
  have y5 : G.Adj (l 4) (l 5) := o.edge t 4
  have d2 : G.degree (l 2) = 6 := by
    have := geo.minimum_degree (l 2)
    have low := low_at p₁.2 big a1.symm y1.symm (o.dist.ne (by decide))
    have no : G.degree (l 2) ≠ 5 := c₁ y1.symm (o.spoke 2)
    omega
  have d4 : G.degree (l 4) = 6 := by
    have := geo.minimum_degree (l 4)
    have low := low_at p₅.2 big a5.symm y5.symm (o.dist.ne (by decide))
    have no : G.degree (l 4) ≠ 5 := c₅ y5.symm (o.spoke 4)
    omega
  have ends (c) (e : G.Adj z c) (d : 7 ≤ G.degree c) : c = l 0 ∨ c = l 3 := by
    obtain ⟨i,rfl⟩ := o.covers e
    fin_cases i <;> simp [p₁.1,p₅.1,d2,d4] at d ⊢
  have b3 : 7 ≤ G.degree (l 3) := by
    obtain ⟨u,v,n,m,du,k,dv⟩ := shared
    rcases ends u m du with l|l
    · rcases ends v k dv with r|r
      · exact (n (l.trans r.symm)).elim
      exact r ▸ dv
    exact l ▸ du
  refine ⟨big,b3,o.dist.ne (by decide),size,o.spoke 0,o.spoke 3,⟨_,o.spoke 1,a1,p₁⟩,
    ?_,ends,?_⟩
  · intro p zp d
    obtain ⟨i,rfl⟩ := o.covers zp
    fin_cases i
    · change G.degree (l 0) = 5 at d; omega
    · exact ⟨a1,p₁⟩
    · change G.degree (l 2) = 5 at d; omega
    · change G.degree (l 3) = 5 at d; omega
    · change G.degree (l 4) = 5 at d; omega
    · exact ⟨a5,p₅⟩
  intro u zu bu
  obtain ⟨i,rfl⟩ := o.covers zu
  have eq : i = 2 ∨ i = 4 := by
    by_contra! h
    exact o.no_chord geo 3 i (Ne.symm h.2) (by revert h; fin_cases i <;> decide) bu
  rcases eq with rfl|rfl
  · exact ⟨d2,o.no_chord geo 0 2 (by decide) (by decide),_,y1,a1,p₁⟩
  exact ⟨d4,o.no_chord geo 0 4 (by decide) (by decide),_,y5,a5,p₅⟩

include h in
theorem send (high : 7 ≤ G.degree a) (az : G.Adj a z)
    (dz : G.degree z = 6) (ap : G.Adj a p) (aq : G.Adj a q)
    (zp : G.Adj z p) (zq : G.Adj z q) (ne : p ≠ q) (hp : OpenSide G p z) (hq : OpenSide G q z) :
    ∃ b, Pass G a b z := by
  have both := h.guard high ap az aq zp zq ne hp.1.1 dz.le hq.1.1
  obtain ⟨l,o,rfl⟩ := RimAt.around geo dz az.symm
  have atEnd {t} (zt : G.Adj z t) (ht : G.Adj (l 0) t) : t = l 1 ∨ t = l 5 := by
    obtain ⟨i,rfl⟩ := o.covers zt
    have r : i = 1 ∨ i = 5 := by
      by_contra! f
      exact o.no_chord geo 0 i (Ne.symm f.1) (by revert f; fin_cases i <;> decide) ht
    rcases r with rfl|rfl <;> simp
  refine ⟨l 3,directed geo o dz high ?_ ?_ both⟩
  · rcases atEnd zp ap with rfl|rfl
    · exact hp
    rcases atEnd zq aq with rfl|rfl
    · exact hq
    exact (ne rfl).elim
  rcases atEnd zq aq with rfl|rfl
  · rcases atEnd zp ap with rfl|rfl
    · exact (ne rfl).elim
    exact hp
  exact hq

end Relay
end
end FourColor.Augment.Local.Straight.Surround
