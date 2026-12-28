import MettapediaFourColor.StraightPoleShareSlot

/-!
# What lies on each side of a shared hexagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}


/-- The other tip is a second bare pentagon. -/
def TwinSide (G : SimpleGraph W) [G.LocallyFinite] (p z r : W) : Prop :=
  ∃ q, BareFive G q ∧ p ≠ q ∧ G.Adj z q ∧ G.Adj r q

def HighSide (G : SimpleGraph W) [G.LocallyFinite] (z r : W) : Prop :=
  ∃ a, 7 ≤ G.degree a ∧ G.Adj z a ∧ G.Adj r a

omit [Fintype W] in
theorem TwinSide.swap (h : TwinSide G p z r) : TwinSide G p r z := by
  obtain ⟨q,f,e,h,k⟩ := h
  exact ⟨q,f,e,k,h⟩

include geo in
theorem paired_tips (cov : Covered G) (hp : BareFive G p) (pz : G.Adj p z)
    (hq : BareFive G q) (ne : p ≠ q) (zq : G.Adj z q)
    (za : G.Adj z a) (ha : 7 ≤ G.degree a) :
    ∃ r d, G.Adj p r ∧ G.Adj z r ∧ G.Adj r q ∧ ¬G.Adj r a ∧
      G.Adj p d ∧ G.Adj z d ∧ G.Adj d a ∧
      ∀ t, G.Adj z t → G.Adj p t → G.Adj t q → t = r := by
  have dp := hp.1
  have dq := hq.1
  have miss : ¬G.Adj p q := by
    intro e
    have := bare_hex geo cov dp hp.2 e
    omega
  obtain ⟨r,d,zr,pr,qr,ar,zd,pd,ad,_,u⟩ := hidden_pair geo
    (bare_hex geo cov dp hp.2 pz) za pz.symm zq
    (by rintro rfl; omega) (by rintro rfl; omega) ne
    (fun e => hp.2 ⟨_,e.symm,ha⟩) (fun e => hq.2 ⟨_,e.symm,ha⟩) miss
  exact ⟨r,d,pr,zr,qr.symm,fun h => ar h.symm,pd,zd,ad.symm,
    fun t e f g => u t e f g.symm⟩

include geo in
theorem not_high_side (cov : Covered G) (hp : BareFive G p)
    (pz : G.Adj p z) (pr : G.Adj p r) (zr : G.Adj z r)
    (pair : TwinSide G p z r) : ¬HighSide G z r := by
  obtain ⟨q,hq,ne,zq,rq⟩ := pair
  rintro ⟨a,ha,za,ra⟩
  obtain ⟨t,_,_,_,_,ta,_,_,_,u⟩ := paired_tips geo cov hp pz hq ne zq za ha
  exact ta (u r zr pr rq ▸ ra)

include geo in
theorem high_opposite (cov : Covered G) (hp : BareFive G p) (pz : G.Adj p z)
    (pr : G.Adj p r) (zr : G.Adj z r) (pair : TwinSide G p z r)
    (other : ∀ t, G.Adj p t → G.Adj z t → t = r ∨ t = u) :
    HighSide G z u := by
  obtain ⟨q,hq,ne,zq,rq⟩ := pair
  obtain ⟨a,za,ha⟩ := sees cov hp.1 hp.2 pz
  obtain ⟨t,d,_,_,_,ta,pd,zd,da,v⟩ := paired_tips geo cov hp pz hq ne zq za ha.1
  have du := (other d pd zd).resolve_left (fun dr => ta ((dr.trans (v r zr pr rq)) ▸ da))
  exact ⟨a,ha.1,za,du ▸ da⟩

end
end FourColor.Augment.Local.Straight.Surround
