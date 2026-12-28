import MettapediaFourColor.StraightPoleDiameter

/-!
# The far endpoints at two consecutive single sites have a common neighbour
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

/-- Two hexagons on a pentagon lead to two large vertices via
a common outer face. The order refers to the same edge zt. -/
def CrossPair (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∃ z t y a b, G.Adj p z ∧ G.Adj p t ∧ G.Adj z t ∧
    G.degree z = 6 ∧ G.degree t = 6 ∧
    G.Adj z y ∧ G.Adj t y ∧ y ≠ p ∧
    G.Adj z a ∧ G.Adj t b ∧ G.Adj y a ∧ G.Adj y b ∧
    7 ≤ G.degree a ∧ 7 ≤ G.degree b ∧ a ≠ b

include geo in
theorem cross_of_alone (cover : Covered G)
    (five : G.degree p = 5) (bare : ¬Touch G p)
    (pair : ∃ z t, G.Adj p z ∧ G.Adj p t ∧ G.Adj z t ∧ AloneAt G p z ∧ AloneAt G p t) :
    CrossPair G p := by
  obtain ⟨z,t,pz,pt,zt,l,r⟩ := pair
  obtain ⟨a,za,ha⟩ := sees cover five bare pz
  obtain ⟨b,tb,hb⟩ := sees cover five bare pt
  obtain ⟨dz,⟨y,zy,ty,off⟩,s⟩ := diameter_site geo (le_of_not_gt (fun h => bare ⟨_,pz,h⟩))
    pz ha.2.1 za ha.2.2.1
    (fun y py zy ya => l y py zy _ za ya ha.1) pt zt
  obtain ⟨dt,_,u⟩ := diameter_site geo (le_of_not_gt (fun h => bare ⟨_,pt,h⟩))
    pt hb.2.1 tb hb.2.2.1
    (fun y py ty yb => r y py ty _ tb yb hb.1) pz zt.symm
  exact ⟨z,t,y,a,b,pz,pt,zt,dz,dt,zy,ty,off,za,tb,s _ zy ty off,u _ ty zy off,
    ha.1,hb.1,fun e => l _ pt zt _ za (e.symm ▸ tb) ha.1⟩

include geo in
theorem cross_pair (cover : Covered G) (free : NoTriangle G)
    (five : G.degree p = 5) (bare : ¬Touch G p) : CrossPair G p :=
  cross_of_alone geo cover five bare (alone_pair geo cover free five bare)

/-- Distinct large vertices have disjoint open neighbourhoods. -/
def SeparateStars (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃a b y⦄, 7 ≤ G.degree a → 7 ≤ G.degree b → G.Adj y a → G.Adj y b → a = b

omit [Finite W] in
theorem SeparateStars.no_cross (sep : SeparateStars G) : ¬CrossPair G p := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ya,yb,ha,hb,ab⟩
  exact ab (sep ha hb ya yb)

end
end FourColor.Augment.Local.Straight.Surround
