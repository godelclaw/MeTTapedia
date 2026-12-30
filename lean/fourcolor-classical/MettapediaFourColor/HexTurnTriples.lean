import MettapediaFourColor.HexTurnSheetCount

/-!
# A spherical tiling by disjoint triangles of degree five
-/
namespace FourColor.HexTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop}
  {x y z a b c i j k : V} {l : V → F2}

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (rot : SimpleGraphDartRotation.Data G) (sph : SphericalSixStarSupply.Sphere G rot)
include sph

/-- Only the total spherical count is needed. There is no separate
size, matching or shade hypothesis on either side of the tiling. -/
theorem all_matches (deg : ∀ x, D x → G.degree x = 5)
    (link : ∀ x, Link G x) (tr : Triples G D) (cov : Covered G D) :
    ∃ t, Matches G D t := by
  have inside : ∀ x, D x → Link G x := fun x _ => link x
  have packed := packed_of_triples deg inside tr
  obtain ⟨p⟩ := Net.panels packed
  obtain ⟨_,s⟩ := gradient rot sph packed cov
  obtain ⟨a,b⟩ := p.names s
  obtain ⟨u,v⟩ := p.distinct s inside
  exact (p.includes s inside).joint (p.paired s link cov) u v
    (p.tied s rot sph a) (p.tied s rot sph b) (p.count s rot sph deg link)

/-- Every triangle, including any separating triangle, meets the marks. -/
theorem tiled_field (deg : ∀ x, D x → G.degree x = 5)
    (link : ∀ x, Link G x) (tr : Triples G D) (cov : Covered G D) :
    ∃ (l t : V → F2) (p : V → Paint),
      Level G D l ∧ Outside D l t p ∧ Proper G p := by
  obtain ⟨t,m⟩ := all_matches rot sph deg link tr cov
  obtain ⟨l,p,h,q,r⟩ := fill rot sph
    (packed_of_triples deg (fun x _ => link x) tr) cov m
  exact ⟨l,t,p,h,q,r⟩

theorem tiled_colourable (deg : ∀ x, D x → G.degree x = 5)
    (link : ∀ x, Link G x) (tr : Triples G D) (cov : Covered G D) :
    G.Colorable 4 := by
  obtain ⟨_,_,_,_,_,a⟩ := tiled_field rot sph deg link tr cov
  exact a.four

theorem all_degree_five_triples (link : ∀ x, Link G x)
    (tr : Triples G (fun x => G.degree x = 5))
    (cov : Covered G (fun x => G.degree x = 5)) :
    G.Colorable 4 :=
  tiled_colourable rot sph (fun _ h => h) link tr cov

end
end FourColor.HexTurn
