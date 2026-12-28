import MettapediaFourColor.StraightPoleAllFringe

/-!
# Start an exterior whenever at most three sevens can block the frontier
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood Port.Height Port.Wheel Port.Dual Port

variable [Fintype W] {U : Finset W} {a b c d i j : W}


attribute [local instance] Classical.propDecidable

theorem three_field {Y : Finset W} (surf : Surface G) (side : Flood.Sides G)
    (wide : Broad G Y) (hole : ∃ i j, i ∉ Y ∧ j ∉ Y ∧ i ≠ j ∧ ¬G.Adj i j)
    (low : ∀ a, G.degree a ≤ 7) (few : (LargeFaces G).card ≤ 3) : FieldOn G Y := by
  by_contra fail
  have no : ¬∃ p, Holds G ∅ Y p := fun ⟨p,h⟩ => fail ⟨p,h.1⟩
  have link : Linked G ∅ := fun _ _ _ _ m => False.elim m
  obtain ⟨U,sub,_,⟨a,m,_⟩,hard⟩ := Flood.core surf.planar link
    (fun _ _ _ _ e => False.elim e) no
  have inside := bank_subset sub wide
  obtain ⟨x,y,nx,ny,ne,miss⟩ := hole
  have boundary (v) (nv : v ∉ Y) :=
    all_fringe surf side hard low few ⟨a,m⟩ (mt (@inside v) nv)
  exact miss (fringe_clique surf hard low few (boundary x nx) (boundary y ny) ne)

omit [Fintype W] in
theorem broken_link (surf : Surface G) (side : Flood.Sides G) (d : G.Dart)
    (large : 5 ≤ G.degree d.fst) :
    ∃ i j, G.Adj d.fst i ∧ G.Adj d.fst j ∧ i ≠ j ∧ ¬G.Adj i j := by
  obtain ⟨x,y,ne,ax,bx,ay,by'⟩ := surf.twice d.adj
  by_contra! h
  have sub : G.neighborFinset d.fst ⊆ {d.snd,x,y} := by
    intro z m
    have az := (G.mem_neighborFinset _ _).mp m
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases b : z = d.snd
    · exact .inl b
    by_cases e : z = x
    · exact .inr (.inl e)
    exact .inr (.inr (side d.adj ax bx az (h _ _ d.adj az (Ne.symm b)) ay by' e ne.symm))
  have small := Finset.card_le_card sub
  rw [card_neighborFinset_eq_degree] at small
  simp [bx.ne,by'.ne,ne] at small
  omega

theorem three_wheels (geo : WheelGeometricDomain.Data R) (surf : Surface G)
    (low : ∀ a, G.degree a ≤ 7) (few : (LargeFaces G).card ≤ 3) : WheelFields G := by
  intro d
  obtain ⟨i,j,e,f,n,t⟩ := broken_link surf (sides geo) d (geo.minimum_degree d.fst)
  have out {u} (h : G.Adj d.fst u) : u ∉ Ports (Wheel.core G d.fst) :=
    fun m => port_iff.mp m (.inr h)
  obtain ⟨p,h⟩ := three_field surf (sides geo) (broad_wheel surf.twice d)
    ⟨i,j,out e,out f,n,t⟩ low few
  exact ⟨p,fun _ _ k l r => h k (port_iff.mpr l) (port_iff.mpr r)⟩

end
end FourColor.Augment.Local.Straight.Surround
