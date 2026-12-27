import MettapediaFourColor.LocalPortFloodArc
import MettapediaFourColor.LocalPortFloodGeometryFields

/-!
# Supply a joint exterior field with one retained petal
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
theorem broad_arc [Fintype W] (d : 5 ≤ G.degree x) (edge : G.Adj x y) :
    Broad G (Ports {i | Arc.hidden G x y i}) := by
  classical
  let Z := Ports {i | Arc.hidden G x y i}
  have hub : x ∉ Z := fun m => port_iff.mp m ⟨.inl rfl,edge.ne⟩
  have two : 1 < ((G.neighborFinset x).erase y).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr edge),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨a,b,ha,hb,ab⟩ := Finset.one_lt_card_iff.mp two
  have off {t} (h : t ∈ (G.neighborFinset x).erase y) : G.Adj x t ∧ t ∉ Z := by
    obtain ⟨ne,e⟩ := Finset.mem_erase.mp h
    have p := (G.mem_neighborFinset _ _).mp e
    exact ⟨p,fun m => port_iff.mp m ⟨.inr p,ne⟩⟩
  obtain ⟨xa,na⟩ := off ha
  obtain ⟨xb,nb⟩ := off hb
  have home : Deep G Z x := ⟨hub,a,na,xa,b,nb,xb.ne.symm,ab.symm,.inl xb⟩
  intro i h
  have hid : Arc.hidden G x y i := Classical.byContradiction fun ne =>
    h (port_iff.mpr ne)
  rcases hid.1 with rfl|e
  · exact home
  exact home.move e h

theorem arc_field [Finite W] (geo : WheelGeometricDomain.Data R) (surf : Surface G)
    (clear : ¬CrowdedHigh G) (edge : G.Adj x y) :
    ∃ p, Vertex.Proper (Arc.graph G x y) p := by
  let _ := Fintype.ofFinite W
  have hub : x ∉ Ports {i | Arc.hidden G x y i} :=
    fun m => port_iff.mp m ⟨.inl rfl,edge.ne⟩
  obtain ⟨p,ok⟩ := exterior_field surf (sides geo) (square geo)
    (broad_arc (geo.minimum_degree x) edge) ⟨x,hub⟩ (fun h => clear h.global)
  exact ⟨p,fun _ _ e => ok e.2.2 (port_iff.mpr e.1) (port_iff.mpr e.2.1)⟩

end
end FourColor.Augment.Local.Straight.Surround
