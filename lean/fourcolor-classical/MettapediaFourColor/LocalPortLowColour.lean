import MettapediaFourColor.LocalPortLowDegree
import MettapediaFourColor.LocalPortLowTriangle
import Mettapedia.GraphTheory.SubcubicThreeColouring

/-!
# Shared pentagon colouring

Either the overlap argument finishes directly or every pentagon edge
has at most one common pentagon neighbour. Together with the degree
bound this supplies the hypotheses of the subcubic three-colour theorem.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.LowFaces
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

include sphere g in
theorem unique (five : CyclicallyFiveEdgeConnected G) (cl : Clear D)
    (xy : (lows D).Adj x y)
    (xz : (lows D).Adj x z) (yz : (lows D).Adj y z)
    (xu : (lows D).Adj x u) (yu : (lows D).Adj y u) : z = u := by
  obtain ⟨_,m,_,rfl,rfl⟩ := xy.1
  have a := cap sphere g five xy xz.1 yz.1
  have c := cap sphere g five xy xu.1 yu.1
  have no := cl m xy.2.1 xy.2.2
  have hz := xz.2.2
  have hu := xu.2.2
  rcases a with rfl|rfl <;> rcases c with rfl|rfl
  · rfl
  · exact (no hz hu).elim
  · exact (no hu hz).elim
  rfl

include sphere g in
theorem free (five : CyclicallyFiveEdgeConnected G) (cl : Clear D) :
    (lows D).CliqueFree 4 := by
  intro s hs
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < s.card by rw [hs.card_eq]; decide)
  have size : 1 < ((s.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,hy⟩),
      Finset.card_erase_of_mem hx,hs.card_eq]
    decide
  obtain ⟨z,hz,u,hu,nu⟩ := Finset.one_lt_card.mp size
  obtain ⟨zy,zx,hz⟩ := (show z ≠ y ∧ z ≠ x ∧ z ∈ s by simpa only [Finset.mem_erase] using hz)
  obtain ⟨uy,ux,hu⟩ := (show u ≠ y ∧ u ≠ x ∧ u ∈ s by simpa only [Finset.mem_erase] using hu)
  exact nu (unique sphere g five cl (hs.isClique hx hy ne)
    (hs.isClique hx hz zx.symm) (hs.isClique hy hz zy.symm)
    (hs.isClique hx hu ux.symm) (hs.isClique hy hu uy.symm))

include sphere g in
theorem three (five : CyclicallyFiveEdgeConnected G) (cl : Clear D) :
    (lows D).Colorable 3 :=
  Mettapedia.GraphTheory.SubcubicThreeColouring.colourable (lows D)
    (fun x => (degree_instance_independent (G := lows D) x _ _).trans_le
      (degree_bound sphere g cl x)) (free sphere g five cl)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.LowFaces
