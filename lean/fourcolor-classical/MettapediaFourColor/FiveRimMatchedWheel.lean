import MettapediaFourColor.EvenWheelAlternatingPorts
import MettapediaFourColor.FiveRimOuterGeometry
import MettapediaFourColor.MatchedWheelOccurrence
import MettapediaFourColor.CoreWheelRemote
import MettapediaFourColor.JointWheelReconstruction

/-!
# Geometry supplies matched wheels at every even all-five width

Alternate vertices of the actual chordless outer circuit are independent.
Each rim vertex has precisely one remaining free attachment. All fields
of the established joint wheel operation follow on the complete source
graph, retaining actual shared free vertices and the entire exterior.
-/
namespace FourColor.FiveRimMatchedWheel
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open EvenWheelAlternatingPorts

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 6) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 6), G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "A" => PuncturedStarReturns.rim rotation d (n := 2 * m + 1)
local notation "B" => FiveRimAnnulus.boundary rotation d cyclic arity tri (n := 2 * m + 1)

def hats : Set V := {v | ∃ i ∈ selected m, v = B i}
def free (i : Fin (2 * m + 6)) : V := B (freeIndex m i)

include five sphere low degrees in
theorem independent : ∀ u ∈ hats rotation d cyclic arity tri,
    ∀ v ∈ hats rotation d cyclic arity tri, ¬ G.Adj u v := by
  rintro u ⟨i,hi,rfl⟩ v ⟨j,hj,rfl⟩ edge
  exact nonadjacent m i hi j hj ((FiveRimOuterGeometry.boundary_adj
    rotation d cyclic arity tri five sphere low degrees i j).mp edge)

include five sphere low degrees in
theorem free_not_hat (i : Fin (2 * m + 6)) : free rotation d cyclic arity tri i ∉
    hats rotation d cyclic arity tri := by
  rintro ⟨j,chosen,same⟩
  have index := FiveRimAnnulus.boundary_injective rotation d cyclic arity tri
    five sphere low degrees same
  exact free_outside m i (index.symm ▸ chosen)

omit [DecidableEq V] in
include five in
theorem free_attached (i : Fin (2 * m + 6)) : G.Adj (A i) (free rotation d cyclic arity tri i) := by
  rcases partition m i with ⟨_,index⟩ | ⟨_,index⟩
  · change G.Adj (A i) (B (freeIndex m i))
    rw [← index]
    exact (FiveRimAnnulus.inner_corner rotation d cyclic arity tri five i).1
  · change G.Adj (A i) (B (freeIndex m i))
    rw [← index]
    exact (FiveRimAnnulus.last_corner rotation d cyclic arity tri five i).1

def occurrence : MatchedWheelOccurrence.Data G where
  n := 2 * m + 4
  even := ⟨m + 3,by omega⟩
  hub := d.fst
  petal := A
  petal_injective := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity
  hub_ne_petal := fun i => (EvenWheelBoundaryReading.petal_adjacent rotation d i).ne
  hub_adj v := ⟨WheelNeighborhood.covers rotation d cyclic arity,
    by rintro ⟨i,rfl⟩; exact EvenWheelBoundaryReading.petal_adjacent rotation d i⟩
  rim_adj := PuncturedStarGeometry.supplied rotation d sphere arity low five
  hats := hats rotation d cyclic arity tri
  hat_ne_hub := by
    rintro v ⟨i,_,rfl⟩
    exact FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five i
  hat_ne_petal := by
    rintro v ⟨i,_,rfl⟩ j
    exact FiveRimAnnulus.boundary_ne_rim rotation d cyclic arity tri five sphere low i j
  independent := independent rotation d cyclic arity tri five sphere low degrees
  incident := by
    rintro v ⟨i,_,rfl⟩
    exact ⟨i,(FiveRimAnnulus.last_corner rotation d cyclic arity tri five i).1⟩
  free := free rotation d cyclic arity tri
  free_ne_hub := fun i => FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri
    five (freeIndex m i)
  free_ne_petal := fun i j => FiveRimAnnulus.boundary_ne_rim rotation d cyclic arity tri
    five sphere low (freeIndex m i) j
  free_not_hat := free_not_hat rotation d cyclic arity tri five sphere low degrees
  free_adj := free_attached rotation d cyclic arity tri five
  attachments := by
    intro i v edge away outside
    rcases FiveRimAnnulus.neighbours rotation d cyclic arity tri five i v edge with
      next | hub | previous | left | right
    · exact (outside (i + 1) next).elim
    · exact (away hub).elim
    · exact (outside (i - 1) previous).elim
    · rcases partition m i with ⟨_,index⟩ | ⟨chosen,_⟩
      · exact Or.inr (left.trans (congrArg B index))
      · exact Or.inl ⟨i - 1,chosen,left⟩
    · rcases partition m i with ⟨chosen,_⟩ | ⟨_,index⟩
      · exact Or.inl ⟨i,chosen,right⟩
      · exact Or.inr (right.trans (congrArg B index))

theorem petals_five
    (i : Fin ((occurrence rotation d cyclic arity tri five sphere low degrees).n + 2)) :
    G.degree ((occurrence rotation d cyclic arity tri five sphere low degrees).petal i) = 5 :=
  five i

theorem free_card :
    (Finset.univ.image (occurrence rotation d cyclic arity tri five sphere low degrees).free).card ≤
      m + 3 := by
  let odd (j : Fin (m + 3)) : V := B ⟨2 * j.val + 1,by omega⟩
  have cover : Finset.univ.image (free rotation d cyclic arity tri) ⊆ Finset.univ.image odd := by
    intro v member
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨j,index⟩ := free_odd m i
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg B index.symm⟩
  exact (Finset.card_le_card cover).trans
    ((Finset.card_image_le).trans_eq (by simp only [Finset.card_univ,Fintype.card_fin]))

theorem shared_free (i : Fin (2 * m + 6)) (unselected : i ∉ selected m) :
    (occurrence rotation d cyclic arity tri five sphere low degrees).free i =
    (occurrence rotation d cyclic arity tri five sphere low degrees).free
      (i + 1 : Fin (2 * m + 6)) :=
  congrArg B (paired m i unselected)

theorem strict_retained_darts :
    Nat.card {e : G.Dart // QuotientDartGeometry.keep
      (CoreWheelRemote.quotient
        (occurrence rotation d cyclic arity tri five sphere low degrees)) e} <
      Nat.card G.Dart :=
  JointWheelQuotient.strict_darts
    (CoreWheelRemote.family (occurrence rotation d cyclic arity tri five sphere low degrees))
    (CoreWheelRemote.separated _) ()

theorem reconstruct
    (C : (CoreWheelRemote.graph
      (occurrence rotation d cyclic arity tri five sphere low degrees)).Coloring Color) :
    ∃ full : G.Coloring Color, ∀ v,
      (∀ j, v ≠ (occurrence rotation d cyclic arity tri five sphere low degrees).petal j) →
        full v = C (CoreWheelRemote.quotient
          (occurrence rotation d cyclic arity tri five sphere low degrees) v) := by
  let P := occurrence rotation d cyclic arity tri five sphere low degrees
  exact ⟨JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) C,fun v kept =>
      JointWheelReconstruction.reconstruct_unchanged (CoreWheelRemote.family P)
        (CoreWheelRemote.separated P) C v (fun _ j => kept j)⟩

end
end FourColor.FiveRimMatchedWheel
