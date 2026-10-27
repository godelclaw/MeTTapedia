import MettapediaFourColor.StripCapReleasedEdge

/-!
# The released-edge fixture is actual strip cap growth

The old disk has the five-vertex path-square kernel, prescribed degrees
five at its ends and six elsewhere. Both filled graphs are exactly the
joint cap operations on that disk, using the same polygonal exterior.
The graph isomorphisms retain every edge and the ordered ten-port ring.
No source configuration certificate is used by this representation bridge.
-/

namespace FourColor.StripCapReleasedGeometry

open Color StripCapReleasedEdge

def parentStars : Fin 14 → List (Fin 14) :=
  ![[1,9,10,8],[0,2,9],[1,3,11,9],[2,4,11],[3,5,12,11],
    [4,6,12],[5,7,13,12],[6,8,13],[0,10,13,7],[0,1,2,11,10],
    [0,9,11,12,13,8],[2,3,4,12,10,9],[4,5,6,13,10,11],[6,7,8,10,12]]

private theorem parent_symmetric : ∀ u v, v ∈ parentStars u → u ∈ parentStars v := by
  decide +kernel
private theorem parent_loopless : ∀ v, v ∉ parentStars v := by decide +kernel

def parent : SimpleGraph (Fin 14) where
  Adj u v := v ∈ parentStars u
  symm := ⟨parent_symmetric⟩
  loopless := ⟨parent_loopless⟩
instance : DecidableRel parent.Adj := by unfold parent; infer_instance

def core : Fin 5 → Fin 14 := ![9,11,10,12,13]

/-- This is the actual path-square kernel and its complete prescribed stars. -/
theorem parent_profile :
    (∀ i j : Fin 5, parent.Adj (core i) (core j) ↔
      i.val < j.val ∧ j.val ≤ i.val+2 ∨ j.val < i.val ∧ i.val ≤ j.val+2) ∧
    (∀ i : Fin 5, (parentStars (core i)).length =
      if i=0 ∨ i=4 then 5 else 6) ∧
    (parentStars 0 = [1,9,10,8]) := by decide +kernel

def coordinate : Option (Option (Fin 14)) ≃ Fin 16 where
  toFun
    | none => 15
    | some none => 14
    | some (some v) => ⟨v.val,by omega⟩
  invFun i := if h : i.val < 14 then some (some ⟨i.val,h⟩)
    else if i.val=14 then some none else none
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def exterior : SimpleGraph (Fin 16) := SimpleGraph.fromRel
  (fun u v => (u.val,v.val) ∈ ([(1,2),(1,8),(1,14),(1,15),(2,3),(2,5),
    (2,8),(3,4),(3,5),(4,5),(5,6),(5,8),(6,7),(6,8),(7,8),(8,15),(14,15)] :
      List (ℕ × ℕ)))
instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance

/-- Glue the same exterior on the unchanged ordered target ring. -/
def fill (G : SimpleGraph (Option (Option (Fin 14)))) :
    SimpleGraph (Option (Option (Fin 14))) where
  Adj u v := G.Adj u v ∨ exterior.Adj (coordinate u) (coordinate v)
  symm := ⟨fun _ _ h => h.elim (fun hg => Or.inl hg.symm) (fun he => Or.inr he.symm)⟩
  loopless := ⟨fun v h => h.elim (G.loopless.irrefl v)
    (exterior.loopless.irrefl (coordinate v))⟩
instance (G : SimpleGraph (Option (Option (Fin 14)))) [DecidableRel G.Adj] :
    DecidableRel (fill G).Adj := by unfold fill; infer_instance

local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) :
    DecidableRel (BoundaryEarRepair.ear G a b).Adj := by
  intro u v
  cases u <;> cases v <;> dsimp [BoundaryEarRepair.ear] <;> infer_instance

local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u a b : V) :
    DecidableRel (BoundaryFanRepair.grow G u a b).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [BoundaryFanRepair.grow] <;> infer_instance

local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b c : V) :
    DecidableRel (Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision.subdivide
      G a b c).Adj := by
  intro x y
  cases x <;> cases y <;>
    dsimp [Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision.subdivide,
      Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision.removed] <;>
    infer_instance

/-- Actual ear/fan growth, including all exterior edges. -/
def auxiliary_iso : fill (BoundaryCapNearRepair.auxiliary parent 8 0 1) ≃g graph false where
  toEquiv := coordinate
  map_rel_iff' := by
    dsimp only [BoundaryCapNearRepair.auxiliary]
    decide +kernel

/-- Actual triangle subdivision/fan growth, with the same exterior. -/
def target_iso : fill (BoundaryCapNearRepair.target parent 8 0 1 9) ≃g graph true where
  toEquiv := coordinate
  map_rel_iff' := by
    dsimp only [BoundaryCapNearRepair.target]
    decide +kernel

theorem ordered_boundary :
    ((BoundaryCapNearRepair.newPorts 8 1 ([2,3,4,5,6,7] : List (Fin 14))).map
      coordinate) = ring.rotate 9 := by decide +kernel

theorem local_cap_hypotheses : parent.Adj 8 0 ∧ parent.Adj 0 1 ∧
    parent.Adj 0 9 ∧ parent.Adj 1 9 ∧ parent.Adj 9 10 ∧ parent.Adj 9 11 ∧
    (parentStars 9).length = 5 ∧ (parentStars 10).length = 6 ∧
    (parentStars 11).length = 6 := by decide +kernel

end FourColor.StripCapReleasedGeometry
