import MettapediaFourColor.EdgeTurnPentagon
import MettapediaFourColor.WheelGeometricDomain
import MettapediaFourColor.LocalPortPersistLift

/-!
# The exact five-star test on an actual punctured colouring
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness
open ExceptionalCoreOrientation

variable {V : Type} [Finite V] {G : SimpleGraph V}
  [G.LocallyFinite] (B : Data G)
  (geo : WheelGeometricDomain.Data B)


open EvenWheelBoundaryReading Augment.Local Augment.Local.Port Augment.Local.Port.Dual
open Moment.Chamber.Layer.Batch

variable (d : G.Dart) {p : V → Ink}

def opening (p : V → Ink) :=
  let v : Index 0 → Ink := fun i => p (petal B d i)
  boundary5 (v 0) (v 1) (v 2) (v 3) (v 4)

include geo

theorem vacancy (five : G.degree d.fst = 5)
    (ok : Vertex.Proper (Hole G d.fst) p) :
    run (opening B d p) = 0 ↔
      ∃ c, ∀ v, G.Adj d.fst v → p v ≠ c := by
  let v : Index 0 → V := petal B d
  have num : G.degree d.fst = 0 + 5 := five
  have adj (i : Index 0) : G.Adj d.fst (v i) := petal_adjacent B d i
  have edge (i : Index 0) : p (v i) ≠ p (v (i + 1)) := by
    have e := (petal_edge_iff B d geo.cyclic num geo.triangular geo.triangle_facial i
      (i + 1)).mpr (.inl rfl)
    exact ok ⟨e,(adj i).ne.symm,(adj (i + 1)).ne.symm⟩
  refine (pentagon _ _ _ _ _ (edge 0) (edge 1) (edge 2) (edge 3) (edge 4)).trans ?_
  constructor
  · rintro ⟨x,a,b,c,k,e⟩
    refine ⟨x,?_⟩
    intro w hw
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers B d geo.cyclic num hw
    fin_cases i <;> first | exact a | exact b | exact c | exact k | exact e
  rintro ⟨c,h⟩
  exact ⟨c,h _ (adj _),h _ (adj _),h _ (adj _),h _ (adj _),h _ (adj _)⟩

theorem blocked (five : G.degree d.fst = 5)
    (ok : Vertex.Proper (Hole G d.fst) p) :
    run (opening B d p) ≠ 0 ↔ Persist.Saturated (G.neighborFinset d.fst) p := by
  rw [ne_eq,vacancy B geo d five ok]
  unfold Persist.Saturated
  simp [SimpleGraph.mem_neighborFinset]

theorem fill (five : G.degree d.fst = 5)
    (ok : Vertex.Proper (Hole G d.fst) p) (h : run (opening B d p) = 0) :
    ∃ c, Vertex.Proper G (Persist.put d.fst p c) := by
  obtain ⟨c,fresh⟩ := (vacancy B geo d five ok).mp h
  exact ⟨c,Persist.restore ok fresh⟩


/-- The boundary law after any number of genuine component exchanges. -/
theorem locked_iff (five : G.degree d.fst = 5)
    (ok : Vertex.Proper (Hole G d.fst) p) :
    (∀ q, Vertex.Route (Hole G d.fst) p q → Persist.Saturated (G.neighborFinset d.fst) q) ↔
    (∀ q, Vertex.Route (Hole G d.fst) p q → run (opening B d q) ≠ 0) := by
  refine forall_congr' (fun q => ?_)
  exact forall_congr' (fun r => (blocked B geo d five (Vertex.route_proper ok r)).symm)

end
end FourColor.EdgeTurn
