import MettapediaFourColor.MixedDiamondControlGeometry
import MettapediaFourColor.ThreeImageReconstruction
import MettapediaFourColor.AmbientDiamondContractRepair

/-!
# One complete field through the mixed diamond's low-star continuation

The seven explicit graph observations retain inactive labels as isolated
vertices. Their actual dart sets decrease at every step. Every retained
edge and each three-image neighbour bound is checked from the geometry.
The ten-vertex terminal supplies one complete colouring, which reconstructs
the canonical contracted exterior through the same sequence.
-/
namespace FourColor.MixedDiamondControlChain
open SimpleGraph MixedDiamondControlData

theorem symmetric : ∀ s (u v : Fin 21), v ∈ stageStar s u → u ∈ stageStar s v :=
  by decide +kernel
theorem loopless : ∀ s (v : Fin 21), v ∉ stageStar s v := by decide +kernel
theorem nodup : ∀ s (v : Fin 21), (stageStar s v).Nodup := by decide +kernel

def graph (s : Fin 7) := FiniteStarRotation.graph (stageStar s) (symmetric s) (loopless s)
instance (s) : DecidableRel (graph s).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))
instance (s) : (graph s).LocallyFinite := fun v => Subtype.fintype (fun w => (graph s).Adj v w)

theorem retained : ∀ s : Fin 6, ∀ u v : Fin 21,
    u ≠ hub s → v ≠ hub s → (graph s.castSucc).Adj u v →
      (graph s.succ).Adj (project s u) (project s v) := by
  intro s
  fin_cases s <;> decide +kernel

theorem neighbours : ∀ s : Fin 6, ∀ v : Fin 21,
    (graph s.castSucc).Adj (hub s) v → ∃ i, project s v = neighbourImages s i := by
  intro s
  fin_cases s <;> decide +kernel

theorem step (s : Fin 6) (C : (graph s.succ).Coloring (Fin 4)) :
    ∃ full : (graph s.castSucc).Coloring (Fin 4),
      ∀ v, v ≠ hub s → full v = C (project s v) :=
  ThreeImageReconstruction.single (graph s.castSucc) (graph s.succ)
    (hub s) (project s) (neighbourImages s) (retained s) (neighbours s) C

theorem terminal_edges : ∀ u v : Fin 21, (graph 6).Adj u v →
    MixedDiamondControlTerminal.graph.Adj (terminalProjection u) (terminalProjection v) :=
  by decide +kernel

theorem reconstruct (C : MixedDiamondControlTerminal.graph.Coloring (Fin 4)) :
    (graph 0).Colorable 4 := by
  let last : (graph 6).Coloring (Fin 4) :=
    .mk (fun v => C (terminalProjection v)) (fun edge => C.valid (terminal_edges _ _ edge))
  obtain ⟨fifth, _⟩ := step 5 last
  obtain ⟨fourth, _⟩ := step 4 fifth
  obtain ⟨third, _⟩ := step 3 fourth
  obtain ⟨second, _⟩ := step 2 third
  obtain ⟨first, _⟩ := step 1 second
  obtain ⟨initial, _⟩ := step 0 first
  exact ⟨initial⟩

theorem degree_length (s : Fin 7) (v : Fin 21) :
    (graph s).degree v = (stageStar s v).length :=
  FiniteStarRotation.degree_eq_length (stageStar s) (symmetric s) (loopless s) (nodup s) v

theorem darts (s : Fin 7) : Fintype.card (graph s).Dart = ![102,96,90,78,66,60,48] s := by
  calc
    _ = ∑ v : Fin 21, (graph s).degree v := (graph s).dart_card_eq_sum_degrees
    _ = ∑ v : Fin 21, (stageStar s v).length :=
      Finset.sum_congr rfl (fun v _ => degree_length s v)
    _ = _ := by fin_cases s <;> decide +kernel

theorem strict (s : Fin 6) :
    Nat.card (graph s.succ).Dart < Nat.card (graph s.castSucc).Dart := by
  simp only [Nat.card_eq_fintype_card, darts]
  fin_cases s <;> decide

theorem projected_exterior_edges : ∀ u v : Fin 21, MixedDiamondControlExterior.graph.Adj u v →
    (graph 0).Adj (AmbientDiamondContractRepair.label port u)
      (AmbientDiamondContractRepair.label port v) := by decide +kernel

theorem centre_edge : (graph 0).Adj (port 0) (port 4) := by decide +kernel

theorem contracted_le : AmbientDiamondContractRepair.contracted
    MixedDiamondControlExterior.graph port ≤ graph 0 := by
  intro a b edge
  rcases edge with mapped | bridge
  · obtain ⟨_, u, v, old, left, right⟩ := mapped
    simpa only [left, right] using projected_exterior_edges u v old
  · obtain ⟨cases, _⟩ := (SimpleGraph.edge_adj _ _ _ _).mp bridge
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact centre_edge
    · exact centre_edge.symm

theorem contracted_colourable (C : MixedDiamondControlTerminal.graph.Coloring (Fin 4)) :
    (AmbientDiamondContractRepair.contracted
      MixedDiamondControlExterior.graph port).Colorable 4 := by
  obtain ⟨whole⟩ := reconstruct C
  exact ⟨.mk whole (fun edge => whole.valid (contracted_le edge))⟩

end FourColor.MixedDiamondControlChain
