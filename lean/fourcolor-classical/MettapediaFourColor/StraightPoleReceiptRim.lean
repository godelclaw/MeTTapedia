import MettapediaFourColor.StraightPoleReceipts
import MettapediaFourColor.LocalPortArcBound

/-!
# Read the same payment from the rim at either end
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

variable {c u : W}


open Port.Wheel Parallel Ternary

open Station
variable {n : ℕ}

def places (R : Data G) (d : G.Dart) (i : Index n) : W := petal R d (-i)

theorem around_sum {B : Type} [AddCommMonoid B] (d : G.Dart)
    (deg : G.degree d.fst = n + 5) (cyc : R.IsVertexwiseCyclic) (f : W → B) :
    ∑ y ∈ G.neighborFinset d.fst, f y = ∑ i : Index n, f (places R d (i+1)) := by
  refine Eq.trans (b := ∑ i : Index n, f (petal R d i)) ?_
    (Equiv.sum_comp ((Equiv.addRight (1 : Index n)).trans (Equiv.neg _))
      (fun i => f (petal R d i))).symm
  symm
  apply Finset.sum_bij (fun i _ => petal R d i)
  · exact fun i _ => (G.mem_neighborFinset _ _).mpr (petal_adjacent R d i)
  · exact fun _ _ _ _ e => petal_injective R d cyc deg e
  · intro y h
    obtain ⟨i,e⟩ := WheelNeighborhood.covers R d cyc (n := n + 5) deg
      ((G.mem_neighborFinset _ _).mp h)
    exact ⟨i,Finset.mem_univ _,e⟩
  exact fun _ _ => rfl

variable (d : G.Dart) (deg : G.degree d.fst = n + 5)
include geo deg

theorem places_adj (i : Index n) : G.Adj (places R d i) (places R d (i+1)) :=
  (petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial _ _).mpr (.inr (by abel))

theorem places_ne (i : Index n) : places R d i ≠ places R d (i+1+1) := by
  have step := steps (i+1)
  rw [add_sub_cancel_right] at step
  exact fun h => step (neg_injective (petal_injective R d geo.cyclic deg h))

theorem two_common (i : Index n) (k : ℕ) :
    commonTier G d.fst (places R d (i+1)) k =
      (if tier (station G (places R d i)) = k then 1 else 0) +
      (if tier (station G (places R d (i+1+1))) = k then 1 else 0) := by
  let z : Index n → W := places R d
  let t := G.neighborFinset d.fst ∩ G.neighborFinset (z (i+1))
  have ne := places_ne geo d deg i
  have small : t.card ≤ 2 := FourColor.Augment.Local.Port.Wheel.Budget.sides geo
    (show G.Adj d.fst (z (i+1)) from petal_adjacent R d _)
  have both : ({z i,z (i+1+1)} : Finset W) ⊆ t := by
    have mem {j} (h : G.Adj (z (i+1)) (z j)) : z j ∈ t :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (petal_adjacent R d _),
        (G.mem_neighborFinset _ _).mpr h⟩
    exact Finset.insert_subset (mem (places_adj geo d deg i).symm)
      (Finset.singleton_subset_iff.mpr (mem (places_adj geo d deg (i+1))))
  have eq := Finset.eq_of_subset_of_card_le both
    (by rw [Finset.card_pair (show z i ≠ z (i+1+1) from ne)]; exact small)
  unfold commonTier
  rw [← show _ = G.neighborFinset d.fst ∩ G.neighborFinset (places R d (i+1)) from eq,
    Finset.sum_pair (show z i ≠ z (i+1+1) from ne)]

theorem receipt_rim :
    proceeds G d.fst = payAround (station G d.fst) (fun i : Index n => station G (places R d i)) := by
  rw [proceeds,around_sum d deg geo.cyclic,payAround]
  apply Finset.sum_congr rfl
  intro i _
  rw [receiptOn,two_common geo d deg i,two_common geo d deg i]
  rfl

end
end FourColor.Augment.Local.Straight.Surround
