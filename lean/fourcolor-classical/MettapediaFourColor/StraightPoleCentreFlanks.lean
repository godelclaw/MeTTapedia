import MettapediaFourColor.StraightPoleCentreRemaining

/-!
# Two large common neighbours determine both flanks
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

namespace Centre
open Fin.NatCast
variable {n : ℕ}

include geo in
theorem high_both (d : G.Dart) (num : G.degree d.fst = n + 5)
    (xy : G.Adj d.fst y) (xz : G.Adj d.fst z)
    (ay : G.Adj d.snd y) (az : G.Adj d.snd z) (ne : y ≠ z)
    (l : 7 ≤ G.degree y) (r : 7 ≤ G.degree z) :
    7 ≤ G.degree (places R d (1 : Index n)) ∧
    7 ≤ G.degree (places R d (-1 : Index n)) := by
  let t := G.neighborFinset d.fst ∩ G.neighborFinset d.snd
  have sub : ({y,z} : Finset W) ⊆ t :=
    Finset.insert_subset (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,
      (G.mem_neighborFinset _ _).mpr ay⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr xz,(G.mem_neighborFinset _ _).mpr az⟩))
  have eq := Finset.eq_of_subset_of_card_le sub ((Port.Wheel.Budget.sides geo d.adj).trans
    (by simp [ne]))
  have hi (i : Index n) (e : G.Adj d.snd (places R d i)) : 7 ≤ G.degree (places R d i) := by
    have m : places R d i ∈ t := Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr (petal_adjacent R d _),(G.mem_neighborFinset _ _).mpr e⟩
    rw [← eq,Finset.mem_insert,Finset.mem_singleton] at m
    exact m.elim (fun h => h.symm ▸ l) (fun h => h.symm ▸ r)
  have zero : places R d (0 : Index n) = d.snd := by
    rw [places,neg_zero]
    change ((R.vertexRotation ^ (0 : ℕ)) d).snd = d.snd
    rw [pow_zero]
    rfl
  have left := places_adj geo d num 0
  have right := places_adj geo d num (-1)
  rw [zero,zero_add] at left
  rw [neg_add_cancel,zero] at right
  exact ⟨hi _ left,hi _ right.symm⟩

include geo in
theorem six_neighbour (h : Guards R) (noTurn : ¬SoleTurn G)
    (ax : G.Adj a x) (six : G.degree a = 6) (high : 7 ≤ G.degree x) : bill G x ≤ 74 := by
  rw [bill,ite_eq_left high,shortfall]
  by_cases cheap : valueAt G x < 226
  case neg => omega
  obtain ⟨seven,d,rfl,word⟩ := (cheap_staggered geo h noTurn high cheap).2
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 2+5) seven ax.symm
  have eq : tier (station G (petal R d i)) = sevenBeat (-i) := by
    simpa only [rowTier,places,neg_neg] using word (-i)
  change G.degree (petal R d i) = 6 at six
  rw [(tier_of (geo.minimum_degree _)).2.1.mpr six,sevenBeat] at eq
  split_ifs at eq <;> contradiction


end Centre

end
end FourColor.Augment.Local.Straight.Surround
