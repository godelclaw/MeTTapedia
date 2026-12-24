import MettapediaFourColor.LocalPortCrossRim

/-!
# Each rim edge pays at most once

Mark the sixes bringing requests to a fixed high vertex.
An edge between consecutive sixes can pay at its first end or its
second end. The marks are independent, so the two uses are disjoint.
-/
namespace FourColor.Augment.Local.Port.Wheel.Budget
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open CurvatureSixStarSupply EvenWheelBoundaryReading
set_option synthInstance.maxSize 4096
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
    {x y z u v : V}


variable {n : ℕ} (geo : WheelGeometricDomain.Data R)
  (d : G.Dart) (deg : G.degree d.fst = n + 5)
local notation "P" => petal R d (n := n)
local notation "p" => Tile.degrees (n := n) R d
local notation "w" => fun i : Index n => fee G d.fst (P i)
open Tile

def marked (G : SimpleGraph V) [G.LocallyFinite] (z x : V) :=
  if Arrival G z x then 1 else 0

def links (r : Index n → ℕ) (i : Index n) :=
  sixPlace r i * sixPlace r (i+1)

include geo deg

theorem grant_count (i : Index n) :
    grant G d.fst (P i) = marked G d.fst (P i) * (sixPlace p (i-1) + sixPlace p (i+1)) := by
  rw [grant,marked]
  split
  · rw [one_mul]
    exact two_sides geo d deg i (fun v => G.degree v = 6)
  rw [zero_mul]

theorem once (i : Index n) :
    marked G d.fst (P i) * sixPlace p (i+1) +
    marked G d.fst (P (i+1)) * sixPlace p i ≤ links p i := by
  have six (j : Index n) (h : Arrival G d.fst (P j)) : sixPlace p j = 1 := by
    obtain ⟨_,_,c,_⟩ := h
    exact ite_eq_left c.six
  unfold marked links
  split_ifs with a b b
  · exact False.elim (a.separate geo b ((Fan.read geo d deg).next i))
  · simp [six i a]
  · simp [six (i+1) b]
  simp

theorem edge_limit : allowance G d.fst ≤ ∑ i, links p i := by
  have count : (∑ i, grant G d.fst (P i)) = allowance G d.fst := by
    apply rim_sum geo d deg
    intro x h
    exact ite_eq_right (by rintro ⟨_,_,_,a⟩; exact h a.second.symm)
  have f := Finset.sum_le_sum (s := Finset.univ) fun i _ => once geo d deg i
  have e : (∑ i, marked G d.fst (P (i+1)) * sixPlace p i) =
      ∑ i, marked G d.fst (P i) * sixPlace p (i-1) := by
    rw [← Tile.shift (fun i => marked G d.fst (P (i+1)) * sixPlace p i)]
    simp only [sub_add_cancel]
  rw [Finset.sum_add_distrib,e,add_comm] at f
  rw [← count]
  simp only [grant_count geo d deg,mul_add,Finset.sum_add_distrib]
  exact f

theorem nonfive_count : (∑ i, c p i) = other G d.fst := by
  let g := fun v => if G.degree v = 5 then 0 else 1
  change (∑ i : Index n, g (P i)) = _
  rw [sum_spokes geo d deg g,row,Finset.card_filter]
  simp only [g,ite_not]

theorem high_count : (∑ i, hot p i) = contacts G d.fst := by
  let g := fun v => if 7 ≤ G.degree v then 1 else 0
  change (∑ i : Index n, g (P i)) = _
  rw [sum_spokes geo d deg g]
  unfold g contacts
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp [high,and_comm,adj_comm]

theorem allowance_bound :
    allowance G d.fst + contacts G d.fst ≤ other G d.fst := by
  have le (i : Index n) : links p i + hot p i ≤ c p i := by
    unfold links hot sixPlace c
    split_ifs <;> omega
  have f := Finset.sum_le_sum (s := Finset.univ) fun i _ => le i
  rw [Finset.sum_add_distrib] at f
  rw [nonfive_count geo d deg,high_count geo d deg] at f
  exact (Nat.add_le_add_right (edge_limit geo d deg) _).trans f

end
end FourColor.Augment.Local.Port.Wheel.Budget
