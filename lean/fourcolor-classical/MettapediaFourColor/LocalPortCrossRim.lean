import MettapediaFourColor.LocalPortCrossCharge

/-!
# Counting paired ends without choosing a starting petal

A clear six gives two requests except at its sides that touch
a singleton five. A singleton can cancel at most two requests.
These are exactly the two extra units allowed by doubling the
inequality for distinct destinations.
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

include geo deg in
theorem two_sides (i : Index n) (Q : V → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun u => G.Adj (P i) u ∧ G.Adj d.fst u ∧ Q u).card =
      (if Q (P (i-1)) then 1 else 0) + (if Q (P (i+1)) then 1 else 0) := by
  classical
  have eq : (Finset.univ.filter fun u => G.Adj (P i) u ∧ G.Adj d.fst u ∧ Q u) =
      ({P (i-1),P (i+1)} : Finset _).filter Q := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_univ,true_and]
    have edge := petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial i
    constructor
    · rintro ⟨e,h,q⟩
      obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg h
      refine ⟨?_,q⟩
      rcases (edge j).mp e with r|l
      · exact .inr (congrArg P r)
      exact .inl (congrArg P (eq_sub_iff_add_eq.mpr l.symm))
    rintro ⟨rfl|rfl,q⟩
    · exact ⟨(edge _).mpr (.inr (sub_add_cancel _ _).symm),petal_adjacent R d _,q⟩
    exact ⟨(edge _).mpr (.inl rfl),petal_adjacent R d _,q⟩
  have ne : P (i-1) ≠ P (i+1) :=
    fun e => Tile.different i (petal_injective R d geo.cyclic deg e)
  rw [eq,Finset.card_filter,Finset.sum_pair ne]

include geo deg in
theorem paired_or_double {i j : Index n} (c : Clear G d.fst (P i))
    (hi : 7 ≤ G.degree d.fst) (side : G.Adj (P i) (P j)) :
    1 ≤ (if paired G d.fst (P j) then 1 else 0) + double p (w) j := by
  obtain ⟨five,free⟩ := c.sides _ side (petal_adjacent R d j)
  by_cases pair : paired G d.fst (P j)
  · rw [ite_eq_left pair]
    omega
  have six (k : Index n) (a : G.Adj (P j) (P k)) : p k = 6 := by
    have e := petal_adjacent R d k
    have ne : G.degree (P k) ≠ 5 := fun h => pair ⟨_,a,e,h⟩
    have small : ¬7 ≤ G.degree (P k) := fun h => Nat.not_lt_of_ge free.le
      (fee_one G five (petal_adjacent R d j).symm hi a h e.ne)
    have low := geo.minimum_degree (P k)
    unfold degrees
    omega
  have r := Fan.read geo d deg
  have l := (r.next (j-1)).symm
  rw [sub_add_cancel] at l
  have paid : unpaid p (w) j = 1 := ite_eq_left ⟨five,free⟩
  rw [double,ite_eq_left (show unpaid p (w) j = 1 ∧ p (j-1) = 6 ∧ p (j+1) = 6 from
    ⟨paid,six _ l,six _ (r.next j)⟩)]
  omega

include geo deg in
theorem due_side (hi : 7 ≤ G.degree d.fst) (i : Index n) :
    2 * gate p (w) i ≤ due G d.fst (P i) + double p (w) (i-1) + double p (w) (i+1) := by
  by_cases c : Clear G d.fst (P i)
  · rw [(clear_iff geo d deg i).mp c,due,ite_eq_left c,tails,two_sides geo d deg]
    have r := Fan.read geo d deg
    have l := (r.next (i-1)).symm
    rw [sub_add_cancel] at l
    have a := paired_or_double geo d deg c hi l
    have b := paired_or_double geo d deg c hi (r.next i)
    omega
  have t := mt (clear_iff geo d deg i).mpr c
  unfold gate at t ⊢
  split
  · rename_i h
    exact False.elim (t (ite_eq_left h))
  omega

include geo deg in
theorem rim_sum (f : V → ℕ) (h : ∀ x, ¬ G.Adj d.fst x → f x = 0) :
    (∑ i, f (P i)) = ∑ x, f x := by
  rw [sum_spokes geo d deg]
  exact Finset.sum_subset (Finset.subset_univ _)
    (fun x _ hx => h _ (fun e => hx ((G.mem_neighborFinset _ _).mpr e)))

include geo deg in
theorem due_count (hi : 7 ≤ G.degree d.fst) :
    2 * (∑ i, gate p (w) i) ≤ claim G d.fst + 2 * (∑ i, double p (w) i) := by
  have count : (∑ i, due G d.fst (P i)) = claim G d.fst := by
    apply rim_sum geo d deg
    exact fun _ h => ite_eq_right (fun c => h c.edge)
  have f := Finset.sum_le_sum (s := Finset.univ) fun i _ => due_side geo d deg hi i
  have right : (∑ i, double p (w) (i+1)) = ∑ i, double p (w) i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (double p (w))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,count,
    Tile.shift,right] at f
  omega

end
end FourColor.Augment.Local.Port.Wheel.Budget
