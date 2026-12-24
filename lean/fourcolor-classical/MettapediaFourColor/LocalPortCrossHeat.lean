import MettapediaFourColor.LocalPortCrossLimit

/-!
# A joint bound on requests and available edges

Each six next to a six uses one of the places that could have
supported a five. Each edge of this kind uses two places, and can
fund at most one incoming request. Count the two effects on the
same rim, without a degree bound.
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

theorem capacity_cost {r t f : Index n → ℕ} (b : Tiling r t f) :
    n + 5 + 2 * (∑ i, hot r i) + 2 * (∑ i, links r i) ≤
      3 * (∑ i, c r i) + ∑ i, f i := by
  have point (i : Index n) : 1 + links r (i-1) + links r i ≤ help r f i := by
    by_cases six : r i = 6
    · simp [links,sixPlace,six,help,c,add_assoc]
    have noise : links r (i-1) = 0 ∧ links r i = 0 := by
      simp [links,sixPlace,six]
    rw [noise.1,noise.2,add_zero,add_zero]
    by_cases five : r i = 5
    · have h := demand b i
      unfold double unpaid at h
      unfold help
      split_ifs at h <;> omega
    simp [help,c,five,add_assoc]
  have two : (∑ i, (sixPlace r i + hot r i)) = ∑ i, c r i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := b.low i
    unfold c sixPlace hot
    split_ifs <;> omega
  have forward : (∑ i, sixPlace r (i+1)) = ∑ i, sixPlace r i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (sixPlace r)
  have f1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  rw [Finset.sum_add_distrib] at two
  simp only [help,Finset.sum_add_distrib,Tile.shift,forward,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one,
    show Fintype.card (Index n) = n+5 from Fintype.card_fin _] at f1
  omega

include geo deg in
theorem two_bounds (hi : 7 ≤ G.degree d.fst) (need : Middle G d.fst) :
    2 * (G.degree d.fst + contacts G d.fst) ≤ 2 * score G d.fst + claim G d.fst ∧
    G.degree d.fst + 2 * contacts G d.fst + 2 * allowance G d.fst ≤
      score G d.fst + other G d.fst := by
  obtain ⟨b,e⟩ := Tile.read geo d deg hi need
  have l := openings b
  have a := capacity_cost b
  have k := due_count geo d deg hi
  have r := edge_limit geo d deg
  rw [high_count geo d deg,e] at l
  rw [high_count geo d deg] at a
  have split : 3 * (∑ i, c p i) + (∑ i, (w) i) =
      (2 * (∑ i, c p i) + ∑ i, (w) i) + ∑ i, c p i := by omega
  rw [split,e,nonfive_count geo d deg] at a
  omega

theorem clear_allowance (all : ∀ x, G.Adj y x → G.degree x ≠ 5 → Clear G y x) :
    allowance G y = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  unfold grant
  split
  · rename_i h
    obtain ⟨_,_,a,b⟩ := h
    have c := all _ b.second.symm (by rw [a.six]; decide)
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨xv,yv,six⟩ := (Finset.mem_filter.mp hv).2
    have := (c.sides v xv yv).1
    omega
  rfl

end
end FourColor.Augment.Local.Port.Wheel.Budget
