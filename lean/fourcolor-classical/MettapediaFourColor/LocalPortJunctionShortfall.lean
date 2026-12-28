import MettapediaFourColor.LocalPortJunctionFunded
import MettapediaFourColor.LocalPortJunctionSeven
import MettapediaFourColor.LocalPortJunctionEight

/-!
# A quantitative alternative for pentagon neighbourhoods

The same edge weights count the payments and receipts. Every high
vertex either supplies a repair or has enough room. A surviving
map must therefore contain many pentagons adjacent to a six or
to two pentagons separated by one position.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open FourColor.Augment.Local.Port.Height.Flood
open FourColor.Augment.Local.Straight.Surround
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {p h : W}

/-- All alternatives describe neighbourhoods in the given rotation. -/
def Opportunity (R : Data G) : Prop :=
  OppositeWings G ∨ ∃ h, Pattern R h ∨ Octagon.Found R h ∨ Octagon.Found (reflect R) h

def receipt (R : Data G) (h : W) : ℕ := ∑ p ∈ G.neighborFinset h, give R h p

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

theorem above_triples {n : ℕ} [NeZero n] {r : Fin n → W} (row : RimAt R h r) (i : Fin n) :
    above R h (r (i - 1)) + above R h (r i) + above R h (r (i + 1)) ≤ 4 := by
  have l := above_le R h (r (i - 1))
  have m := above_le R h (r i)
  have u := above_le R h (r (i + 1))
  by_cases x : five G (r (i - 1)) = false
  · rw [above_zero R h x]; omega
  by_cases y : five G (r (i + 1)) = false
  · rw [above_zero R h y]; omega
  have left := row.order (i - 1)
  rw [sub_add_cancel] at left
  have b := above_bounded geo left (row.order i)
  simp [active, Bool.eq_true_of_not_eq_false x, Bool.eq_true_of_not_eq_false y] at b
  omega

theorem above_total (large : 9 ≤ G.degree h) :
    3 * (∑ p ∈ G.neighborFinset h, above R h p) ≤ 4 * G.degree h := by
  let n := G.degree h
  let : NeZero n := ⟨by unfold n; omega⟩
  obtain ⟨a, edge⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around (k := n) geo rfl edge
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => above_triples geo row i
  have l : (∑ i : Fin n, above R h (r (i - 1))) = ∑ i, above R h (r i) :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin n)) (fun i => above R h (r i))
  have u : (∑ i : Fin n, above R h (r (i + 1))) = ∑ i, above R h (r i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => above R h (r i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, l, u, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at b
  rw [around row]
  change 3 * (∑ i, above R h (r i)) ≤ 4 * n
  omega

theorem capacity (quiet : ¬ Opportunity R) (high : 7 ≤ G.degree h) :
    3 * receipt R h + 8 * (G.degree h - 9) + 72 ≤ 12 * G.degree h := by
  by_cases d : G.degree h = 7
  · have c := seven_cap geo d (fun w => quiet (.inl w))
      (fun e => quiet (.inr ⟨_, .inl e⟩))
    simp only [receipt, give, d, ite_true]
    omega
  have large : 8 ≤ G.degree h := by omega
  simp only [receipt, give, d, large, ite_false, ite_true]
  by_cases n : G.degree h = 8
  · have c := Octagon.eight_cap geo n (fun e => quiet (.inr ⟨_, .inr e⟩))
    omega
  have := above_total (h := h) geo (by omega)
  omega

variable [Fintype W]

omit geo [Finite W] in
theorem total (R : Data G) :
    ∑ p ∈ Fives G, contribution R p = ∑ h ∈ LargeFaces G, receipt R h := by
  have left : ∑ p ∈ Fives G, contribution R p = ∑ p, contribution R p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ off
    have d : five G p = false := by simpa [Fives, five] using off
    exact Finset.sum_eq_zero fun h _ => by simp [give, seven_zero R h d, above_zero R h d]
  have right : ∑ h ∈ LargeFaces G, receipt R h = ∑ h, receipt R h := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro h _ off
    have d : G.degree h < 7 := by simpa [LargeFaces] using off
    exact Finset.sum_eq_zero fun p _ => by
      simp only [give]; split_ifs <;> omega
  have adj (h : W) : G.neighborFinset h = Finset.univ.filter (G.Adj h) := by ext; simp
  rw [left, right]
  simp only [contribution, receipt, adj, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun p _ => by rw [adj_comm]

def outstanding (R : Data G) : Finset W := (Fives G).filter (fun p => UnpaidSite R p)

variable (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
include euler

omit [Finite W] in
/-- Each upper bound on the deficit is usable with the same capacity proof. -/
theorem shortfall (quiet : ¬ Opportunity R) (cost : W → ℕ)
    (bound : ∀ p, G.degree p = 5 → 4 ≤ contribution R p + cost p) :
    144 + 8 * (∑ h ∈ LargeFaces G, (G.degree h - 9)) ≤ 3 * ∑ p ∈ Fives G, cost p := by
  have dirs : (Directions G).card = ∑ h ∈ LargeFaces G, G.degree h := by
    rw [Directions, Finset.card_sigma]
    exact Finset.sum_congr rfl fun h _ => card_neighborFinset_eq_degree G h
  have low := Finset.sum_le_sum (s := Fives G) fun p e => bound p (Finset.mem_filter.mp e).2
  have high := Finset.sum_le_sum (s := LargeFaces G) fun h e =>
    capacity (h := h) geo quiet (Finset.mem_filter.mp e).2
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at low high
  rw [total] at low
  omega

omit [Finite W] in
theorem outstanding_bound (quiet : ¬ Opportunity R) :
    36 + 2 * (∑ h ∈ LargeFaces G, (G.degree h - 9)) ≤ 3 * (outstanding R).card := by
  have c := shortfall geo euler quiet (fun p => if UnpaidSite R p then 4 else 0)
    (by intro p dp; split; · omega
        exact (clean_pays geo dp (by assumption)).trans (Nat.le_add_right _ _))
  simp only [← Finset.sum_filter, outstanding, Finset.sum_const, smul_eq_mul] at c ⊢
  omega

omit [Finite W] in
theorem find_opportunity
    (few : 3 * (outstanding R).card < 36 + 2 * (∑ h ∈ LargeFaces G, (G.degree h - 9))) :
    Opportunity R := by
  by_contra quiet
  exact few.not_ge (outstanding_bound geo euler quiet)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
