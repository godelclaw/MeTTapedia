import MettapediaFourColor.LocalPortRayLink

/-! # Euler forces a row from the number of triple endpoints -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {d : ℕ} [NeZero d] {W : Type} {G : SimpleGraph W} {R : Data G}
  {b c h p q t u v x y z : W} {s : Finset W} {r : Fin d → W}
variable [Fintype W] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)

def places (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (p : W) :=
  Finset.univ.filter (fun h => EndAt G s h p)

def receipts (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :=
  ∑ p ∈ Fives G, (places G s p).card

def deficit (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :=
  ∑ p ∈ Fives G, (2 - (places G s p).card)

def excess (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :=
  ∑ p ∈ Fives G, ((places G s p).card - 2)

theorem exchange (sub : s ⊆ Fives G) : (∑ h, load G s h) = receipts G s := by
  have eq (h : W) : load G s h = ∑ p, unit G s h p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ m
    exact ite_eq_right (fun e => m (G.mem_neighborFinset _ _ |>.mpr e.2.2.1))
  simp_rw [eq]
  rw [Finset.sum_comm]
  symm
  have row (p : W) : (places G s p).card = ∑ h, unit G s h p := by
    simp [unit,places,Finset.sum_boole]
  unfold receipts
  simp_rw [row]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ no
  exact Finset.sum_eq_zero fun _ _ => ite_eq_right (fun e => no (sub e.2.1))

theorem audit (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :
    receipts G s + deficit G s = 2 * (Fives G).card + excess G s := by
  have t : 2 * (Fives G).card = ∑ _p ∈ Fives G, (2:ℕ) := by
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  unfold receipts deficit excess
  rw [t,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by omega

include geo
theorem capacity (e : Euler G) :
    24 + ∑ h, 2 * (G.degree h - 6) = 2 * (Fives G).card := by
  have t (h : W) : 2 * (6 - (G.degree h : ℤ)) +
      ↑(2 * (G.degree h - 6) : ℕ) = if G.degree h = 5 then 2 else 0 := by
    have := geo.minimum_degree h
    split <;> omega
  have u := Finset.sum_congr (s₁ := Finset.univ) rfl fun h _ => t h
  unfold Euler at e
  rw [Finset.sum_add_distrib,← Finset.mul_sum,e,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_comm _ (2:ℤ)] at u
  change (24 : ℤ) + (∑ x, ↑(2 * (G.degree x - 6):ℕ)) = 2 * ↑(Fives G).card at u
  exact_mod_cast u

theorem required (e : Euler G) (sub : s ⊆ Fives G) (no : ¬Row R s) :
    24 + receipts G s ≤ 2 * (Fives G).card := by
  have bound := Finset.sum_le_sum (s := Finset.univ) fun h _ =>
    le_of_not_gt (fun n : 2 * (G.degree h - 6) < load G s h => no (overload geo n))
  rw [exchange sub] at bound
  exact (Nat.add_le_add_left bound 24).trans_eq (capacity geo e)

theorem supply (e : Euler G) (sub : s ⊆ Fives G)
    (low : deficit G s < 24 + excess G s) : Row R s := by
  by_contra no
  have := required geo e sub no
  have := audit G s
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
