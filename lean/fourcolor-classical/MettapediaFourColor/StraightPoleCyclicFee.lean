import MettapediaFourColor.StraightPoleLowNet
import MettapediaFourColor.StraightPoleWingTotal

/-!
# A cyclic cancellation for rims of arbitrary length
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

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

open EndCount

def allowance (s : Station) : ℤ := if s = sixSite then 12 else 0
def loss (s : Station) : ℤ := if s = topSite then 44 else 0

theorem point_bound (p y q : Station) :
    onRim topSite (tier p) y (tier q) ≤
    44 - loss y + allowance p + allowance q - 2 * allowance y := by
  cases p <;> cases y <;> cases q <;> decide +kernel

theorem rim_bound (w : Index n → Station) :
    (∑ i, onRim topSite (tier (w i)) (w (i+1)) (tier (w (i+1+1)))) ≤
      44 * ((n : ℤ) + 5) - 44 * (tops (fun i => tier (w i)) : ℤ) := by
  have shift (f : Index n → ℤ) : ∑ i, f (i+1) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) f
  have eq : ∑ i, loss (w i) = 44 * (tops (fun i => tier (w i)) : ℤ) := by
    simp only [tops,Nat.cast_sum,Finset.mul_sum]
    have aux (s : Station) : loss s = 44 * ((if tier s = 7 then 1 else 0 : ℕ) : ℤ) := by
      cases s <;> decide +kernel
    exact Finset.sum_congr rfl fun i _ => aux (w i)
  have fee := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    point_bound (w i) (w (i+1)) (w (i+1+1))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at fee
  rw [shift (fun i => loss (w i)),shift (fun i => allowance (w (i+1))),
      shift (fun i => allowance (w i)),eq] at fee
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Index n) = n + 5 from Fintype.card_fin _,Nat.cast_add,Nat.cast_ofNat] at fee
  omega

def bill (G : SimpleGraph W) [G.LocallyFinite] (a : W) : ℤ :=
  net G a + 6 * (inward G a : ℤ) - 6 * (outward G a : ℤ)

omit [Fintype W] in
theorem inward_bound (a : W) : inward G a ≤ largeDegree G a := by
  rw [inward,largeDegree,Finset.card_filter]
  refine Finset.sum_le_sum fun b _ => ?_
  unfold EndCount.transfer
  split
  next h => simp [h.1]
  exact Nat.zero_le _

include geo in
theorem net_high (h : Guards R) (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) :
    net G d.fst =
      ∑ i : Index n, onRim topSite (rowTier R d i) (station G (places R d (i+1)))
        (rowTier R d (i+1+1)) := by
  rw [net_rim geo d num,(top_iff (geo.minimum_degree _)).mpr high]
  apply Finset.sum_congr rfl
  intro i _
  rw [no_bare_at_low geo h d (by omega), add_zero,
      show bare G d.fst = 0 by simp [bare,BareFive,show G.degree d.fst ≠ 5 by omega],sub_zero]

include geo in
theorem coarse_bill (h : Guards R) (high : 7 ≤ G.degree a) :
    bill G a ≤ 44 * (G.degree a : ℤ) - 38 * (largeDegree G a : ℤ) := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  have bd : net G d.fst ≤ 44 * ((n : ℤ) + 5) - 44 * (largeDegree G d.fst : ℤ) := by
    rw [net_high geo h d num high,← read_tops geo d num]
    exact rim_bound (fun i => station G (places R d i))
  have := inward_bound (G := G) d.fst
  change bill G d.fst ≤ 44 * (G.degree d.fst : ℤ) - 38 * (largeDegree G d.fst : ℤ)
  unfold bill
  omega

end Balance

end
end FourColor.Augment.Local.Straight.Surround
