import MettapediaFourColor.StraightPoleWindows
import MettapediaFourColor.StraightPoleHotCover

/-!
# Two opposite pairs suffice on an eight-position rim
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

theorem eight_window (f : Index 3 → ℕ) (one : ∀ i, f i ≤ 1) (many : 4 < ∑ i, f i) :
    ∃ i, f i = 1 ∧ f (i+1) = 1 ∧ (f (i+4) = 1 ∨ f (i+5) = 1) := by
  by_contra! h
  have block (i : Index 3) : f i + f (i+1) + f (i+4) + f (i+5) ≤ 2 := by
    have low := h i
    have high := h (i+4)
    rw [show i+4+1 = i+5 by abel,
      show i+4+4 = i by rw [add_assoc,show (4 : Index 3)+4 = 0 by decide,add_zero],
      show i+4+5 = i+1 by rw [add_assoc,show (4 : Index 3)+5 = 1 by decide]] at high
    have a := one i
    have b := one (i+1)
    have c := one (i+4)
    have d := one (i+5)
    omega
  have rot (a : Index 3) : (∑ i, f (i+a)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight a) f
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => block i
  simp only [Finset.sum_add_distrib,rot,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Fintype.card_fin] at total
  omega

open Port.Wheel Parallel Ternary

include geo in
theorem eight_fit (d : G.Dart) (deg : G.degree d.fst = 3 + 5)
    (low : ∀ i : Index 3, G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6)
    (many : 4 < ∑ i : Index 3, pent G (petal R d i)) : FitsRim R d.fst := by
  obtain ⟨i,a,b,c⟩ := eight_window _ (fun _ => pent_le _) many
  let S := Finset.univ.filter fun i : Index 3 => G.degree (petal R d i) = 5
  have mem {u : Index 3} (h : pent G (petal R d u) = 1) : u ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold pent at h
    split at h <;> first | assumption | contradiction
  rcases c with c|c
  · have sub : ({i,i+1,i+4} : Finset _) ⊆ S :=
      Finset.insert_subset (mem a) (Finset.insert_subset (mem b)
        (Finset.singleton_subset_iff.mpr (mem c)))
    apply fit_rim geo mirrorEight_order mirrorEight_repair d deg low (i+1)
    exact fun j h => sub ((by decide +kernel : ∀ i j : Index 3, mirrorEight.width j = 1 →
      i+1-j ∈ ({i,i+1,i+4} : Finset _)) i j h)
  have sub : ({i,i+1,i+5} : Finset _) ⊆ S :=
    Finset.insert_subset (mem a) (Finset.insert_subset (mem b)
      (Finset.singleton_subset_iff.mpr (mem c)))
  apply fit_rim geo splitEight_order splitEight_repair d deg low (i+1)
  exact fun j h => sub ((by decide +kernel : ∀ i j : Index 3, splitEight.width j = 1 →
    i+1-j ∈ ({i,i+1,i+5} : Finset _)) i j h)

end
end FourColor.Augment.Local.Straight.Surround
