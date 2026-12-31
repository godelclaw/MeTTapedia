import MettapediaFourColor.StraightRebateRates
import MettapediaFourColor.StraightCrownPair

/-!
# Charging the two opposite pairs together
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

open View


def extended (f : Index 1 → ℕ) (i : Index 1) :=
  f i = 5 ∧ f (i+1) = 5 ∧ f (i+2) = 7 ∧ f (i+3) = 5 ∧ f (i+4) = 5 ∧ f (i+5) = 7

theorem decoded {f : Index 1 → ℕ} (ok : ∀ i, Tag (f i)) (i : Index 1) :
    (atSite f i).digits = 557557 ↔ extended f i := by
  have t : ∀ j : Index 1,
      j+1+1 = j+2 ∧ j+1+1+1 = j+3 ∧ j-1-1 = j+4 ∧ j-1 = j+5 := by decide
  obtain ⟨a,b,c,d⟩ := t i
  have bound (j) : 5 ≤ f j ∧ f j ≤ 7 := by have := ok j; unfold Tag at this; omega
  have p := bound i
  have q := bound (i+1)
  have r := bound (i+2)
  have s := bound (i+3)
  have u := bound (i+4)
  have v := bound (i+5)
  have m : f (i+1+1+1) ≠ 0 := by rw [b]; omega
  simp only [atSite, View.digits, extended, ite_eq_right (by decide : 1 ≠ (0:ℕ)),
    ite_eq_right m]
  rw [b,a,c,d]
  omega

theorem shift_three {f : Index 1 → ℕ} (i : Index 1) :
    extended f (i+3) ↔ extended f i := by
  have t : ∀ j : Index 1,
      j+3+1 = j+4 ∧ j+3+2 = j+5 ∧ j+3+3 = j ∧ j+3+4 = j+1 ∧ j+3+5 = j+2 := by decide
  obtain ⟨a,b,c,d,e⟩ := t i
  rw [extended,extended,a,b,c,d,e]
  tauto

theorem five_digit {f : Index 0 → ℕ} (ok : ∀ i, Tag (f i)) (i : Index 0) (h : ℕ) :
    premium (atSite f i) h = 0 := by
  have bound (j) : f j ≤ 7 := by have := ok j; unfold Tag at this; omega
  have p := bound i
  have q := bound (i+1)
  have r := bound (i+1+1)
  have u := bound (i-1-1)
  have v := bound (i-1)
  have e : (atSite f i).digits ≠ 557557 := by
    simp only [atSite, View.digits, ite_true]
    omega
  exact ite_eq_right e

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

include geo

theorem key (rule : NoCrown R) (d : G.Dart) (num : G.degree d.fst = 6)
    (i : Index 1) (t : extended (rowTier R d) i) :
    farL R (spoke R d i).symm = 5 → farL R (spoke R d (i+3)).symm = 5 → False := by
  let z : Index 1 → W := places R d
  have e : (fun j => z (j+i)) = ![z i,z (i+1),z (i+2),z (i+3),z (i+4),z (i+5)] := by
    funext j
    rw [add_comm]
    fin_cases j <;> first | rfl | exact congrArg z (add_zero _)
  have row := (ordered geo d (n := 1) num).add i
  change RimAt R d.fst (fun j => z (j+i)) at row
  rw [e] at row
  have five (j : Index 1) (p : rowTier R d j = 5) : G.degree (z j) = 5 :=
    (tier_of (geo.minimum_degree _)).1.mp p
  have more : 7 ≤ G.degree (z (i+2)) :=
    (tier_of (geo.minimum_degree _)).2.2.mp t.2.2.1
  intro f g
  refine no_double geo rule num row (five i t.1) (five _ t.2.1) more
    (five _ t.2.2.2.1) (five _ t.2.2.2.2.1) ?_ ?_
  · have c : (⟨(d.fst,z i),row.spoke 0⟩ : G.Dart) = spoke R d i :=
      by apply Dart.ext; exact Prod.ext (by exact (spoke_centre R d i).symm) (by rfl)
    rw [c]; exact f
  have c : (⟨(d.fst,z (i+3)),row.spoke 3⟩ : G.Dart) = spoke R d (i+3) :=
    by apply Dart.ext; exact Prod.ext (by exact (spoke_centre R d (i+3)).symm) (by rfl)
  rw [c]; exact g

theorem opposed (rule : NoCrown R) (d : G.Dart) (num : G.degree d.fst = 6)
    (i : Index 1) :
    let t (j : Index 1) := premium (atSite (rowTier R d) j) (farL R (spoke R d j).symm)
    0 ≤ t i + t (i+3) := by
  intro t
  have tags (j : Index 1) : Tag (rowTier R d j) := isTag (spoke R d j)
  dsimp only [t,premium]
  simp only [decoded tags,shift_three]
  split
  · rename_i h
    have := key geo rule d num i h
    split_ifs with a b
    · exact (this a b).elim
    all_goals omega
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
