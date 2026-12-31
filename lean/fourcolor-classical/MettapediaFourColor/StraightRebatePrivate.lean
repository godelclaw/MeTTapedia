import MettapediaFourColor.StraightRebateSevenTest
import MettapediaFourColor.StraightSoleSpacing

/-!
# Locating the only possible private pentagon on a seven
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

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


variable {r : Fin 7 → W} (deg : G.degree v = 7) (row : RimAt R v r)

def rimTag (G : SimpleGraph W) [G.LocallyFinite] {k : ℕ} (u : Fin k → W) (i : Fin k) :=
  tier (station G (u i))

include geo deg row
theorem no_flank (nt : ¬SoleTurn G) (no : ¬Supplies R) (j : Fin 7)
    (p : station G (r j) = soleFive) : ¬flank (rimTag G r) j := by
  have t := row.add j
  have a : station G (r (0+j)) = soleFive := by rwa [zero_add]
  have z := Singles.outer geo nt deg t a
  obtain ⟨l,u⟩ := closedFree_of_no no
  simp only [flank,apart,rimTag,(tier_of (geo.minimum_degree _)).1,
    (tier_of (geo.minimum_degree _)).2.1]
  rintro (e|e|⟨b,c,h,q⟩|⟨b,c,h,q⟩)
  · exact z.1 e
  · exact z.2 e
  · exact apartFlank geo deg (t.add 4) l b c h a q
  exact apartFlank (reflect_geo geo) deg (backRow t 3) u b c h a q

theorem private_slot (nt : ¬SoleTurn G) (no : ¬Supplies R) (uniq : Singles.Unique G)
    (last : rimTag G r 6 = 7) :
    ∃ j : Index 2, (rimTag G r j = 5 ∨ j = 6) ∧ (rimTag G r j = 5 → ¬flank (rimTag G r) j) ∧
      (fun i => label (station G (r i))) = annotate (rimTag G r) j := by
  by_cases ex : ∃ j, station G (r j) = soleFive
  · obtain ⟨j,p⟩ := ex
    have e : rimTag G r j = 5 := (tier_of (geo.minimum_degree _)).1.mpr (sole_iff.mp p).1
    refine ⟨j,.inl e,fun _ => no_flank geo deg row nt no j p,?_⟩
    funext i
    by_cases same : i = j
    · subst i; simp [label,p,annotate,e]
    have ne : station G (r i) ≠ soleFive :=
      fun q => same (row.dist (uniq deg (row.spoke i) (row.spoke j) q p))
    simp [label,ne,annotate,same,rimTag]
  refine ⟨6,.inr rfl,fun e => by omega,?_⟩
  funext i
  have ne : station G (r i) ≠ soleFive := fun q => ex ⟨i,q⟩
  have h : ¬(i = 6 ∧ rimTag G r i = 5) := by rintro ⟨rfl,a⟩; omega
  rw [label,ite_eq_right ne,annotate,ite_eq_right h]
  rfl

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
