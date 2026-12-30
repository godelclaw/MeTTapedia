import MettapediaFourColor.StraightAngleLink

/-!
# Equality supplies the joint tests, for all actual edges
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


open EndCount (QuietWings)
include geo

omit [Fintype W] in
theorem shared_site [Finite W] (noTurn : ¬SoleTurn G) (d : G.Dart) (num : G.degree d.fst = 7)
    (five : G.degree d.symm.fst = 5) (force : forced (rowOf (raw R d)) 0) :
    7 ∈ sidesOf (raw R d.symm) := by
  let _ := Fintype.ofFinite W
  rw [sides_raw]
  apply second geo _ five
  rw [raw_row geo d (n := 2) num] at force
  simp only [forced,decide_eq_true_eq,rowTier,(tier_of (geo.minimum_degree _)).1] at force
  have a := not_private geo noTurn d num (0-1)
  rw [sub_add_cancel,direct] at a
  exact a five force

theorem orientation (t : Tight R) (safe : Guards R) (noTurn : ¬SoleTurn G)
    (quiet : QuietWings G) (no : ¬Supplies R) (d : G.Dart) :
    Check (raw R d) (raw R d.symm) := by
  have a := geo.minimum_degree d.fst
  have num : G.degree d.fst = G.degree d.fst - 5 + 5 := by omega
  refine ⟨raw_well geo d num t safe noTurn quiet no,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show (raw R d.symm).1 = G.degree d.snd from rfl, chop geo]
    rfl
  · simpa only [raw,zpow_one,zpow_neg_one,Equiv.Perm.inv_def,Equiv.symm_symm,nearR,nearL] using
      (other geo d).symm
  · intro l r
    rw [quote_raw geo, show quoteAt (raw R d.symm) (raw R d) = ask R d.symm by
      simpa only [Dart.symm_symm] using quote_raw geo d.symm]
    exact flat_edge d t l r
  · intro l r
    rw [sides_raw]
    simpa only [raw,zpow_neg,zpow_two,Equiv.Perm.inv_def,Equiv.Perm.mul_apply,
      Equiv.symm_symm] using! fun free => (linked geo d safe l r).2.1 free |>.2.2
  · exact shared_site geo noTurn d
  · intro l r h
    change G.degree d.fst = 7 at l
    rw [raw_row geo d (n := 2) l] at h
    rw [raw_row geo d (n := 2) l,cite geo d l.ge r]
    simpa only [spoke_zero] using seven_spoke geo d t noTurn l h 0
  · intro k deg l r
    change 8 ≤ G.degree d.fst at l
    change G.degree d.fst = k + 5 at deg
    rw [raw_row geo d deg,cite geo d (by omega) r]
    simpa only [spoke_zero] using high_spoke geo d deg t safe l 0

theorem compatible (t : Tight R) (safe : Guards R) (noTurn : ¬SoleTurn G)
    (quiet : QuietWings G) (no : ¬Supplies R) : Fits Compatible (raw R) := by
  have proof := orientation geo t safe noTurn quiet no
  exact fun d => ⟨proof d, by simpa only [Dart.symm_symm] using proof d.symm⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
