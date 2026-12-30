import MettapediaFourColor.StraightAngleCases
import MettapediaFourColor.StraightAngleLift

/-!
# A degree word at each oriented edge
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

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


open scoped Fin.NatCast
abbrev Word := Fan ℕ

abbrev turnWord : Equiv.Perm Word := spin (Equiv.refl _)

def raw (R : Data G) (d : G.Dart) : Word :=
  (G.degree d.fst, fun i => code ((R.vertexRotation.symm ^ i) d))

omit [Finite W] in
theorem raw_turn (R : Data G) : Turns turnWord (raw R) R := by
  intro d
  apply Prod.ext
  · exact congrArg (fun v => G.degree v) (previous_fst R d)
  funext i
  change code ((R.vertexRotation.symm ^ i) (R.vertexRotation.symm d)) =
    code ((R.vertexRotation.symm ^ (i+1)) d)
  rw [zpow_add_one,Equiv.Perm.mul_apply]

variable (d : G.Dart) (num : G.degree d.fst = n + 5)
include geo num

theorem at_index (i : ℤ) :
    (R.vertexRotation.symm ^ i) d = spoke (n := n) R d (i • 1) := by
  induction i using Int.induction_on with
  | zero => rw [zero_zsmul,spoke_zero]; rfl
  | succ i ih =>
    rw [add_comm _ (1:ℤ),zpow_add,zpow_one,Equiv.Perm.mul_apply,ih,retreat geo d num,
      add_zsmul,one_zsmul,add_comm]
  | pred i ih =>
    rw [sub_eq_neg_add,zpow_add,zpow_neg_one,Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def,Equiv.symm_symm,ih,advance geo d num,
      add_zsmul,neg_one_zsmul,sub_eq_neg_add]

omit geo num in
theorem copies (k : ℕ) : k • (1 : Index n) = (k : Index n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,ih]
    apply Fin.ext
    rw [Fin.val_add,Fin.val_natCast,Fin.val_natCast,Fin.val_one, Nat.mod_add_mod]

theorem returns (i : ℤ) :
    (R.vertexRotation.symm ^ (i + (G.degree d.fst : ℤ))) d =
      (R.vertexRotation.symm ^ i) d := by
  rw [at_index geo d num, at_index geo d num,num, add_zsmul,natCast_zsmul,copies,
    Fin.natCast_self,add_zero]

theorem raw_code (i : ℤ) : (raw R d).2 i = rowTier R d (i • 1 : Index n) := by
  simp only [raw, at_index geo d num, spoke_code]

omit geo num in
def rowOf (x : Word) (i : Index n) := x.2 i.val

theorem raw_row : rowOf (n := n) (raw R d) = rowTier R d := by
  funext i
  rw [rowOf,raw_code geo d num,natCast_zsmul,copies,Fin.cast_val_eq_self]

omit geo num in
def WellFormed (x : Word) :=
  ∃ n : ℕ, x.1 = n + 5 ∧ (∀ i : ℤ, x.2 i = rowOf (n := n) x (i • 1)) ∧
    (∀ i, Tag (x.2 i)) ∧ Allowed (n := n) (rowOf x)

open EndCount (QuietWings)
omit [Finite W]
variable [Fintype W]

theorem raw_well (t : Tight R) (safe : Guards R) (noTurn : ¬SoleTurn G)
    (quiet : QuietWings G) (no : ¬Supplies R) : WellFormed (raw R d) := by
  refine ⟨n,num,?_,fun i => isTag _,?_⟩
  · intro i
    rw [raw_row geo d num,raw_code geo d num]
  rw [raw_row geo d num]
  exact allowed geo d num t safe noTurn quiet no

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
