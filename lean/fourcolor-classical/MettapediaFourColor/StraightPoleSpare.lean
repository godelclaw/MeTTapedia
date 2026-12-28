import MettapediaFourColor.StraightPoleLocalSave

/-!
# The amount left over after summing the flank estimate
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

variable {c d u : W}

/-- Three times the amount saved, after a basic charge of ten.
The pentagon terms cancel on summation around the rim. -/
def spare (p y q l : ℕ) := 3*l + 20*y - (10 + 10*p + 10*q)

variable {j k l m : ℕ}

theorem LocalSave.basic (s : LocalSave j k l m) :
    10 + 10*j + 10*l + spare j k l m = 3*m + 20*k ∧
    6 + 2*j + 2*l ≤ m + 8*k ∧
    (spare j k l m = 0 → j + k + l = 2) := by
  obtain ⟨_,_,_,_,_⟩ := s
  unfold spare
  omega

theorem LocalSave.next (s : LocalSave j k l m) (gap : j = 0 ∨ l = 0)
    (share : 5 ≤ m) (other : k = 0 → 9 ≤ m) :
    7 + 8*k ≤ spare j k l m := by
  obtain ⟨_,_,_,_,_⟩ := s
  unfold spare
  omega

theorem large_flank (high : 7 ≤ G.degree a) (az : G.Adj a z)
    (s : LocalSave j (pent G z) l (save G z)) (gap : j = 0 ∨ l = 0)
    (big : 7 ≤ G.degree b) (ab : G.Adj a b) (zb : G.Adj z b) :
    7 + 8 * pent G z ≤ spare j (pent G z) l (save G z) := by
  have joint : JointAt G z := ⟨a,b,ab.ne,az.symm,high,zb,big⟩
  apply s.next gap ((joint_loss joint).trans loss_le_save)
  intro x
  apply le_trans _ loss_le_save
  unfold pent at x
  unfold loss slot
  split_ifs at * <;> omega

theorem large_centre (high : 7 ≤ G.degree a) :
    20 ≤ spare j (pent G a) l (save G a) + 10*j + 10*l := by
  have b := (full_loss high).ge.trans loss_le_save
  unfold spare
  omega

end
end FourColor.Augment.Local.Straight.Surround
