import MettapediaFourColor.LocalPortTileShort

/-!
# A single overlap determines the entire rim

Orient from the doubly covered five. Write one for a six and
zero for a five. Away from the overlap each window of three
has sum one. Reading away from the initial 01 therefore forces
the periodic word 010010... up to the last six.
-/
namespace FourColor.Augment.Local.Port.Wheel.Tile
open Mettapedia.GraphTheory.FourColor EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n m : ℕ} {p t w : Index n → ℕ}

def period (i : Index n) : ℕ := if i.val % 3 = 1 then 2 else 1

private def bit3 (k : ℕ) : ℕ := if k % 3 = 1 then 1 else 0

private theorem next3 (k : ℕ) : bit3 k + bit3 (k + 1) + bit3 (k + 2) = 1 := by
  unfold bit3
  split_ifs <;> omega

theorem periodic (b : Tiling p t w) (big : Tight p w m)
    (z : Index n) (hit : 2 ≤ mult p t z) : Shows p period := by
  obtain ⟨mid,left,_⟩ := singleton b big z hit
  have clear := (overlap b big z hit).2
  let r (k : ℕ) := z - (k : Index n)
  have read (k : ℕ) (hk : k < n + 5) :
      c p (r k) = bit3 k ∧ c p (r (k + 1)) = bit3 (k + 1) := by
    induction k with
    | zero =>
      simp [r,c,mid,left,bit3]
    | succ k ih =>
      have nz : r (k+1) ≠ z := by
        intro h
        have eq : ((k+1 : ℕ) : Index n) = 0 := sub_eq_self.mp h
        have val := congrArg Fin.val eq
        change (k+1) % (n+5) = 0 at val
        rw [Nat.mod_eq_of_lt hk] at val
        omega
      obtain ⟨a,d⟩ := ih (by omega)
      have once : mult p t (r (k+1)) = 1 := by
        have := unique b big (r (k+1)) z nz
        have := b.all (r (k+1))
        omega
      have l : r (k+1) - 1 = r (k+2) := by
        unfold r
        rw [show k+2 = k+1+1 by omega,Nat.cast_add (k+1) 1,Nat.cast_one,sub_sub]
      have h : r (k+1) + 1 = r k := by simp [r,← sub_sub]
      rw [mult,l,h,clear,clear,d,a] at once
      have := next3 k
      have next : c p (r (k + 2)) = bit3 (k + 2) := by omega
      exact ⟨d,next⟩
  refine ⟨-z,fun i => ?_⟩
  have eq : -(i + -z) = r i.val := by
    unfold r
    rw [Fin.cast_val_eq_self]
    abel
  rw [eq]
  have atSlot := (read i.val i.isLt).1
  have small : p (r i.val) = 5 ∨ p (r i.val) = 6 :=
    or_iff_not_imp_left.mpr (six b big _)
  unfold bit3 c at atSlot
  unfold period
  split_ifs at * <;> omega

end
end FourColor.Augment.Local.Port.Wheel.Tile
