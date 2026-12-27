import MettapediaFourColor.StraightPoleRim

/-!
# Exhaust the five neighbours of a seam
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port Port.Dual RimWord Port.Wheel
open Fin.NatCast
variable {n : ℕ}

theorem exhaust {s w a b i j y : W}
    (deg : G.degree s = 5) (ea : G.Adj s a) (eb : G.Adj s b)
    (ew : G.Adj s w) (ei : G.Adj s i) (ej : G.Adj s j)
    (ab : a ≠ b) (aw : a ≠ w) (ai : a ≠ i) (aj : a ≠ j)
    (bw : b ≠ w) (bi : b ≠ i) (bj : b ≠ j)
    (wi : w ≠ i) (wj : w ≠ j) (ij : i ≠ j)
    (ey : G.Adj s y) (ya : y ≠ a) (yb : y ≠ b) :
    y = w ∨ y = i ∨ y = j := by
  classical
  let S : Finset W := {a,b,w,i,j}
  have sub : S ⊆ G.neighborFinset s := by
    intro x h
    apply (G.mem_neighborFinset s x).mpr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
  have card : S.card = 5 := by simp [S,ab,aw,ai,aj,bw,bi,bj,wi,wj,ij]
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [G.card_neighborFinset_eq_degree,card,deg])
  have h : y ∈ S := eq.symm ▸ (G.mem_neighborFinset s y).mpr ey
  simpa only [S,Finset.mem_insert,Finset.mem_singleton,ya,yb,false_or] using h

theorem steps (i : Index n) : i-1 ≠ i+1 := by
  intro h
  have e : (0 : Index n) = 1+1 := by
    apply add_left_cancel (a := i)
    rw [add_zero,← add_assoc,← h,sub_add_cancel]
  have key := congrArg Fin.val e
  rw [Fin.val_zero,Fin.val_add_one,Fin.val_one] at key
  split at key
  next v =>
    have a := congrArg Fin.val v
    rw [Fin.val_one,Fin.val_last] at a
    omega
  omega

end
end FourColor.Augment.Local.Straight.Surround
