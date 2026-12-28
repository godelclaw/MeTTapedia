import MettapediaFourColor.LocalPortRimShort
import MettapediaFourColor.LocalPortSeamRestore
import MettapediaFourColor.LocalPortProfile

/-!
# Keeping both edges at the moving position
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k]
variable {l : ℕ} [NeZero l]

namespace Row
variable {u v : Index n → ℕ} (f : Fits u k) (g : Fits v l) (d : ∀ i, u i ≤ v i)


open RimStep

include f in
theorem slot_before (i : Index n) : (shell u k).start i - 1 =
    (shell u k).slot (i-1) (u (i-1) - 1) := by
  apply sub_eq_iff_eq_add.mpr
  rw [← Layout.step,Nat.sub_add_cancel (f.pos _)]
  have h := ((ordered f).meet (i-1)).symm
  rw [sub_add_cancel] at h
  exact h

theorem slot_after (i : Index n) : (shell u k).start i + 1 = (shell u k).slot i 1 :=
  by rw [show 1 = 0+1 from rfl,Layout.step,Layout.first]

include f g d

theorem edges_at (i : Index n) (left : u (i-1) = v (i-1))
    (right : u i = v i ∨ 1 < u i) :
    ∃ I : Insertion k l, I.pos = atSlot f g d ∧ Flanks I ((shell u k).start i) := by
  obtain ⟨I,eq⟩ := insertion f g d
  refine ⟨I,eq,?_,?_⟩
  · rw [eq,seams f g d i,slot_before f,slot_before g,aligned f g d _ _ (by have := f.pos (i-1); omega),left]
  rw [eq,seams f g d i,slot_after,slot_after]
  by_cases h : 1 < u i
  · exact aligned f g d _ _ h
  have one : u i = 1 := by have := f.pos i; omega
  have both : v i = 1 := (right.resolve_right h).symm.trans one
  have end1 := (ordered f).meet i
  have end2 := (ordered g).meet i
  change (shell u k).slot i (u i) = _ at end1
  change (shell v l).slot i (v i) = _ at end2
  rw [one] at end1
  rw [both] at end2
  rw [end1,end2,seams]

theorem via_short (i : Index n) (left : u (i-1) = v (i-1))
    (right : u i = v i ∨ 1 < u i) (law : (shell v l).Via i) :
    ∀ w, Proper w → Reaches (Guarded ((shell u k).start i) (shell u k).Ready) w := by
  obtain ⟨I,eq,edges⟩ := edges_at f g d i left right
  refine edges.shorten I (Q := (shell v l).Ready) ?_ ?_
  · rw [eq]
    exact fun _ => erase f g d
  rw [eq,seams]
  exact law

end Row
end
end FourColor.Augment.Local.Port.Wheel
