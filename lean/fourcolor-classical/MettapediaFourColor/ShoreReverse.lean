import MettapediaFourColor.ShoreDisk
import MettapediaFourColor.LocalPortSweep

/-!
# Reversing the reading order of a planar disk
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.RingCut
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {H : SimpleGraph W} {R : Data H}
  {A B : Set W} {x y u v : W} {k : ℕ} [NeZero k] {z : Fin k → W}

open RimWord

def rev (i : Fin k) := -i-1

theorem rev_rev (i : Fin k) : rev (rev i) = i := by unfold rev; abel

theorem back_start (i : Fin k) : back z (rev i) = z (i+1) :=
  congrArg z (by unfold rev; abel)

theorem back_end (i : Fin k) : back z (rev i + 1) = z i :=
  congrArg z (by unfold rev; abel)

omit [NeZero k] in
theorem back_back (z : Fin k → W) : back (back z) = z := by
  ext i
  simp [back]

variable {p : W → Ink} {a : Ink} {i j : Fin k}

theorem flip_turn (h : Turn (p ∘ z) a i) : Turn (p ∘ back z) a (rev i) := by
  simpa only [Turn,Function.comp_apply,back_start,back_end] using h.symm

theorem gap_ne (h : i ≠ j) : rev i ≠ rev j :=
  fun e => h (by simpa only [rev_rev] using congrArg rev e)

theorem flip_separation (n : i ≠ j) (s : Separates H p a z i j) :
    Separates H p a (back z) (rev i) (rev j) := by
  obtain ⟨b,h,u⟩ := s
  refine ⟨b,h,toggle (b := b ∘ back z) (gap_ne n) ?_ ?_⟩
  · have zero : b (z 0) = 0 := by
      by_contra e
      have g := (u _).mp e
      simp [between] at g
    simpa [back] using zero
  intro r
  have eq : rev (rev r) = r := rev_rev _
  have f (i) : rev r = i ↔ r = rev i :=
    ⟨fun a => by rw [← a,eq],fun a => by rw [a,rev_rev]⟩
  simpa only [Function.comp_apply,back,show -(r+1) = rev r by unfold rev; abel,
    show -r = rev r+1 by unfold rev; abel,ne_comm (a := b (z (rev r+1))) (b := b (z (rev r))),
    f] using shore_jumps n (t := b ∘ z) u (rev r)

theorem reverse_disk (d : PlanarCuts H z) : PlanarCuts H (back z) := by
  constructor
  · intro l
    have e := (d.rim (-(l+1))).symm
    rw [show -(l+1)+1 = -l by abel] at e
    exact e
  · intro c v l h
    have first := flip_turn h
    rw [back_back] at first
    obtain ⟨r,n,g,e⟩ := d.divides c v _ first
    have res := flip_separation n.symm e
    have off := gap_ne n
    rw [rev_rev] at res off
    exact ⟨rev r,off,flip_turn g,res⟩
  intro c v l r n s f flat
  have branch := flip_separation n s
  rw [back_back] at branch
  have pair := d.reflect (gap_ne n) branch f flat
  rw [← back_back z] at pair
  simpa only [back_start,back_end] using pair.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
