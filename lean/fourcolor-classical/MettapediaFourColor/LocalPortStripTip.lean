import MettapediaFourColor.LocalPortStripTransfer

/-!
# Close the strip at the next outer tip
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Tip
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def Finish (w : Word 11) (t s : Ink) :=
  ∃ r : Ink, r ≠ t ∧ r ≠ s ∧ t ≠ w 4 ∧ r ≠ w 4 ∧ r ≠ w 5 ∧ r ≠ w 6

def Fill (w : Word 11) := Prefix w 8 (Finish w)

def cap (t s : Ink) :=
  let no := skipSite 10
  someOf (Parallel.next t s) fun r => no 4 t &&& no 4 r &&& no 5 r &&& no 6 r

def fillMask := test 10 8 cap

theorem fill_sound : Ternary.Sound (k := 10) Fill fillMask := by
  intro w hw ok h
  refine stop (transfer hw ok _ ?_ h)
  intro t s tail
  simp only [cap,seen_some,seen_and,read_skip hw ok,Parallel.next,
    List.mem_filter,decide_eq_true_eq,contains,true_and] at tail
  obtain ⟨r,⟨rt,rs⟩,⟨⟨t4,r4⟩,r5⟩,r6⟩ := tail
  exact ⟨r,rt,rs,t4.symm,r4.symm,r5.symm,r6.symm⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Tip
