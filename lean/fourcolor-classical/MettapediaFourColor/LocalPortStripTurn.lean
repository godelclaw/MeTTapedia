import MettapediaFourColor.LocalPortStripTransfer

/-!
# Turn the end of the strip around the same rim vertex
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Turn
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def Finish (w : Word 12) (t s : Ink) :=
  ∃ r e : Ink, r ≠ t ∧ r ≠ s ∧ e ≠ t ∧ e ≠ r ∧
    r ≠ w 5 ∧ r ≠ w 6 ∧ r ≠ w 7 ∧ e ≠ w 3 ∧ e ≠ w 4 ∧ e ≠ w 5

def Fill (w : Word 12) := Prefix w 9 (Finish w)

def cap (t s : Ink) :=
  let no := skipSite 11
  someOf (Parallel.next t s) fun r => no 5 r &&& no 6 r &&& no 7 r &&&
  someOf (Parallel.next t r) fun e => no 3 e &&& no 4 e &&& no 5 e

def fillMask := test 11 9 cap

theorem fill_sound : Ternary.Sound (k := 11) Fill fillMask := by
  intro w hw ok h
  refine stop (transfer hw ok _ ?_ h)
  intro t s tail
  simp only [cap,seen_some,seen_and,read_skip hw ok,Parallel.next,
    List.mem_filter,decide_eq_true_eq,contains,true_and] at tail
  obtain ⟨r,⟨rt,rs⟩,⟨⟨r5,r6⟩,r7⟩,e,⟨et,er⟩,⟨e3,e4⟩,e5⟩ := tail
  exact ⟨r,e,rt,rs,et,er,r5.symm,r6.symm,r7.symm,e3.symm,e4.symm,e5.symm⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.BentStrip.Turn
