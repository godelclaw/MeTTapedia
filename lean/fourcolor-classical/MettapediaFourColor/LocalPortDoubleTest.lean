import MettapediaFourColor.LocalPortDirected
import MettapediaFourColor.LocalPortTieCuts
import MettapediaFourColor.LocalPortOptions

/-!
# Reading a four-petal filling

The first five positions of the word are the exposed seams.
The last three are the retained neighbours R,M,L of a seven.
A filling is written with the hub first and the four petals next.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie.Double
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink band)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Fin.NatCast
abbrev Able : Word 8 → Prop := Ready (n := 2)

def petals (w : Word 8) (d : ℕ) (i : ℕ) : Ink :=
  if i = 0 then w 7 else band d i

abbrev Good (w : Word 8) (d : ℕ) :=
  let h := band d 0
  let f := petals w d
  h ≠ w 5 ∧ h ≠ w 6 ∧ h ≠ w 7 ∧ f 4 ≠ w 5 ∧
  ∀ i : Fin 4, f i.val ≠ f (i.val+1) ∧ f (i.val+1) ≠ h ∧
    f (i.val+1) ≠ see (n := 2) w i.val ∧ f (i.val+1) ≠ see (n := 2) w (i.val+1)

theorem direct {w : Word 8} (d : ℕ) (works : Good w d) : DiskReaches Able w := by
  obtain ⟨hr,hm,hl,fin,step⟩ := works
  refine Reaches.via (stop ⟨band d 0,hr,hm,hl,petals w d 4,
    ⟨petals w d,rfl,rfl,?_⟩,fin⟩)
  intro i _ hi
  exact step ⟨i,hi⟩

abbrev Simple (w : Word 8) :=
  ([02312,02321,02323,03212,03232].any fun d => decide (Good w d)) = true

theorem simple {w : Word 8} (h : Simple w) : DiskReaches Able w := by
  obtain ⟨d,_,ok⟩ := List.any_eq_true.mp h
  exact direct d (of_decide_eq_true ok)

end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie.Double
