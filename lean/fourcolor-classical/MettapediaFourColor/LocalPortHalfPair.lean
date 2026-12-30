import MettapediaFourColor.LocalPortHalfZero
/-!
# Seven equalities from reversible component exchanges
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

namespace Half

variable {b : Measure 8}

theorem Quiet.send (q : Quiet b) {win : Rim → Prop} {w v : Rim}
    {a : Ink} {t : Fin 8 → F2} {i : Fin 8}
    (drop : Drop b win) (nz : a ≠ 0) (go : directs win w a t)
    (pat : Looks i (paint w a t) v) : b.mass w ≤ b.mass v :=
  ((push drop nz go).mass_le nz).trans_eq (q.colors pat)

namespace Quiet
variable (q : Quiet b)
include q

private theorem base0 : Missing b ![0, A, 0, B, A, 0, A, B] :=
  q.first (by decide +kernel) rfl

private theorem base1 : Missing b ![0, A, B, 0, A, 0, A, B] :=
  q.first (by decide +kernel) rfl

private theorem base2 : Missing b ![0, A, 0, B, C, B, A, B] :=
  q.second (by decide +kernel) rfl

private theorem base3 : Missing b ![0, A, 0, B, C, B, C, B] :=
  q.second (by decide +kernel) rfl

private theorem base4 : Missing b ![0, A, B, 0, C, B, A, B] :=
  q.second (by decide +kernel) rfl

private theorem base5 : Missing b ![0, A, B, 0, C, B, C, B] :=
  q.second (by decide +kernel) rfl

theorem pair0 :
    b.mass ![0, A, 0, B, A, 0, C, B] = b.mass ![0, A, B, 0, A, 0, C, B] := by
  let t : Fin 8 → F2 := ![0, 1, 1, 1, 1, 0, 1, 0]
  apply le_antisymm
  · refine q.send (a := B) (t := t) (i := 2)
      (q.start.extend q.colors q.base0 3
        |>.extend q.colors q.base2 3
        |>.extend q.colors q.base5 2)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel
  · refine q.send (a := B) (t := t) (i := 3)
      (q.start.extend q.colors q.base3 3
        |>.extend q.colors q.base4 2
        |>.extend q.colors q.base1 2)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel

theorem pair1 :
    b.mass ![0, A, 0, B, A, C, A, B] = b.mass ![0, A, 0, B, A, B, A, B] := by
  let t : Fin 8 → F2 := ![0, 0, 0, 1, 0, 0, 0, 1]
  apply le_antisymm
  · refine q.send (a := A) (t := t) (i := 3)
      (q.start.extend q.colors q.ban4 3)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel
  · refine q.send (a := A) (t := t) (i := 3)
      (q.start.extend q.colors q.ban6 3)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel

theorem pair2 :
    b.mass ![0, A, 0, B, A, B, A, B] = b.mass ![0, A, B, 0, A, B, A, B] := by
  let t : Fin 8 → F2 := ![0, 1, 1, 1, 1, 0, 1, 0]
  apply le_antisymm
  · refine q.send (a := B) (t := t) (i := 2)
      (q.start.extend q.colors q.base0 3
        |>.extend q.colors q.base2 3)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel
  · refine q.send (a := B) (t := t) (i := 3)
      (q.start.extend q.colors q.base0 3
        |>.extend q.colors q.base5 2)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel

theorem pair3 :
    b.mass ![0, A, B, 0, A, B, A, B] = b.mass ![0, A, B, 0, A, C, A, B] := by
  let t : Fin 8 → F2 := ![0, 0, 1, 0, 0, 0, 0, 1]
  apply le_antisymm
  · refine q.send (a := A) (t := t) (i := 2)
      (q.start.extend q.colors q.ban7 2)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel
  · refine q.send (a := A) (t := t) (i := 2)
      (q.start.extend q.colors q.ban5 2)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel

theorem pair4 :
    b.mass ![0, A, 0, B, A, C, B, A] = b.mass ![0, A, 0, B, A, C, 0, A] := by
  let t : Fin 8 → F2 := ![0, 1, 0, 0, 1, 1, 1, 1]
  apply le_antisymm
  · refine q.send (a := B) (t := t) (i := 3)
      (q.start.extend q.colors q.ban9 2)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel
  · refine q.send (a := B) (t := t) (i := 3)
      (q.start.extend q.colors q.ban8 3)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel

theorem pair5 :
    b.mass ![0, A, B, 0, A, B, C, B] = b.mass ![0, A, 0, B, A, B, C, B] := by
  let t : Fin 8 → F2 := ![0, 1, 1, 1, 1, 0, 1, 0]
  apply le_antisymm
  · refine q.send (a := B) (t := t) (i := 3)
      (q.start.extend q.colors q.base4 2
        |>.extend q.colors q.base5 2)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel
  · refine q.send (a := B) (t := t) (i := 2)
      (q.start.extend q.colors q.base2 3
        |>.extend q.colors q.base3 3)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel

theorem pair6 :
    b.mass ![0, A, B, 0, A, C, 0, A] = b.mass ![0, A, B, 0, A, C, B, A] := by
  let t : Fin 8 → F2 := ![0, 1, 0, 0, 1, 1, 1, 1]
  apply le_antisymm
  · refine q.send (a := B) (t := t) (i := 2)
      (q.start.extend q.colors q.ban9 2)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel
  · refine q.send (a := B) (t := t) (i := 2)
      (q.start.extend q.colors q.ban8 3)
      (by decide) ?_ (by unfold t Looks; decide +kernel)
    unfold directs changes t
    decide +kernel

end Quiet
end Half
end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
