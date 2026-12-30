import MettapediaFourColor.LocalPortSlopeCount
/-!
# Six impossible boundary words and their shorter returns
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

namespace Half

variable {b : Measure 8}

def Unseen (b : Measure 8) :=
  ∀ ⦃w : Rim⦄, 0 < b.mass w → ∀ ⦃x y j⦄, exceptH w x y j →
    ∀ i, i = 2 ∨ i = 5 → Six.signature (near w x y j) ≠ Six.signatures i

structure Quiet (b : Measure 8) : Prop where
  colors : Uniform b
  avoid : Avoid b
  left : Unseen b
  right : ¬Seen b 2

def Drop (b : Measure 8) (win : Rim → Prop) := ∀ w, 0 < b.mass w → ¬win w

def extra (win : Rim → Prop) (i : Fin 8) (v w : Rim) := win w ∨ Looks i w v

instance fillDec : DecidablePred fill := fun w => by
  unfold fill
  infer_instance

instance extraDec (win : Rim → Prop) [DecidablePred win] (i : Fin 8) (v : Rim) :
    DecidablePred (extra win i v) := fun w => by
  unfold extra Looks
  infer_instance

theorem Drop.extend {win : Rim → Prop} (d : Drop b win) (c : Uniform b)
    {v : Rim} (g : Missing b v) (i : Fin 8) :
    Drop b (extra win i v) := by
  unfold Drop extra
  rintro w pos (old|pat)
  · exact d w pos old
  exact g.avoid c pat pos

theorem Quiet.start (q : Quiet b) : Drop b fill := q.avoid

theorem Quiet.first (q : Quiet b) {w : Rim} (g : exceptH w C B C)
    (pat : Six.signature (near w C B C) = Six.signatures 2) : Missing b w :=
  Nat.eq_zero_of_not_pos fun p => q.left p g _ (.inl rfl) pat

theorem Quiet.second (q : Quiet b) {w : Rim} (g : exceptJ w 0 A C)
    (pat : Six.signature (far w A C) = Six.signatures 2) : Missing b w :=
  Nat.eq_zero_of_not_pos fun p => q.right ⟨_, _, _, _, p, g, pat⟩

theorem Quiet.tail (q : Quiet b) : Missing b ![0, A, B, A, C, A, 0, A] :=
  Nat.eq_zero_of_not_pos fun p => q.left p (x := C) (y := B) (j := 0)
    (by decide +kernel) _ (.inr rfl) rfl

theorem Quiet.ban0 (q : Quiet b) : Missing b ![0, A, 0, A, B, C, 0, A] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := B) (i := 4)
    q.avoid
    (by decide) (by decide +kernel) ?_)
  decide +kernel

theorem Quiet.ban1 (q : Quiet b) : Missing b ![0, A, B, 0, B, C, 0, A] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := B) (i := 0)
    q.avoid
    (by decide) (by decide +kernel) ?_)
  decide +kernel

theorem Quiet.ban2 (q : Quiet b) : Missing b ![0, A, B, C, A, C, B, C] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := C) (i := 0)
    q.avoid
    (by decide) (by decide +kernel) ?_)
  decide +kernel

theorem Quiet.ban3 (q : Quiet b) : Missing b ![0, A, B, C, A, B, C, B] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := B) (i := 0)
    q.avoid
    (by decide) (by decide +kernel) ?_)
  decide +kernel

theorem Quiet.ban4 (q : Quiet b) : Missing b ![0, A, 0, B, A, C, 0, B] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := C) (i := 0)
    (q.start.extend q.colors q.ban0 4)
    (by decide) (by decide +kernel) ?_)
  decide +kernel

theorem Quiet.ban5 (q : Quiet b) : Missing b ![0, A, B, 0, A, C, 0, B] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := C) (i := 0)
    (q.start.extend q.colors q.ban1 2)
    (by decide) (by decide +kernel) ?_)
  decide +kernel

theorem Quiet.ban6 (q : Quiet b) : Missing b ![0, A, 0, B, A, B, 0, B] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := C) (i := 0)
    (q.start.extend q.colors q.ban2 2)
    (by decide) (by decide +kernel) ?_)
  decide +kernel

theorem Quiet.ban7 (q : Quiet b) : Missing b ![0, A, B, 0, A, B, 0, B] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := C) (i := 0)
    (q.start.extend q.colors q.ban3 2)
    (by decide) (by decide +kernel) ?_)
  decide +kernel

theorem Quiet.ban8 (q : Quiet b) : Missing b ![0, A, 0, B, C, A, 0, A] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := C) (i := 0)
    (q.start.extend q.colors
      (q.first (w := ![0, A, 0, B, 0, A, 0, B]) (by decide +kernel) rfl) 3)
    (by decide) (by decide +kernel) ?_)
  decide +kernel

theorem Quiet.ban9 (q : Quiet b) : Missing b ![0, A, B, 0, C, A, 0, A] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := A) (i := 1)
    (q.start.extend q.colors q.tail 2)
    (by decide) (by decide +kernel) ?_)
  decide +kernel

end Half
end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
