import MettapediaFourColor.LocalPortRimTransport

/-!
# Two separated boundary changes on one exterior field
-/
namespace FourColor.Augment.Local.Port.Dual.RimStep
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k]
  {j : Fin k} {z : Fin k → W} {t : W} {P : Word k → Prop}

variable {i : Fin k} {u : W}

/-- Local inequalities suffice, with no restriction on the lengths
of either arc beyond keeping the two neighbourhoods disjoint. -/
structure Apart (i j : Fin k) : Prop where
  ne : j ≠ i
  before : j-1 ≠ i
  after : j+1 ≠ i
  left : i-1 ≠ j-1 ∧ i-1 ≠ j+1

/-- Two distant pockets cannot use each other as their replacements.
Otherwise the first pocket's left neighbour must be one of the
other pocket's flanks. The two replacements may coincide. -/
theorem Pocket.free (h : Function.Injective z) (gap : Apart i j)
    (a : Pocket H z i u) (b : Pocket H z j t)
    (left : H.Adj (z (i-1)) u) : u ≠ z j ∧ t ≠ z i := by
  have far : i-1 ≠ j := by
    intro e
    exact gap.after (by rw [← e, sub_add_cancel])
  have missing : ¬ H.Adj (z j) (z i) := by
    intro edge
    have hu : z j = u := (a.neighbours _ edge.symm).resolve_right (by
      rintro (e|e)
      · exact far (h e.symm)
      · exact gap.before (by rw [h e,add_sub_cancel_right]))
    have ht : z i = t := (b.neighbours _ edge).resolve_right (by
      rintro (e|e)
      · exact gap.before (h e.symm)
      · exact gap.after (h e.symm))
    rw [← hu] at left
    rcases b.neighbours _ left.symm with e|e|e
    · exact (a.ring (i-1)).ne (by rw [sub_add_cancel,e,ht])
    · exact gap.left.1 (h e)
    · exact gap.left.2 (h e)
  exact ⟨fun e => missing (e ▸ a.edge.symm),fun e => missing (e ▸ b.edge)⟩

theorem Pocket.both [Finite W] (h : Function.Injective z) (gap : Apart i j)
    (a : Pocket H z i u) (b : Pocket H z j t)
    (l : H.Adj (z (i-1)) u) (r : H.Adj u (z (i+1)))
    (f : H.Adj (z (j-1)) t) (g : H.Adj t (z (j+1)))
    (cut : Divides H z) (hp : Vertex.Proper H p)
    (law : ∀ w, Proper w → Reaches (Lift j (Reaches (Lift i P))) w) :
    Can H z P := by
  obtain ⟨fu,ft⟩ := Pocket.free h gap a b l
  have fj := mt (a.unique j) gap.ne
  have bf := mt (a.unique (j-1)) gap.before
  have af := mt (a.unique (j+1)) gap.after
  have mid : put i u z j = z j := ite_eq_right gap.ne
  have prev : put i u z (j-1) = z (j-1) := ite_eq_right gap.before
  have next : put i u z (j+1) = z (j+1) := ite_eq_right gap.after
  have B : Pocket (remove H (z i)) (put i u z) j t := by
    refine ⟨⟨?_,?_⟩,a.outside l r,?_⟩
    · intro k e
      rw [mid,put] at e
      split at e
      · exact False.elim (fu e)
      · exact h e
    · rw [mid]
      exact ⟨fj,ft,b.edge⟩
    · intro x edge
      rw [mid] at edge
      rw [prev,next]
      exact b.neighbours x edge.2.2
  apply a.can.mp
  apply (can_reach (a.move cut)).mp
  apply B.apply (a.move cut) _ _ (restrict hp _) law
  · rw [prev]
    exact ⟨bf,ft,f⟩
  rw [next]
  exact ⟨ft,af,g⟩

end
end FourColor.Augment.Local.Port.Dual.RimStep
