import MettapediaFourColor.LocalPortSweep

/-!
# Reading a disk in the other direction

Keep site zero fixed. Site i becomes −i and gap i becomes −i−1.
The same shores then work in both directions. Each interval
exchange is realized by whole components with an oppositely
oriented return.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts


private theorem rev_next (i : Fin k) : i.rev + 1 = -i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [← Fin.last_sub,sub_add_eq_add_sub,Fin.last_add_one,zero_sub]

private theorem rev_gap (i : Fin k) : -(i+1) = i.rev := by
  rw [neg_add,← rev_next,add_neg_cancel_right]

private theorem rev_side (i j l : Fin k) :
    between i.rev j.rev (-l) ↔ between i j l := by
  by_cases h : l = 0
  · subst l
    simp [between]
  have hl := Fin.val_ne_zero_iff.mpr h
  simp only [between, Fin.lt_def, Fin.le_def, Fin.val_rev, Fin.val_neg,h,↓reduceIte]
  omega

private theorem rev_separates (h : Separates H p a z i j) :
    Separates H p a (fun x => z (-x)) i.rev j.rev := by
  obtain ⟨b,t,r⟩ := h
  refine ⟨b,t,fun x => ?_⟩
  simpa only [neg_neg] using (r (-x)).trans (rev_side i j (-x)).symm

theorem reverse_divides (c : Divides H z) : Divides H (fun x => z (-x)) := by
  intro p a i turn
  have act : Turn (p ∘ z) a i.rev := by
    simpa only [Turn,Function.comp_apply,rev_next,rev_gap] using Ne.symm turn
  obtain ⟨j,ne,other,s⟩ := c p a i.rev act
  refine ⟨j.rev,fun e => ne (by rw [← e,Fin.rev_rev]),?_,?_⟩
  · have h : -j.rev = j+1 := by rw [← rev_gap,neg_neg]
    simpa only [Turn,Function.comp_apply,rev_next,h,neg_neg] using Ne.symm other
  simpa only [Fin.rev_rev] using rev_separates s

theorem reverse (c : PlanarCuts H z) : PlanarCuts H (fun x => z (-x)) where
  rim i := by
    simpa only [rev_next,rev_gap] using (c.rim i.rev).symm
  divides := reverse_divides c.divides
  reflect := by
    intro p a i j ne s f flat
    have t : Separates H p a z i.rev j.rev := by
      simpa only [neg_neg] using rev_separates s
    obtain ⟨l,r⟩ := c.reflect (Fin.rev_injective.ne ne) t f flat
    simpa only [rev_next,rev_gap] using And.intro r l

theorem oriented [Finite W] (c : PlanarCuts H z) (ok : Vertex.Proper H p)
    (nz : a ≠ 0) (turn : Turn (p ∘ z) a i) :
    ∃ j, bit a (p (z i)) ≠ bit a (p (z j)) ∧ Turn (p ∘ z) a j ∧
      ∃ q, Vertex.Route H p q ∧ q ∘ z = interval (p ∘ z) a i j := by
  obtain ⟨j,pair,_⟩ := c.paired turn
  refine ⟨j,c.direction pair,c.turns pair.symm,?_⟩
  obtain ⟨s,t,r⟩ := pair.2
  refine ⟨_,sweep.route nz (Flat.run ok nz (show Flat H p a s from t)),?_⟩
  funext l
  simp only [Function.comp_apply,paint,interval]
  by_cases e : s (z l) = 0
  · have off : ¬ between i j l := mt (r l).mpr (not_not.mpr e)
    unfold between at off
    simp only [e,off,↓reduceIte]
  have on := (r l).mp e
  unfold between at on
  simp only [e,on,↓reduceIte]

end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
