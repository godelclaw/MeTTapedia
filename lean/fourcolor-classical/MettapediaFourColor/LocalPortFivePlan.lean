import MettapediaFourColor.LocalPortFiveReach

/-!
# Choosing every destination and every diagonal together

First transport the outstanding holes. At those destinations keep
every other vertex restored and use the exact product on the new
orbit. The two stages give a single sequence on the original exterior.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable [G.LocallyFinite] [Fintype W] [DecidableEq W]

theorem Best.plan (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ j ∈ s, G.degree j = 5)
    (f : W → W) (paths : ∀ x ∈ t, (links G s).Reachable x (f x))
    (a : W → W) (start : ∀ y ∈ t.image f, G.Adj y (a y)) :
    Set.InjOn f (↑t : Set W) ∧
    ∃ z, Family R (t.image f) z ∧ (∀ y ∈ t.image f, z y 0 = a y) ∧
    ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (t.image f) r ∧
      (∀ y ∈ t.image f, r (z y 0) = r (z y 2)) ∧
      let E := erase G (· ∈ t.image f)
      let Z := slice E (Vertex.Route E r)
      5 ^ t.card * (hit Z z (t.image f)).card = Z.card := by
  obtain ⟨v,w,c⟩ := b.all_paths d five f paths
  have eq := b.same_size c
  have deg : ∀ y ∈ t.image f, G.degree y = 5 := fun y m => five y (c.sub m)
  obtain ⟨z,l,yes⟩ := family d.geo deg (c.separate_at_minimum d deg) a start
  obtain ⟨r,h,u,ok,ties⟩ := c.choose l d
  have best' : Best G s p (t.image f) r := ⟨c.sub,h,ok,c.least⟩
  refine ⟨Finset.card_image_iff.mp eq.symm,z,l,yes,r,
    w.trans (reopen_route c.sub c.ok u),best',ties,?_⟩
  rw [eq]
  exact best'.fraction l d

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
