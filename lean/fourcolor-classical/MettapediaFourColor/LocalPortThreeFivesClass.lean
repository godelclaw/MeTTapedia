import MettapediaFourColor.LocalPortThreeFivesPattern
import MettapediaFourColor.LocalPortMomentClass

/-!
# Exact image of a single Kempe class at three pentagons
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} [Finite W] {H : SimpleGraph W} {z : Fin 6 → W} {p : W → Ink}

theorem name_target (t : Word 6) (ok : Vertex.Proper H p) (e : p ∘ z = normal t) :
    ∃ q, Vertex.Route H p q ∧ q ∘ z = t := by
  let f := Moment.fix (t 0) (t 5)
  let g := Function.surjInv (show Function.Surjective f from Moment.fix_surj _ _)
  have inv : Function.RightInverse g f := Function.surjInv_eq _
  let q := g ∘ p
  have eq : f ∘ q = p := funext fun _ => inv _
  have good : Vertex.Proper H q := by
    intro x y xy h
    apply ok xy
    rw [← eq]
    exact congrArg f h
  have s : Vertex.Route H q (f ∘ q) := Crown.paint good _ _
  rw [eq] at s
  refine ⟨q,Moment.reverse good s,?_⟩
  apply Function.Injective.comp_left (Moment.fix_inj (t 0) (t 5))
  exact (congrArg (· ∘ z) eq).trans e

theorem reach {t w : Word 6} (h : Request t) (ok : Proper w) : Reaches (Can t) w := by
  intro W finite H z disk p hp read
  obtain ⟨q,r,c|c⟩ := any_live _ ((normalized h.1).mp h) _ ok disk p hp read
  · exact ⟨q,r,.inl c⟩
  obtain ⟨s,u,v⟩ := name_target t (Vertex.route_proper hp r) c
  exact ⟨s,r.trans u,.inr v⟩

theorem outside {w : Word 6} (ok : Proper w) (miss : ¬ Request w) :
    Reaches Fills w := by
  intro W finite H z disk p hp read
  have hw := anchors ok
  have good : Proper (normal w) := fun i e => ok i (Moment.fix_inj _ _ e)
  have yes : Seen first (normal w) := by
    by_contra no
    exact miss ((normalized ok).mpr ⟨hw,good,no⟩)
  let f := Moment.fix (w 0) (w 5)
  have r : Vertex.Route H p (f ∘ p) := Crown.paint hp _ _
  have h : (f ∘ p) ∘ z = normal w := congrArg (f ∘ ·) read
  obtain ⟨q,u,last⟩ := sweep_sound (rounds 5 1) base_sound _ hw good yes disk _
    (Vertex.route_proper hp r) h
  exact ⟨q,r.trans u,last⟩

/-- The six prescribed entries must occur together in the very same exterior field.
A different request may require a different route from the same start. -/
theorem exact_class (disk : Divides H z) (hp : Vertex.Proper H p)
    (rim : ∀ i, H.Adj (z i) (z (i + 1)))
    (shut : ∀ q, Vertex.Route H p q → ¬ Fills (q ∘ z)) (t : Word 6) :
    (∃ q, Vertex.Route H p q ∧ q ∘ z = t) ↔ Request t := by
  constructor
  · rintro ⟨q,path,rfl⟩
    by_contra no
    have good := Vertex.route_proper hp path
    obtain ⟨a,u,c⟩ := outside (fun i => good (rim i)) no disk q good rfl
    exact shut a (path.trans u) c
  intro h
  obtain ⟨q,path,c⟩ := reach h (fun i => hp (rim i)) disk p hp rfl
  exact ⟨q,path,c.resolve_left (shut q path)⟩

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
