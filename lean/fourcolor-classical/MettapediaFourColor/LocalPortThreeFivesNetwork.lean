import MettapediaFourColor.LocalPortThreeFivesContact

/-!
# All six contacts in one original field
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

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex

structure Network (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) : Prop where
  stripe_start : p ∘ z = stripe
  connected : ∀ a, Free a → ∀ i j, Mid i → Mid j → Linked H p z a i j
  separate : ∀ a, Free a → ∀ i j, Tip i → Tip j → i ≠ j → ¬Linked H p z a i j
  reroute : ∀ a b, Free a → Free b → a ≠ b → ∀ i j k, Tip i → Tip j → Tip k →
    i ≠ j → j ≠ k → i ≠ k → Linked H (Vertex.flip H p a (z i)) z b j k
  touch : ∀ a b, Free a → Free b → a ≠ b → ∀ i j, Tip i → Tip j → i ≠ j →
    Contact H p a b (z i) (z j)

theorem network (s : Watch H p z) : Network H p z :=
  ⟨s.initial,fun _ f _ _ u v => mids_together s f u v,
    fun _ f _ _ u v => tips_apart s f u v,
    fun _ _ f g ne _ _ _ u v w => must_join s f g ne u v w,
    fun _ _ f g ne _ _ u v => cross_contact s f g ne u v⟩

/-- Ordered by the two colours, a physical edge names a unique pair of tips. -/
theorem unique_source (net : Network H p z) (f : Free a) (u : Tip i) (v : Tip j)
    {t : W} (l : (chains H p a).Reachable (z i) t)
    (r : (chains H p a).Reachable (z j) t) : i = j :=
  Classical.byContradiction fun ne => net.separate _ f _ _ u v ne (l.trans r.symm)

structure FullClass (H : SimpleGraph W) (z : Fin 6 → W) (p : W → Ink) : Prop where
  exact_words : ∀ t, (∃ q, Vertex.Route H p q ∧ q ∘ z = t) ↔ Request t
  at_stripe : ∀ q, Vertex.Route H p q → q ∘ z = stripe → Network H q z

theorem striped (s : FullClass H z p) :
    ∃ q, Vertex.Route H p q ∧ Network H q z := by
  obtain ⟨q,r,c⟩ := (s.exact_words stripe).mpr ((classification alternating.1).mpr alternating)
  exact ⟨q,r,s.at_stripe q r c⟩

theorem complete_class [Finite W] (disk : Divides H z) (hp : Vertex.Proper H p)
    (rim : ∀ i, H.Adj (z i) (z (i + 1)))
    (shut : ∀ q, Vertex.Route H p q → ¬ Fills (q ∘ z)) :
    FullClass H z p := by
  have E := exact_class disk hp rim shut
  refine ⟨E, fun t r eq => network ⟨disk,eq,?_⟩⟩
  intro u path
  exact Or.inl ((E _).mp ⟨u,r.trans path.route,rfl⟩)

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
