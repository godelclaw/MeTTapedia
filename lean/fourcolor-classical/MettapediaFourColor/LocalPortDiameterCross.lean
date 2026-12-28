import MettapediaFourColor.LocalPortThreeFivesAnchor

/-!
# A common vertex for paths between alternating terminals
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

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

/-- The gap after t separates the two starts. Any interval from this
gap that respects both connections would have to end at t itself. -/
abbrev Across (i j k l t : Fin 6) :=
  ((t = i ∧ t + 1 = j) ∨ (t = j ∧ t + 1 = i)) ∧
  ∀ r : Fin 6, (between t r i ↔ between t r k) →
    (between t r j ↔ between t r l) → r = t

theorem along {K : SimpleGraph W} (sub : K ≤ H) {x y : W}
    (path : K.Reachable x y) {f : W → Ink} {m : W → F2}
    (flat : ∀ ⦃u v⦄, H.Adj u v → bit a (f u) = bit a (f v) → m u = m v)
    (constant : ∀ v, K.Reachable x v → f v = f x) : m x = m y := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | @tail y z h e ih =>
    have r : K.Reachable x y := by rwa [reachable_iff_reflTransGen]
    have eq := (constant _ r).trans (constant _ (r.trans e.reachable)).symm
    exact ih.trans (flat (sub e) (congrArg (bit a) eq))

theorem intersect (disk : Divides H z) {t : Fin 6} (ac : Across i j k l t)
    {K L : SimpleGraph W} (s : K ≤ H) (u : L ≤ H)
    (ik : K.Reachable (z i) (z k)) (jl : L.Reachable (z j) (z l)) :
    ∃ v, K.Reachable (z i) v ∧ L.Reachable (z j) v := by
  by_contra! no
  let f (v : W) : Ink := if K.Reachable (z i) v then 0 else ink 2
  have x (v) (h : K.Reachable (z i) v) : f v = 0 := ite_eq_left h
  have y (v) (h : L.Reachable (z j) v) : f v = ink 2 := ite_eq_right (fun k => no v k h)
  have jump : Turn (f ∘ z) (ink 1) t := by
    simp only [Turn,Function.comp_apply]
    have hi := x _ Reachable.rfl
    have hj := y _ Reachable.rfl
    rcases ac.1 with h|h
    · rw [h.2,h.1,hi,hj]; decide +kernel
    · rw [h.2,h.1,hi,hj]; decide +kernel
  obtain ⟨r,ne,_,m,flat,read⟩ := disk f (ink 1) t jump
  have e := along s ik flat (fun v h => (x v h).trans (x _ Reachable.rfl).symm)
  have g := along u jl flat (fun v h => (y v h).trans (y _ Reachable.rfl).symm)
  exact ne (ac.2 r (by rw [← read,← read,e]) (by rw [← read,← read,g]))

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
