import MettapediaFourColor.StraightTriadMatching

/-!
# Exchanges of ordinary places and reserve labels
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W} {S T U : Finset W} {F : W → W}

namespace Flower

/-- Ordinary places remain attached to actual requests throughout a walk.
The extra labels may temporarily visit a request without a separated rival. -/
structure Arrangement (G : SimpleGraph W) [G.LocallyFinite] (F : W → W)
    (T : Finset W) (f : ↥T → Place G) : Prop where
  inj : Function.Injective f
  covers : ∀ x ∈ places G F T, ∃ q, f q = x
  serves : ∀ (q : ↥T) v, f q = .inl v → send G F q.val v.1

def Marked (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W)
    (f : ↥T → Place G) := ∀ (q : ↥T) i, f q = .inr i → Sends G F T q.val

open Classical in
def Shift (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W)
    (f g : ↥T → Place G) :=
  ∃ (q r : ↥T), ∃ i v, f q = .inr i ∧ f r = .inl v ∧ send G F q.val v.1 ∧
    g = f ∘ Equiv.swap q r

variable {f g : ↥T → Place G}

theorem Packing.start (m : Packing G F T p) (mp : p ∈ T) :
    ∃ f, Arrangement G F T f ∧ Marked G F T f ∧ ∃ i, f ⟨p, mp⟩ = .inr i := by
  obtain ⟨u, inj, ok, cover⟩ := m
  have serve (q : ↥T) v (e : u q = .inl v) : send G F q.val v.1 := by
    have d := ok q
    rw [e] at d
    exact d.2
  refine ⟨u, ⟨inj, cover, serve⟩, ?_, ?_⟩
  · intro q i e
    have d := ok q
    rw [e] at d
    exact d
  have d := ok ⟨p, mp⟩
  rcases e : u ⟨p, mp⟩ with v | i
  · rw [e] at d
    exact (d.1 rfl).elim
  exact ⟨i, rfl⟩

theorem Shift.preserve (s : Shift G F T f g) (m : Arrangement G F T f) :
    Arrangement G F T g := by
  classical
  obtain ⟨q, r, i, v, fq, fr, req, rfl⟩ := s
  refine ⟨m.inj.comp (Equiv.swap q r).injective, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu⟩ := m.covers x hx
    obtain ⟨w, hw⟩ := (Equiv.swap q r).surjective u
    exact ⟨w, by rw [Function.comp_apply, hw, hu]⟩
  intro u b e
  rw [Function.comp_apply] at e
  by_cases a : u = q
  · subst u
    rw [Equiv.swap_apply_left, fr] at e
    exact (Sum.inl.inj e) ▸ req
  by_cases c : u = r
  · subst u
    rw [Equiv.swap_apply_right, fq] at e
    contradiction
  rw [Equiv.swap_apply_of_ne_of_ne a c] at e
  exact m.serves u b e

theorem Shift.reverse (s : Shift G F T f g) (m : Arrangement G F T f) :
    Shift G F T g f := by
  classical
  obtain ⟨q, r, i, v, fq, fr, req, rfl⟩ := s
  refine ⟨r, q, i, v, by simp [fq], by simp [fr], m.serves _ _ fr, ?_⟩
  rw [Equiv.swap_comm r q]
  funext u
  simp

def Walk (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W) :=
  Relation.ReflTransGen (Shift G F T)

theorem Walk.preserve (path : Walk G F T f g) (m : Arrangement G F T f) :
    Arrangement G F T g := by
  induction path with
  | refl => exact m
  | tail _ step ih => exact step.preserve ih

theorem Walk.reverse (path : Walk G F T f g) (m : Arrangement G F T f) :
    Walk G F T g f := by
  induction path with
  | refl => exact .refl
  | tail path step ih => exact ih.head (step.reverse (Walk.preserve path m))

def Visits (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W)
    (f : ↥T → Place G) (q : ↥T) :=
  ∃ g, Walk G F T f g ∧ ∃ i, g q = .inr i

omit [Fintype W] in
theorem untouched (q : ↥T) (miss : ¬ Visits G F T f q) (path : Walk G F T f g) :
    g q = f q := by
  classical
  induction path with
  | refl => rfl
  | @tail a b path step ih =>
    have full := path.tail step
    obtain ⟨p, r, i, v, fp, fr, _, rfl⟩ := step
    have ne : q ≠ p := by
      rintro rfl
      exact miss ⟨_, path, i, fp⟩
    have nr : q ≠ r := by
      rintro rfl
      exact miss ⟨_, full, i, by simp [fp]⟩
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ne nr]
    exact ih

end Flower
end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
