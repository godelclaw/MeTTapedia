import MettapediaFourColor.LocalPortDiameterSearch
import MettapediaFourColor.LocalPortDiameterSwitches

/-!
# Linear length for two simultaneous diameters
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

open Growth

def tests (H : SimpleGraph W) (z : Fin 6 → W) : Fin 3 → (W → Ink) → Prop :=
  ![Axis H z,Middle H z,Last H z]

def actions (H : SimpleGraph W) (z : Fin 6 → W) : Fin 3 → (W → Ink) → W → Ink :=
  ![motion H z,warp (warp (motion H (rot (rot z)))),warp (motion H (rot z))]

theorem six_steps (H : SimpleGraph W) (z : Fin 6 → W) (i : Fin 3) (q : W → Ink) :
    SixSteps H q (actions H z i q) := by
  fin_cases i
  · exact motion_six H z q
  · exact warp_six (warp_six (motion_six H (rot (rot z)))) q
  exact warp_six (motion_six H (rot z)) q

/-- All recorded intermediate states have the same six named terminal colours. -/
inductive Journey (H : SimpleGraph W) (z : Fin 6 → W) (q : W → Ink) : ℕ → (W → Ink) → Prop
  | start (h : q ∘ z = w0) : Journey H z q 0 q
  | next {u v : W → Ink} {n : ℕ} (prev : Journey H z q n u)
      (step : SixSteps H u v) (eq : v ∘ z = w0) : Journey H z q (n+1) v

variable {A : Fin 3 → (W → Ink) → Prop}
  (m : ∀ i, Toggle (Home H z p) (A i) (actions H z i)) (start : Home H z p q)

include m start in
theorem itinerary {n : ℕ} {u : W → Ink} (h : Trace A (actions H z) q n u) :
    Journey H z q n u := by
  induction h with
  | start => exact .start start.2
  | next prev i free ih =>
    exact .next ih (six_steps H z i _) (stays m start (.next prev i free)).2

variable [Finite W]

theorem toggles (s : Arena H z p) (i : Fin 3) :
    Toggle (Home H z p) (tests H z i) (actions H z i) := by
  fin_cases i
  · exact main_axis s
  · exact second_axis s
  exact third_axis s

theorem gaps (s : Arena H z p) (i : Fin 3) :
    Toggle (Home H z p) (fun u => ¬tests H z i u) (actions H z i) := by
  constructor
  intro u h
  obtain ⟨x,y,t⟩ := (toggles s i).act _ h
  exact ⟨x,not_congr y,t⟩

include m start in
theorem two_links :
    ∃ n ≤ 2 * Nat.card W + 1, ∃ u, Journey H z q n u ∧ Home H z p u ∧ Double A u := by
  let _ := Fintype.ofFinite W
  have cap : Fintype.card (W → Ink) < 2 ^ (2 * Nat.card W + 1) := by
    rw [Fintype.card_fun,Nat.card_eq_fintype_card,pow_succ,pow_mul,
      show Fintype.card Ink = 2^2 by decide +kernel]
    have pos : 0 < (2^2) ^ Fintype.card W := by positivity
    omega
  obtain ⟨n,k,r,t,h,d⟩ := find_pair m start cap
  exact ⟨n,k,r,itinerary m start t,h,d⟩

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
