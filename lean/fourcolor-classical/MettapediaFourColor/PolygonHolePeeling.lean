import MettapediaFourColor.TriangularFlipEar

/-!
# Structural ear programs for polygonal holes

A program flips spokes of one vertex until its link is a pentagon.
Every step is an actual spherical diagonal flip, supplied by distinct
neighbours. Thus a hole of arbitrary degree at least five reduces to the
proved pentagonal filling. No colouring or successful parity choice is
part of the program's input.
-/

namespace FourColor.PolygonHole

open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The supplied native flip used to peel one ear. -/
def earMap (R : RotationSystem.{u, v, w} V E) (geometry : Geometry R)
    (d : R.D) (simple : SimpleAt R (R.vertOf d))
    (large : 6 ≤ degree R (R.vertOf d)) : RotationSystem.{u, v, w} V E :=
  flipped R d geometry (supplied_corners R d geometry simple (by omega))

theorem earSphere (R : RotationSystem.{u, v, w} V E) (geometry : Geometry R)
    (d : R.D) (simple : SimpleAt R (R.vertOf d))
    (large : 6 ≤ degree R (R.vertOf d)) : Geometry (earMap R geometry d simple large) :=
  flipped_spherical R d geometry (supplied_corners R d geometry simple (by omega))

/-- Ear choices are geometric instructions, not independently chosen colourings. -/
inductive Program : (R : RotationSystem.{u, v, w} V E) → Geometry R → V →
    Type (max u v (w + 1)) where
  | finish {R} {geometry : Geometry R} {hub : V}
      (d : R.D) (atHub : R.vertOf d = hub) (pentagon : degree R hub = 5)
      (simple : SimpleAt R hub) : Program R geometry hub
  | ear {R} {geometry : Geometry R} {hub : V}
      (d : R.D) (atHub : R.vertOf d = hub) (simple : SimpleAt R (R.vertOf d))
      (large : 6 ≤ degree R (R.vertOf d))
      (next : Program (earMap R geometry d simple large)
        (earSphere R geometry d simple large) hub) : Program R geometry hub

variable (R : RotationSystem.{u, v, w} V E) (geometry : Geometry R) (hub : V)

/-- Every simple link of length at least five supplies such a program. -/
theorem program_exists (simple : SimpleAt R hub) (large : 5 ≤ degree R hub) :
    Nonempty (Program R geometry hub) := by
  generalize count : degree R hub = n
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    have positive : 0 < (R.dartsAt hub).card := by change 0 < degree R hub; omega
    obtain ⟨d,hd⟩ := Finset.card_pos.mp positive
    have atHub : R.vertOf d = hub := (Finset.mem_filter.mp hd).2
    by_cases five : degree R hub = 5
    · exact ⟨.finish d atHub five simple⟩
    · have high : 6 ≤ degree R (R.vertOf d) := by rw [atHub]; omega
      have simple' : SimpleAt R (R.vertOf d) := by rw [atHub]; exact simple
      let S := earMap R geometry d simple' high
      have step : degree S hub + 1 = degree R hub := by
        have h := flipped_hub_degree R d geometry
          (supplied_corners R d geometry simple' (by omega))
        change degree S (R.vertOf d) + 1 = degree R (R.vertOf d) at h
        simpa only [atHub] using h
      have nextSimple : SimpleAt S hub := by
        have h := flipped_hub_simple R d geometry
          (supplied_corners R d geometry simple' (by omega)) simple'
        change SimpleAt S (R.vertOf d) at h
        simpa only [atHub] using h
      obtain ⟨next⟩ := ih (degree S hub) (by omega) S
        (earSphere R geometry d simple' high) nextSimple (by omega) rfl
      exact ⟨.ear d atHub simple' high next⟩

variable {R geometry hub}

/-- The actual map after all chosen ear flips, before deleting the hub. -/
def Program.result : {R : RotationSystem.{u, v, w} V E} →
    {geometry : Geometry R} → {hub : V} →
    Program R geometry hub → RotationSystem.{u, v, w} V E
  | R, _, _, .finish .. => R
  | _, _, _, .ear _ _ _ _ next => next.result

def Program.sphere : {R : RotationSystem.{u, v, w} V E} →
    {geometry : Geometry R} → {hub : V} → (p : Program R geometry hub) → Geometry p.result
  | _, geometry, _, .finish .. => geometry
  | _, _, _, .ear _ _ _ _ next => next.sphere

def Program.root : {R : RotationSystem.{u, v, w} V E} →
    {geometry : Geometry R} → {hub : V} → (p : Program R geometry hub) → p.result.D
  | _, _, _, .finish d _ _ _ => d
  | _, _, _, .ear _ _ _ _ next => next.root

theorem Program.root_hub (p : Program R geometry hub) :
    p.result.vertOf p.root = hub := by
  induction p with
  | finish d atHub _ _ => exact atHub
  | ear _ _ _ _ _ ih => exact ih

theorem Program.pentagon (p : Program R geometry hub) : degree p.result hub = 5 := by
  induction p with
  | finish _ _ pentagon _ => exact pentagon
  | ear _ _ _ _ _ ih => exact ih

theorem Program.simple (p : Program R geometry hub) : SimpleAt p.result hub := by
  induction p with
  | finish _ _ _ simple => exact simple
  | ear _ _ _ _ _ ih => exact ih

def Program.steps : {R : RotationSystem.{u, v, w} V E} →
    {geometry : Geometry R} → {hub : V} → Program R geometry hub → ℕ
  | _, _, _, .finish .. => 0
  | _, _, _, .ear _ _ _ _ next => next.steps + 1

theorem Program.exact_steps (p : Program R geometry hub) : p.steps + 5 = degree R hub := by
  induction p with
  | finish _ _ pentagon _ => exact pentagon.symm
  | @ear R geometry hub d atHub simple large next ih =>
    have step := flipped_hub_degree R d geometry (supplied_corners R d geometry simple (by omega))
    change degree (earMap R geometry d simple large) (R.vertOf d) + 1 =
      degree R (R.vertOf d) at step
    have count := step
    simp only [atHub] at count
    change next.steps + 1 + 5 = _
    omega

theorem Program.darts (p : Program R geometry hub) :
    Fintype.card p.result.D = Fintype.card R.D := by
  induction p with
  | finish _ _ _ _ => rfl
  | ear _ _ _ _ _ ih => exact ih

end
end FourColor.PolygonHole
