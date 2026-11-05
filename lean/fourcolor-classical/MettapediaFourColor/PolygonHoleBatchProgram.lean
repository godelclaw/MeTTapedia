import MettapediaFourColor.PolygonHoleSeparation

/-!
# Joint polygonal-hole programs

An independent list of simple vertex stars supplies a sequence of actual
polygonal fillings. Boundary rings may overlap. Later centres retain their
original degrees and distinct neighbours; no colouring or parity success
is assumed. The program records joint geometric choices on the successive
native maps.
-/

namespace FourColor.PolygonHoleBatch
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip PolygonHole
open GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem.{u, v, w} V E} {geometry : Geometry R} {n : ℕ}

/-- Simple independent centres of degree at least five. -/
structure Admissible (R : RotationSystem.{u, v, w} V E) (hubs : Fin n → V) : Prop where
  injective : Function.Injective hubs
  independent : ∀ i j, ¬ (rotationPrimalGraph R).Adj (hubs i) (hubs j)
  simple : ∀ i, SimpleAt R (hubs i)
  large : ∀ i, 5 ≤ degree R (hubs i)

def remaining {hubs : Fin (n + 1) → V} (p : PolygonHole.Program R geometry (hubs 0))
    (injective : Function.Injective hubs) (i : Fin n) : p.Vertex :=
  ⟨hubs i.succ,by
    have h : hubs i.succ ≠ hubs 0 := fun same => Fin.succ_ne_zero i (injective same)
    change hubs i.succ ≠ p.result.vertOf p.root
    simpa only [p.root_hub] using h⟩

@[simp] theorem remaining_value {hubs : Fin (n + 1) → V}
    (p : PolygonHole.Program R geometry (hubs 0)) (injective : Function.Injective hubs) (i : Fin n) :
    (remaining p injective i).val = hubs i.succ := rfl

theorem remaining_admissible {hubs : Fin (n + 1) → V}
    (admitted : Admissible R hubs) (p : PolygonHole.Program R geometry (hubs 0)) :
    Admissible p.fill (remaining p admitted.injective) where
  injective := by
    intro i j same
    exact Fin.succ_injective _ (admitted.injective (congrArg Subtype.val same))
  independent := by
    intro i j edge
    exact admitted.independent i.succ j.succ
      ((p.fill_outside_adjacent _ _ (admitted.independent 0 i.succ)).mp edge)
  simple i := p.fill_outside_simple _ (admitted.independent 0 i.succ) (admitted.simple i.succ)
  large i := by
    rw [p.fill_outside_degree _ (admitted.independent 0 i.succ)]
    exact admitted.large i.succ

/-- A finite sequence of concrete geometric instructions. -/
inductive Program : {V : Type u} → {E : Type v} →
    [Fintype V] → [DecidableEq V] → [Fintype E] → [DecidableEq E] →
    (R : RotationSystem.{u, v, w} V E) → Geometry R →
    {n : ℕ} → (Fin n → V) → Type (max (u + 1) (v + 1) (w + 1)) where
  | nil {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (R : RotationSystem.{u, v, w} V E) (geometry : Geometry R) (hubs : Fin 0 → V) :
      Program R geometry hubs
  | cons {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      {R : RotationSystem.{u, v, w} V E} {geometry : Geometry R} {n : ℕ}
      {hubs : Fin (n + 1) → V} (admitted : Admissible R hubs)
      (first : PolygonHole.Program R geometry (hubs 0))
      (next : Program first.fill first.fill_spherical (remaining first admitted.injective)) :
      Program R geometry hubs

/-- Supply of the surgery itself follows solely from simple independent stars.
Cancellation of the resulting joint parity is a separate selection obligation. -/
theorem program_exists (R : RotationSystem.{u, v, w} V E) (geometry : Geometry R)
    {n : ℕ} (hubs : Fin n → V) (admitted : Admissible R hubs) :
    Nonempty (Program R geometry hubs) := by
  induction n generalizing V E with
  | zero => exact ⟨.nil R geometry hubs⟩
  | succ n ih =>
    obtain ⟨first⟩ := PolygonHole.program_exists R geometry (hubs 0)
      (admitted.simple 0) (admitted.large 0)
    obtain ⟨next⟩ := ih first.fill first.fill_spherical (remaining first admitted.injective)
      (remaining_admissible admitted first)
    exact ⟨.cons admitted first next⟩

end
end FourColor.PolygonHoleBatch
