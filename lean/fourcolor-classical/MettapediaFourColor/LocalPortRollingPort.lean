import MettapediaFourColor.LocalPortRollingArrival

/-!
# A distinct high-degree corner for every launch, or an explicit repair
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {geo : WheelGeometricDomain.Data R} {t u v : Flag G}

namespace Flag


def Launch (t : Flag G) :=
  G.degree t.x = 5 ∧ G.degree t.y = 5 ∧ G.degree t.z ≠ 5

def Receiving (t : Flag G) :=
  7 ≤ G.degree t.z ∧ G.degree t.x ≤ G.degree t.y ∧ G.degree t.y ≤ 6

def EndsHigh (geo : WheelGeometricDomain.Data R) :=
  ∀ ⦃t u : Flag G⦄, Launch t → Walk geo t u → G.degree u.z ≠ 6 → 7 ≤ G.degree u.z

theorem Walk.incoming (w : Walk geo t u) (l : t.Launch) :
    G.degree u.x ≤ G.degree u.y ∧ G.degree u.y ≤ 6 := by
  induction w with
  | nil => obtain ⟨x, y, _⟩ := l; omega
  | @next v _ s ih =>
    change G.degree v.y ≤ G.degree v.z ∧ G.degree v.z ≤ 6
    omega

theorem received (h : EndsHigh geo) :
    ∃ assign : {t : Flag G // t.Launch} ↪ {u : Flag G // u.Receiving},
      ∀ t, Walk geo t.val (assign t).val := by
  let f (t : {t : Flag G // t.Launch}) : {u : Flag G // u.Receiving} :=
    let path := reaches geo (t := t.val) (by rw [t.property.2.1]; decide)
    ⟨path.choose, h t.property path.choose_spec.1 path.choose_spec.2,
      path.choose_spec.1.incoming t.property⟩
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    have low (t : {t : Flag G // t.Launch}) : G.degree t.val.y ≠ 6 := by
      rw [t.property.2.1]; decide
    exact exit_injective geo (a := low x) (b := low y) (congrArg Subtype.val e)
  exact ⟨⟨f, inj⟩, fun t =>
    (reaches geo (t := t.val) (by rw [t.property.2.1]; decide)).choose_spec.1⟩

/-- This criterion uses no colouring assumption. A failure supplies a
particular start, a last edge, and repair for every opening there. -/
theorem shortfall (geo : WheelGeometricDomain.Data R) (plane : Plane R) (pass : Tests)
    (few : Nat.card {u : Flag G // u.Receiving} < Nat.card {t : Flag G // t.Launch}) :
    ∃ t u, Launch t ∧ Walk geo t u ∧ G.degree u.z = 5 ∧
      ∀ p, Defect G u.y u.z p → ∃ q, Vertex.Route (erase G (visited geo t)) p q ∧
        Vertex.Proper G q := by
  have no : ¬ EndsHigh geo := by
    intro h
    obtain ⟨f, _⟩ := received h
    exact few.not_ge (Nat.card_le_card_of_injective f f.injective)
  unfold EndsHigh at no
  push Not at no
  obtain ⟨t, u, start, w, ne, lt⟩ := no
  have min := geo.minimum_degree u.z
  have d : G.degree u.z = 5 := by omega
  exact ⟨t, u, start, w, d, fun _ => w.repair plane pass start.1 start.2.1 start.2.2 d⟩

end Flag

end
end FourColor.Augment.Local.Port.Dual.Rolling
