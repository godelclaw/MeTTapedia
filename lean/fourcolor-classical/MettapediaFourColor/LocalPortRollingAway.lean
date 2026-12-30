import MettapediaFourColor.LocalPortRollingCovering

/-!
# Paths that avoid a set of stopping sites
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Passage
open Triple (Blocked dart rate Lead)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {e a b : G.Dart} {n : ℕ}

variable {A : Finset G.Dart} {useStrips : Bool} {x h : W} {t : ℕ}

/-- Starting on the directed edge xh, stay away from the stopping set.
Pay one unit to cross a five or six and two to cross a seven. A path
may stop early on leaving the working region or meeting another degree.
It cannot turn back or go around a triangle. Repeated vertices are allowed. -/
inductive Away (G : SimpleGraph W) [G.LocallyFinite] (S wall : W → Prop) :
    W → W → ℕ → Prop
  | outside {x h : W} {t : ℕ} (off : ¬wall h) (endpt :
      ¬(S h ∧ (G.degree h = 5 ∨ G.degree h = 6 ∨ G.degree h = 7))) :
      Away G S wall x h t
  | spent {x h : W} {t : ℕ} (off : ¬wall h) (small : t < price (G.degree h)) : Away G S wall x h t
  | step {x h u : W} {t : ℕ} (off : ¬wall h) (edge : G.Adj h u) (ne : u ≠ x)
      (skip : ¬G.Adj x u) (rest : Away G S wall h u t) :
      Away G S wall x h (t + price (G.degree h))

/-- All arrivals at a stopping site have a return with the specified budget. -/
def Stops (R : Data G) (S : W → Prop) (A : Finset G.Dart) (useStrips : Bool)
    (wall : W → Prop) (c : ℕ) :=
  ∀ ⦃h x⦄, wall h → ∀ e : G.Adj h x, Below R S A useStrips (dart e) c

theorem Below.mono {c : ℕ} (f : Below R S A useStrips e c) (more : c ≤ t) :
    Below R S A useStrips e t := by
  obtain ⟨i,hi,tree⟩ := f
  exact ⟨i,hi.trans (pow_le_pow_right₀ (by norm_num) more),tree⟩

/-- An upper bound from geometry alone. The tree exists before a
colouring, a component or a count class has been chosen. -/
theorem barrier [Finite W] {wall : W → Prop} {c : ℕ} (geo : WheelGeometricDomain.Data R)
    (stop : Stops R S A useStrips wall c) (edge : G.Adj h x) (no : ¬Away G S wall x h t) :
    Below R S A useStrips (dart edge) (c + t) := by
  induction t using Nat.strong_induction_on generalizing x h with
  | ind t ih =>
    by_cases atWall : wall h
    · exact (stop atWall edge).mono (Nat.le_add_right _ _)
    have info := Classical.byContradiction (fun neg => no (.outside atWall neg))
    have cap : price (G.degree h) ≤ t := le_of_not_gt (fun low => no (.spent atWall low))
    have lt : t - price (G.degree h) < t := by
      have pos : 0 < price (G.degree h) := by unfold price; split <;> decide
      omega
    rw [← Nat.sub_add_cancel cap,← Nat.add_assoc]
    apply fan geo edge info.1 info.2
    intro u adj ne skip
    refine (ih _ lt adj.symm ?_).flip
    intro path
    exact no ((Nat.sub_add_cancel cap) ▸ Away.step atWall adj ne skip path)

end Passage

end
end FourColor.Augment.Local.Port.Dual.Rolling
