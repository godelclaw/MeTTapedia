import MettapediaFourColor.EulerianDartDeletion

/-!
# Actual parallel edges away from one marked core

Simplicity is stated on original dart endpoints, so a simple underlying
adjacency relation cannot hide parallel occurrences. Endpoint-preserving
injective ancestry transports the property away from the marked core.
If the core star is also injective, every native edge is simple.
-/
namespace FourColor.NativeSimpleCore

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def Simple : Prop := ∀ a b : R.D,
  R.vertOf a = R.vertOf b → R.vertOf (R.alpha a) = R.vertOf (R.alpha b) → a = b

def Away (core : V) : Prop := ∀ a b : R.D,
  R.vertOf a ≠ core → R.vertOf (R.alpha a) ≠ core →
  R.vertOf a = R.vertOf b → R.vertOf (R.alpha a) = R.vertOf (R.alpha b) → a = b

theorem away_of_simple (core : V) (simple : Simple R) : Away R core :=
  fun a b _ _ source target => simple a b source target

theorem simple_of_core (core : V) (away : Away R core)
    (atCore : Set.InjOn (fun d => R.vertOf (R.alpha d)) {d | R.vertOf d = core}) :
    Simple R := by
  intro a b source target
  by_cases first : R.vertOf a = core
  · exact atCore first (source.symm.trans first) target
  · by_cases second : R.vertOf (R.alpha a) = core
    · apply R.alpha.injective
      apply atCore second (target.symm.trans second)
      simpa only [R.alpha_involutive] using source
    · exact away a b first second source target

variable {W F : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (S : RotationSystem W F)

theorem transport (core : V) (next : W) (vertex : W → V) (projection : S.D → R.D)
    (injective : Function.Injective projection)
    (edge : ∀ d, projection (S.alpha d) = R.alpha (projection d))
    (source : ∀ d, S.vertOf d ≠ next → vertex (S.vertOf d) = R.vertOf (projection d))
    (outside : ∀ v, v ≠ next → vertex v ≠ core) (simple : Away R core) : Away S next := by
  intro a b first second sameSource sameTarget
  have firstB : S.vertOf b ≠ next := by rwa [← sameSource]
  have secondB : S.vertOf (S.alpha b) ≠ next := by rwa [← sameTarget]
  apply injective
  apply simple
  · rw [← source a first]
    exact outside _ first
  · rw [← edge,← source (S.alpha a) second]
    exact outside _ second
  · rw [← source a first,← source b firstB,sameSource]
  · rw [← edge,← edge,← source (S.alpha a) second,← source (S.alpha b) secondB,sameTarget]

end FourColor.NativeSimpleCore

namespace FourColor.NativeSimpleRestriction

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartDeletion NativeSimpleCore

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (keep : R.D → Prop)
  (closed : ∀ d, keep d → keep (R.alpha d)) (outer : Dart R keep)

local notation "S" => rotation R keep closed outer

theorem away (core : V) (next : Vertex R keep) (value : next.val = core)
    (simple : Away R core) : Away (S) next := by
  apply transport R (S) core next Subtype.val Subtype.val Subtype.val_injective
    (fun _ => rfl) (fun _ _ => rfl)
  · intro v different same
    exact different (Subtype.ext (same.trans value.symm))
  · exact simple

theorem deleted (core : V) (gone : ∀ d, keep d → R.vertOf d ≠ core)
    (simple : Away R core) : Simple (S) := by
  intro a b source target
  apply Subtype.ext
  apply simple
  · exact gone a.val a.property
  · exact gone _ (closed a.val a.property)
  · exact congrArg Subtype.val source
  · exact congrArg Subtype.val target

end FourColor.NativeSimpleRestriction
