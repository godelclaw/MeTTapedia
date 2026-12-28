import MettapediaFourColor.FanHoleNoDuplicate

/-!
# The filled rotation has no parallel edges

For a pair of surviving darts with equal projected endpoints, first
lift their sources, then apply the same proof to their reverses.
-/
namespace FourColor.FanHoleStar

open SimpleGraph Mettapedia.GraphTheory.FourColor
open EulerianSphere GoertzelV24FaceDualConnectedness
open Augment.Local.Port.Height.Flood

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n] (R : RotationSystem V E) (d : R.D)
  (geometry : Geometry R) (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))
  (side : Sides (rotationPrimalGraph R))

local notation "N" => neighbour (n := n) R d
local notation "F" => filled R d geometry arity allowed boundary
local notation "K" => keep (n := n) R d
local notation "J" => Identified (n := n) R d
local notation "L" => label (n := n) R d

include geometry arity allowed
include boundary side

theorem lift_source (x y : R.D) (live : (K) x) (other : (K) y)
    (u : (L) (R.vertOf x) = (L) (R.vertOf y))
    (v : (L) (R.vertOf (R.alpha x)) = (L) (R.vertOf (R.alpha y))) :
    R.vertOf x = R.vertOf y := by
  have separate {a b : R.D} (live : (K) a)
      (e : (L) (R.vertOf (R.alpha a)) = (L) (R.vertOf (R.alpha b)))
      (source : R.vertOf a = R.vertOf d) (root : R.vertOf b = (N) 0) : False := by
    have away := retained_hub_target R d geometry arity allowed boundary a live source
    have equal := (equal_labels R d e).resolve_right (fun k => away k.1)
    exact no_duplicate R d geometry arity allowed boundary side a live source
      ⟨b,root,equal.symm⟩
  rcases equal_labels R d u with eq | ⟨s,t⟩
  · exact eq
  rcases s with a|a <;> rcases t with b|b
  · exact a.trans b.symm
  · exact (separate live v a b).elim
  · exact (separate other v.symm b a).elim
  exact a.trans b.symm

theorem fill_injective (simple : NativeSimpleCore.Simple R) :
    Function.Injective (F).endpoints := by
  apply SimpleSphericalBacking.endpoint_injective
  intro x y eq
  have u := congrArg Subtype.val (congrArg Prod.fst eq)
  have v := congrArg Subtype.val (congrArg Prod.snd eq)
  apply Subtype.ext
  apply simple
  · exact lift_source R d geometry arity allowed boundary side x.val y.val x.property y.property u v
  have b := lift_source R d geometry arity allowed boundary side (R.alpha x.val) (R.alpha y.val)
    (keep_alpha_closed R d allowed _ x.property) (keep_alpha_closed R d allowed _ y.property) v
  apply b
  rw [R.alpha_involutive,R.alpha_involutive]
  exact u

end
end FourColor.FanHoleStar
