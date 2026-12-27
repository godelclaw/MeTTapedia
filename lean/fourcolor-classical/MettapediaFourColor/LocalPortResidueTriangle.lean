import MettapediaFourColor.SphericalTurns

/-!
# Three colours off a prescribed independent set

Use residues modulo three for the other names. An edge meeting a
mark carries zero, every other directed edge carries a unit. The
units circulate round each blank triangle and round each hole.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem V E} {A : V → Prop} {z : R.D → K}
  (geo : EulerianSphere.Geometry R)

variable (R A)

def Apart : Prop :=
  ∀ d : R.D, A (R.vertOf d) → ¬ A (R.vertOf (R.alpha d))

def free (d : R.D) : Prop :=
  ¬ A (R.vertOf d) ∧ ¬ A (R.vertOf (R.alpha d))

def Naming (w : V → K) : Prop :=
  ∀ d : R.D, free R A d → w (R.vertOf d) ≠ w (R.vertOf (R.alpha d))

structure Pattern (z : R.D → K) : Prop where
  skew : ∀ d, z (R.alpha d) = -z d
  live : ∀ d, z d ≠ 0 ↔ free R A d
  blank : ∀ d, free R A d → free R A (R.phi d) → z (R.phi d) = z d

def loadAt (z : R.D → K) (v : V) : K := ∑ d ∈ R.dartsAt v, z (R.phi d)

def Closed (z : R.D → K) : Prop := ∀ v, A v → loadAt R z v = 0

structure Motion (z : R.D → K) : Prop where
  skew : ∀ d, z (R.alpha d) = -z d
  fixed : ∀ d, ¬ free R A d → z d = 0
  blank : ∀ d, free R A d → free R A (R.phi d) → z (R.phi d) = z d
  closed : Closed R A z

def turn (z : R.D → K) (d : R.D) : K :=
  if A (R.vertOf d) then -z (R.phi (R.rho d)) else z d - z (R.rho d)

variable {R A}

theorem head_eq (d : R.D) : R.vertOf (R.phi d) = R.vertOf (R.alpha d) :=
  R.vert_rho _

include geo in
theorem third (d : R.D) :
    R.vertOf (R.alpha (R.phi (R.phi d))) = R.vertOf d := by
  rw [← head_eq, EulerianDartGeometry.triangular R geo]

theorem Pattern.motion (p : Pattern R A z) (h : Closed R A z) : Motion R A z :=
  ⟨p.skew,fun d a => not_ne_iff.mp (mt (p.live d).mp a),p.blank,h⟩

theorem Motion.at_corner (p : Motion R A z) (d : R.D) :
    turn R A z (R.alpha d) =
      if A (R.vertOf (R.alpha d)) then -z (R.phi (R.phi d))
      else -z d - z (R.phi d) := by
  unfold turn
  rw [p.skew]
  rfl

theorem rho_sum (R : RotationSystem V E) (t : R.D → K) (v : V) :
    ∑ d ∈ R.dartsAt v, t (R.rho d) = ∑ d ∈ R.dartsAt v, t d := by
  apply Finset.sum_equiv R.rho
  · simp [RotationSystem.dartsAt, R.vert_rho]
  · intros; rfl

theorem balance (p : Closed R A z) (v : V) :
    ∑ d ∈ R.dartsAt v, turn R A z d = 0 := by
  have eq (d : R.D) (h : d ∈ R.dartsAt v) : R.vertOf d = v :=
    (Finset.mem_filter.mp h).2
  by_cases a : A v
  · calc
      _ = ∑ d ∈ R.dartsAt v, -(z (R.phi (R.rho d))) :=
        Finset.sum_congr rfl fun d h => by rw [turn,eq d h,ite_eq_left a]
      _ = 0 := by
        rw [Finset.sum_neg_distrib,rho_sum R (fun d => z (R.phi d)),neg_eq_zero]
        exact p _ a
  · calc
      _ = ∑ d ∈ R.dartsAt v, (z d - z (R.rho d)) :=
        Finset.sum_congr rfl fun d h => by rw [turn,eq d h,ite_eq_right a]
      _ = 0 := by rw [Finset.sum_sub_distrib,rho_sum,sub_self]

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
