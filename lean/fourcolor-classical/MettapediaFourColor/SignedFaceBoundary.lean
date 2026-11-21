import Mettapedia.GraphTheory.FourColor.GoertzelV24PlanarBondBoundaryOrder

/-!
# Signed facial boundaries on actual darts

An integer face potential gives an antisymmetric dart field with zero
divergence at every cyclic vertex star. This keeps orientation information
which binary face boundaries forget.
-/
namespace FourColor.SignedFaceBoundary

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24PlanarBondBoundaryOrder
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def coefficient (values : OrbitFace R → ℤ) (d : R.D) : ℤ :=
  values (dartOrbitFace R d) - values (dartOrbitFace R (R.alpha d))

theorem reverse (values : OrbitFace R → ℤ) (d : R.D) :
    coefficient R values (R.alpha d) = -coefficient R values d := by
  simp only [coefficient,R.alpha_involutive]
  omega

theorem sum_rotation (v : V) (f : R.D → ℤ) :
    ∑ d ∈ R.dartsAt v, f (R.rho d) = ∑ d ∈ R.dartsAt v, f d := by
  refine Finset.sum_bij (fun d _ => R.rho d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d member
    simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,
      true_and,R.vert_rho] using member
  · intro a _ b _ same
    exact R.rho.injective same
  · intro d member
    refine ⟨R.rho.symm d,?_,R.rho.apply_symm_apply d⟩
    have base : R.vertOf (R.rho.symm d) = R.vertOf d := by
      simpa only [R.rho.apply_symm_apply] using (R.vert_rho (R.rho.symm d)).symm
    simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,
      true_and,base] using member

theorem divergence (values : OrbitFace R → ℤ) (v : V) :
    ∑ d ∈ R.dartsAt v, coefficient R values d = 0 := by
  simp only [coefficient,Finset.sum_sub_distrib]
  have rotate : (∑ d ∈ R.dartsAt v, values (dartOrbitFace R (R.alpha d))) =
      ∑ d ∈ R.dartsAt v, values (dartOrbitFace R (R.rho d)) := by
    apply Finset.sum_congr rfl
    intro d _
    rw [dartOrbitFace_alpha_eq_dartOrbitFace_rho]
  rw [rotate,sum_rotation R v (fun d => values (dartOrbitFace R d)),sub_self]

theorem turn (values : OrbitFace R → ℤ) (previous outgoing : R.D)
    (base : R.vertOf outgoing = R.vertOf (R.alpha previous))
    (nonback : R.alpha previous ≠ outgoing)
    (other_zero : ∀ d : R.D, R.vertOf d = R.vertOf outgoing →
      d ≠ R.alpha previous → d ≠ outgoing → coefficient R values d = 0) :
    coefficient R values previous = coefficient R values outgoing := by
  have small : ({R.alpha previous,outgoing} : Finset R.D) ⊆
      R.dartsAt (R.vertOf outgoing) := by
    intro d member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,
        true_and,base]
    · simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and]
  have sums := Finset.sum_subset small (f := coefficient R values) (by
    intro d member not_small
    have atVertex : R.vertOf d = R.vertOf outgoing := by
      simpa only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and]
        using member
    have absent : d ≠ R.alpha previous ∧ d ≠ outgoing := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using not_small
    exact other_zero d atVertex absent.1 absent.2)
  rw [divergence] at sums
  simp only [Finset.sum_pair nonback,reverse] at sums
  omega

end
end FourColor.SignedFaceBoundary
