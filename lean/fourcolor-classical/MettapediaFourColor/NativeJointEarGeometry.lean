import MettapediaFourColor.NativeJointEarSupply

/-!
# The actual six-valent connector supplied by two ears

The two marked core darts are two rotations apart. Facial triangularity
puts their ear vertices immediately after and before the reversed middle
edge at its six-valent endpoint. The next outer neighbours have degree
six. No distinctness or nonadjacency of the remaining opposite pair is
assumed as a consequence of this profile.
-/
namespace FourColor.NativeJointEarGeometry

open Equiv Equiv.Perm SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry
open NativeJointEarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def spoke (p : R.D) (i : Fin 6) : R.D := (R.rho ^ i.val) p
def neighbour (p : R.D) (i : Fin 6) : V := target R (spoke R p i)

theorem face_turn (geometry : Geometry R) (p : R.D) :
    target R (R.rho (R.alpha (R.rho p))) = target R p := by
  have triangle := triangular R geometry (R.alpha p)
  change R.rho (R.alpha (R.rho (R.alpha (R.rho (R.alpha (R.alpha p)))))) =
    R.alpha p at triangle
  rw [R.alpha_involutive] at triangle
  have value := congrArg R.vertOf triangle
  rw [R.vert_rho] at value
  exact value

theorem ear_outer_distinct (geometry : Geometry R) (p : R.D)
    (three : degree R (target R (R.rho p)) = 3) :
    target R (R.rho (R.rho p)) ≠ target R p := by
  let d := R.alpha (R.rho p)
  have n1 : NativeThreeStar.neighbour R d 1 = target R p := by
    exact face_turn R geometry p
  have n2 : NativeThreeStar.neighbour R d 2 = target R (R.rho (R.rho p)) := by
    have edge := NativeThreeStar.rim_target R d geometry three 0
    have index : (0 : Fin 3) - 1 = 2 := by decide
    rw [index] at edge
    simpa only [NativeThreeStar.rim,NativeThreeStar.reverse,NativeThreeStar.spoke,
      Fin.val_zero,pow_zero,Equiv.Perm.one_apply,d,R.alpha_involutive,target] using edge.symm
  have different := (NativeThreeStar.neighbour_injective R d geometry three).ne
    (by decide : (2 : Fin 3) ≠ 1)
  rwa [n1,n2] at different

theorem rotate (geometry : Geometry R) (p : R.D)
    (six : degree R (R.vertOf p) = 6) (i : Fin 6) :
    R.rho (spoke R p i) = spoke R p (i+1) := by
  have period := vertex_period R geometry p
  rw [six] at period
  have last : R.rho (R.rho (R.rho (R.rho (R.rho (R.rho p))))) = p := by
    simpa [pow_succ] using period
  fin_cases i <;> simp [spoke,pow_succ,last]

theorem pair_profile (geometry : Geometry R) (e : R.D)
    (six : degree R (target R (R.rho e)) = 6) :
    neighbour R (R.alpha (R.rho e)) 0 = R.vertOf e ∧
      neighbour R (R.alpha (R.rho e)) 1 = target R e ∧
      neighbour R (R.alpha (R.rho e)) 5 = target R (R.rho (R.rho e)) := by
  let p := R.alpha (R.rho e)
  have first : neighbour R p 0 = R.vertOf e := by
    simp only [neighbour,spoke,Fin.val_zero,pow_zero,Equiv.Perm.one_apply,
      target,p,R.alpha_involutive,R.vert_rho]
  have second : neighbour R p 1 = target R e := face_turn R geometry e
  have arc : R.rho (R.alpha (R.rho (R.alpha (R.rho (R.rho e))))) = p := by
    have triangle := triangular R geometry p
    change R.rho (R.alpha (R.rho (R.alpha (R.rho (R.alpha p))))) = p at triangle
    simpa only [p,R.alpha_involutive] using triangle
  have atLast : spoke R p 5 = R.alpha (R.rho (R.alpha (R.rho (R.rho e)))) := by
    apply R.rho.injective
    have step := rotate R geometry p six 5
    have index : (5 : Fin 6) + 1 = 0 := by decide
    rw [index] at step
    have last : R.rho (spoke R p 5) = p := by
      simpa only [spoke,Fin.val_zero,pow_zero,Equiv.Perm.one_apply] using step
    exact last.trans arc.symm
  have final : neighbour R p 5 = target R (R.rho (R.rho e)) := by
    simp only [neighbour,atLast,target,R.alpha_involutive,R.vert_rho]
  exact ⟨first,second,final⟩

theorem outer_degrees (geometry : Geometry R) (core : V) (p : R.D)
    (six : degree R (R.vertOf p) = 6)
    (atCore : neighbour R p 0 = core)
    (firstThree : degree R (neighbour R p 1) = 3)
    (lastThree : degree R (neighbour R p 5) = 3)
    (firstAway : neighbour R p 1 ≠ core) (lastAway : neighbour R p 5 ≠ core)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6) :
    degree R (neighbour R p 2) = 6 ∧ degree R (neighbour R p 4) = 6 := by
  have nextEdge (i : Fin 6) :
      (rotationPrimalGraph R).Adj (neighbour R p i) (neighbour R p (i+1)) := by
    have edge := EulerianFourStar.consecutive_neighbour_edge R geometry (spoke R p i)
    simpa only [← rotate R geometry p six,neighbour,target] using edge
  have firstDistinct : neighbour R p 2 ≠ core := by
    have different := ear_outer_distinct R geometry p firstThree
    change neighbour R p 2 ≠ neighbour R p 0 at different
    rwa [atCore] at different
  have lastDistinct : neighbour R p 4 ≠ core := by
    have different := ear_outer_distinct R geometry (spoke R p 4) lastThree
    have one := rotate R geometry p six 4
    have two := rotate R geometry p six 5
    change R.rho (spoke R p 4) = spoke R p 5 at one
    change R.rho (spoke R p 5) = spoke R p 0 at two
    change target R (R.rho (R.rho (spoke R p 4))) ≠ target R (spoke R p 4) at different
    rw [one,two] at different
    change neighbour R p 0 ≠ neighbour R p 4 at different
    rw [atCore] at different
    exact different.symm
  exact ⟨isolated _ firstAway firstThree _ firstDistinct (nextEdge 1),
    isolated _ lastAway lastThree _ lastDistinct (nextEdge 4).symm⟩

theorem supplied_profile (geometry : Geometry R) (core : V)
    (minimum : ∀ v, 3 ≤ degree R v)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (pressure : (NativeCoreParity.oddOutside R core).card <
      (NativeThreeFringeSupply.threes R core).card + 6) :
    ∃ p : R.D, degree R (R.vertOf p) = 6 ∧ neighbour R p 0 = core ∧
      degree R (neighbour R p 1) = 3 ∧ degree R (neighbour R p 5) = 3 ∧
      neighbour R p 1 ≠ neighbour R p 5 ∧
      degree R (neighbour R p 2) = 6 ∧ degree R (neighbour R p 4) = 6 := by
  obtain ⟨e,source,first,last,different,six⟩ :=
    supplied_pair R core geometry minimum degrees remote isolated pressure
  let p := R.alpha (R.rho e)
  obtain ⟨n0,n1,n5⟩ := pair_profile R geometry e six
  have atCore : neighbour R p 0 = core := n0.trans source
  have firstThree : degree R (neighbour R p 1) = 3 := by rw [n1]; exact first
  have lastThree : degree R (neighbour R p 5) = 3 := by rw [n5]; exact last
  have firstAway : neighbour R p 1 ≠ core := by
    rw [n1,← source]
    exact (R.no_self_loops e).symm
  have lastAway : neighbour R p 5 ≠ core := by
    rw [n5]
    have away := (R.no_self_loops (R.rho (R.rho e))).symm
    simpa only [R.vert_rho,source,target] using away
  obtain ⟨second,fourth⟩ := outer_degrees R geometry core p six atCore
    firstThree lastThree firstAway lastAway isolated
  exact ⟨p,six,atCore,firstThree,lastThree,by rwa [n1,n5],second,fourth⟩

end
end FourColor.NativeJointEarGeometry
