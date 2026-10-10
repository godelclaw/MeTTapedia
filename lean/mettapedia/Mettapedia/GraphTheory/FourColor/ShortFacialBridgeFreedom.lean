import Mettapedia.GraphTheory.FourColor.GoertzelV24HexFaceRungType
import Mettapedia.GraphTheory.FourColor.DualTruncateMapGeometry

/-!
# Short facial walks exclude bridges in simple rotation maps

A face containing both sides of an edge must take at least four steps
between the two sides in each direction. Shorter walks would contain a
loop, an immediate rotation reversal, or parallel edges. Thus faces of
length at most seven have distinct edge sides. No Euler or colouring
assumption is used.
-/

namespace Mettapedia.GraphTheory.FourColor.ShortFacialBridgeFreedom

open GoertzelV24HexFaceRungType GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceOrbitIncidence GoertzelV24RotationEdgeBridge

noncomputable section
universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem.{u,u,u} V E)

/-- The actual dart incidence has no parallel neighbours.
Edge identifiers are retained; adjacency is not projected before testing. -/
def NeighbourInjective : Prop :=
  ∀ d e : RS.D, RS.vertOf d = RS.vertOf e →
    RS.vertOf (RS.alpha d) = RS.vertOf (RS.alpha e) → d = e

theorem phi_ne_alpha (moves : ∀ d, RS.rho d ≠ d) (d : RS.D) :
    RS.phi d ≠ RS.alpha d := by
  exact moves (RS.alpha d)

theorem phi_two_ne_alpha (d : RS.D) : (RS.phi ^ 2) d ≠ RS.alpha d := by
  intro same
  have endpoints := congrArg RS.vertOf same
  simp only [pow_two,Equiv.Perm.mul_apply,RS.vert_phi_eq_vert_alpha] at endpoints
  exact RS.no_self_loops (RS.phi d)
    ((RS.vert_phi_eq_vert_alpha d).trans endpoints.symm)

theorem phi_three_ne_alpha (moves : ∀ d, RS.rho d ≠ d)
    (simple : NeighbourInjective RS) (d : RS.D) :
    (RS.phi ^ 3) d ≠ RS.alpha d := by
  intro same
  have endpoints := congrArg RS.vertOf same
  have first : RS.vertOf (RS.phi (RS.phi d)) = RS.vertOf (RS.alpha (RS.phi d)) :=
    RS.vert_phi_eq_vert_alpha _
  have second : RS.vertOf (RS.alpha (RS.phi (RS.phi d))) =
      RS.vertOf (RS.alpha (RS.alpha (RS.phi d))) := by
    simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply,
      RS.vert_phi_eq_vert_alpha] at endpoints
    simpa only [RS.alpha_involutive,RS.vert_phi_eq_vert_alpha] using endpoints
  exact phi_ne_alpha RS moves (RS.phi d) (simple _ _ first second)

theorem no_short_power (moves : ∀ d, RS.rho d ≠ d)
    (simple : NeighbourInjective RS) (d : RS.D) (n : ℕ) (bound : n ≤ 3) :
    (RS.phi ^ n) d ≠ RS.alpha d := by
  interval_cases n
  · simpa only [pow_zero,Equiv.Perm.one_apply,ne_eq,eq_comm] using RS.alpha_fixfree d
  · simpa only [pow_one] using phi_ne_alpha RS moves d
  · exact phi_two_ne_alpha RS d
  · exact phi_three_ne_alpha RS moves simple d

theorem two_sided (moves : ∀ d, RS.rho d ≠ d)
    (simple : NeighbourInjective RS)
    (short : ∀ d, (RS.faceOrbit d).card ≤ 7) : OrbitFacesTwoSided RS := by
  intro d same
  have sameCycle : RS.phi.SameCycle d (RS.alpha d) := Quotient.exact same
  have cycle := faceOrbit_isCycleOn RS d
  obtain ⟨n,bound,found⟩ := cycle.exists_pow_eq
    (RS.mem_faceOrbit_self d) ((RS.mem_faceOrbit).mpr sameCycle)
  by_cases near : n ≤ 3
  · exact no_short_power RS moves simple d n near found
  · have back : (RS.phi ^ ((RS.faceOrbit d).card-n)) (RS.alpha d) = d := by
      rw [← found,← Equiv.Perm.mul_apply,← pow_add,
        Nat.sub_add_cancel (by omega)]
      exact cycle.pow_card_apply (RS.mem_faceOrbit_self d)
    have backBound : (RS.faceOrbit d).card-n ≤ 3 := by have := short d; omega
    exact no_short_power RS moves simple (RS.alpha d) _ backBound
      (by simpa only [RS.alpha_involutive] using back)

/-- The bounded facial argument discharges actual edge-deletion
reachability, not merely a simple-graph bridge predicate. -/
theorem bridge_free (moves : ∀ d, RS.rho d ≠ d)
    (simple : NeighbourInjective RS)
    (short : ∀ d, (RS.faceOrbit d).card ≤ 7) : EdgeBridgeFree RS :=
  DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided RS
    (two_sided RS moves simple short)

end
end Mettapedia.GraphTheory.FourColor.ShortFacialBridgeFreedom
