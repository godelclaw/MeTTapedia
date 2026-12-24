import MettapediaFourColor.LocalPortContactCount

/-!
# At least forty-seven oriented short contacts

Summing the incidence bound leaves a constant from Euler's
identity. A short contact contributes at most nine to this sum,
including the possible charge from a third face.
-/
namespace FourColor.Augment.Local.ShortFaces
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality

noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def number (p : R.D → Prop) := (Finset.univ.filter p).card

theorem tally_sum (p : R.D → Prop) : ∑ f, tally R p f = number R p := by
  simp only [tally,number,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Finset.sum_fiberwise Finset.univ (dartOrbitFace R) _

theorem count_transfer : number R (send R) = number R (accept R) := by
  simp only [number,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact (Equiv.sum_comp R.alpha (fun d => if send R d then (1 : ℕ) else 0)).symm

theorem consecutive_bound (sphere : BridgelessSphericalCubicMapData R) :
    number R (consecutive R) ≤ number R (short R) := by
  let z := fun d => R.phi (R.alpha (R.phi d))
  have inj : Function.Injective z :=
    R.phi.injective.comp (R.alpha.injective.comp R.phi.injective)
  apply Finset.card_le_card_of_injOn z _ inj.injOn
  intro d h
  obtain ⟨u,v⟩ := (Finset.mem_filter.mp h).2
  have b : R.phi (R.alpha (z d)) = R.alpha d := by
    simp only [z, RotationSystem.phi_apply, R.alpha_involutive]
    exact rho_cube_apply_of_isCubic R sphere.spherical.cubic sphere.vertexRotationCyclic _
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  refine ⟨?_,?_⟩
  · unfold z
    rw [dartOrbitFace_phi_eq]
    exact v.1
  unfold across
  rw [← dartOrbitFace_phi_eq R (R.alpha (z d)),b]
  exact u.1.le.trans (by decide)

theorem short_darts (sphere : BridgelessSphericalCubicMapData R)
    (low : ∀ f, 5 ≤ size R f) : 47 ≤ number R (short R) := by
  have total := Finset.sum_le_sum (s := Finset.univ) (fun f _ => count_local R low f)
  have sizes : ∑ f, size R f = Fintype.card R.D :=
    sum_card_orbitFaceDarts_eq_card_darts R
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Finset.mul_sum,sizes,tally_sum,count_transfer] at total
  have limit := consecutive_bound R sphere
  have h := R.card_darts_eq_three_times_card_vertices sphere.spherical.cubic
  have e := R.card_darts_eq_twice_card_edges
  have a := sphere.spherical.euler
  omega

end
end FourColor.Augment.Local.ShortFaces
