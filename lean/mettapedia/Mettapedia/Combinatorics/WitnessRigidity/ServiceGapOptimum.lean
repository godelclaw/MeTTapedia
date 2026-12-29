import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapSixths

/-!
# Exact fractional optimum, certificate obstruction and integral optimum
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


theorem complementary (c : Choice) (x : Word) :
    witness c x * service c x = witness c x * upper c x := by
  have he : ∀ a b d : Entry,
      sixths ![a.1,b.1,d.1] ![a.2,b.2,d.2] = 0 ∨ penalty a b d = 0 := by
    decide
  have hc : ![c 0,c 1,c 2] = c := by funext i; fin_cases i <;> rfl
  have hx : ![x 0,x 1,x 2] = x := by funext i; fin_cases i <;> rfl
  have ha := he (c 0,x 0) (c 1,x 1) (c 2,x 2)
  simp only [hc,hx] at ha
  rcases ha with h|h
  · simp [witness,h]
  have hz : slack c x = 0 := by
    change (penalty (c 0,x 0) (c 1,x 1) (c 2,x 2) : ℚ) = 0
    rw [h,Nat.cast_zero]
  rw [upper_eq,hz,add_zero]

theorem fractional_value : cost witness service = 1307 := by
  have he : cost witness service = cost witness upper := by
    simp only [cost,AddMonoidHom.coe_mk,ZeroHom.coe_mk,complementary]
  rw [he,fractional.exact upper_signal (fun _ => false)]
  convert upper_mass using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

theorem certificate_bound {U : Choice → Word → ℚ} (h : NoSignal U)
    (hu : ∀ c x, service c x ≤ U c x) (c : Choice) : 1307 ≤ ∑ x, U c x := by
  rw [← fractional_value]
  convert fractional.bound h hu c using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

theorem fractional_optimum (J : Type*) [Fintype J] :
    Fractional (tensor J witness) ∧
    cost (tensor J witness) (tensor J service) = 1307 ^ Fintype.card J ∧
    ∀ Q, Fractional Q → cost Q (tensor J service) ≤ 1307 ^ Fintype.card J := by
  refine fraction_power_optimum fractional upper_signal service_le service_nonneg
    fractional_value (fun _ => false) ?_ J
  convert upper_mass using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

theorem integral_optimum (a : Word) :
    (Sequential policy univ a ∧ Separated policy ∧ ∑ x, service (policy x) x = 1293) ∧
      ∀ M : Rule 3, Separated M → ∑ x, service (M x) x ≤ 1293 :=
  ⟨⟨policy_sequential a,(policy_sequential a).separated,policy_cost⟩,fun _ => integral_bound⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
