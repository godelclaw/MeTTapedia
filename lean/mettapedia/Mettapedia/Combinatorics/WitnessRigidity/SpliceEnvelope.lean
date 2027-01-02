import Mettapedia.Combinatorics.WitnessRigidity.SpliceTensor

/-!
# Multiplicative upper certificates against arbitrary joint masks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section


variable {I C Z J : Type*} [Fintype I] [Fintype C] [Fintype Z] [Fintype J]
variable [Nonempty C] [Nonempty Z]
variable {A U : (I → C) → (I → Z) → ℚ} {M : (I → Z) → I → C}

theorem NoSignal.power (h : NoSignal U) (hm : Separated M)
    {N : (J × I → Z) → J × I → C} (hn : Separated N) :
    ∑ y, SpliceMasks.tensor J U (N y) y = (∑ x, U (M x) x) ^ Fintype.card J := by
  rw [← parallel_mass]
  have he := (h.tensor J).contract_eq hn (hm.parallel J)
  simp only [contract,AddMonoidHom.coe_mk,ZeroHom.coe_mk] at he
  convert he using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

theorem power_bound (ha : ∀ c x, 0 ≤ A c x) (hu : ∀ c x, A c x ≤ U c x)
    (h : NoSignal U) (hm : Separated M)
    {N : (J × I → Z) → J × I → C} (hn : Separated N) :
    ∑ y, tensor J A (N y) y ≤ (∑ x, U (M x) x) ^ Fintype.card J := by
  rw [← h.power hm hn]
  exact sum_le_sum fun _ _ => prod_le_prod₀ (fun _ _ => ha _ _) fun _ _ => hu _ _

theorem power_optimum (ha : ∀ c x, 0 ≤ A c x) (hu : ∀ c x, A c x ≤ U c x)
    (h : NoSignal U) (hm : Separated M) {r : ℚ}
    (he : ∑ x, A (M x) x = r) (ht : ∑ x, U (M x) x = r)
    (J : Type*) [Fintype J] :
    Separated (parallel J M) ∧
    (∑ y, tensor J A (parallel J M y) y = r ^ Fintype.card J) ∧
    ∀ N : (J × I → Z) → J × I → C, Separated N → ∑ y, tensor J A (N y) y ≤ r ^ Fintype.card J :=
  ⟨hm.parallel J,by rw [parallel_mass,he],fun _ hn => by rw [← ht]; exact power_bound ha hu h hm hn⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
