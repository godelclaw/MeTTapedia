import Mettapedia.Combinatorics.WitnessRigidity.ServiceLocal
import Mettapedia.Combinatorics.WitnessRigidity.ServiceClipping

/-!
# Exact simultaneous and sequential values for every number of triples
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


variable {J : Type*} [Fintype J]

abbrev Policy (J : Type*) := (J × Fin 3 → Symbol) → J × Fin 3 → Bool

def service (M : Policy J) := ∑ x, tensor J localService (M x) x

theorem single_sites (j : J) :
    sites (Prod.fst : J × Fin 3 → J) univ j =
      (univ : Finset (Fin 3)).image (fun i => (j,i)) := by
  ext ⟨k,i⟩
  simp [sites,eq_comm]

theorem single_size (j : J) :
    (sites (Prod.fst : J × Fin 3 → J) univ j).card = 3 := by
  rw [single_sites,card_image_of_injective]
  · simp
  exact fun _ _ he => congrArg Prod.snd he

theorem reward_service (M : Policy J) (a : J × Fin 3 → Symbol) :
    reward Prod.fst (fun _ => W) (fun _ x => min x 999) M univ a (fun _ => 1) =
      service M := by
  unfold reward service
  apply sum_congr
  · ext x
    simp [Outside]
  intro x _
  apply prod_congr rfl
  intro j _
  rw [one_mul,single_sites,prod_image]
  · rfl
  exact fun _ _ _ _ he => congrArg Prod.snd he

theorem sequence_value (a : J × Fin 3 → Symbol) :
    (∃ M, Sequential M univ a ∧ service M = 16281 ^ Fintype.card J) ∧
    ∀ M, Sequential M univ a → service M ≤ 16281 ^ Fintype.card J := by
  have hh := (bellman.clip W_sum (fun c z => (W_pos c z).le) (by norm_num) J).interleave Prod.fst a
  have hc : clipped V 27 3 1 = 16281 := by rw [clipped,V_three]; norm_num
  have he : ∏ j : J, clipped V 27 (sites (Prod.fst : J × Fin 3 → J) univ j).card 1 =
      16281 ^ Fintype.card J := by simp [single_size,hc]
  simp only [reward_service,he] at hh
  exact hh

theorem repeat_optimum (a : J × Fin 3 → Symbol) :
    (Separated (parallel J cyclic) ∧ service (parallel J cyclic) = 16335 ^ Fintype.card J) ∧
    (∀ M : Policy J, Separated M → service M ≤ 16335 ^ Fintype.card J) ∧
    (∃ M, Sequential M univ a ∧ service M = 16281 ^ Fintype.card J) ∧
    ∀ M, Sequential M univ a → service M ≤ 16281 ^ Fintype.card J :=
  ⟨⟨(joint_optimum J).1,(joint_optimum J).2.1⟩,(joint_optimum J).2.2,sequence_value a⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
