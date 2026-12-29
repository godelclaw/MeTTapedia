import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingHall

/-!
# A single permutation need not realize compatible pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


theorem three_sites :
    let P (x : Fin 4) := x = 0
    (∀ S : Finset (Fin 3), S.card ≤ 2 →
      Matches P (fun i j => i ∈ S ∧ j ∈ S)) ∧
    ¬ ∃ σ : Equiv.Perm (Fin 3 → Fin 4), ∀ S : Finset (Fin 3), S.card ≤ 2 →
      ∀ x, Avoids P (fun i j => i ∈ S ∧ j ∈ S) x (σ x) := by
  intro P
  have hp : prob P = 1/4 := by
    have hu : @Finset.filter _ P (fun _ => Classical.propDecidable _) univ = {0} := by ext; simp [P]
    rw [prob_card,hu]
    norm_num
  constructor
  · intro S hs
    rw [rectangle_iff,hp]
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h|h|h <;> norm_num [h]
  rintro ⟨σ,hσ⟩
  have hg : Matches P (fun (_ _ : Fin 3) => True) := by
    refine ⟨σ,fun x i j _ => ?_⟩
    exact hσ {i,j} (by simpa using card_insert_le i ({j} : Finset (Fin 3))) x i j (by simp)
  have he := rectangle_bound hg (S := univ) (T := univ) (by simp)
  norm_num [hp] at he

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
