import Mettapedia.Combinatorics.WitnessRigidity.MenuSumUniform

/-!
# A common budget contributes one copy of the price poset per nonempty interaction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuSum
open Finset Priced JointRank
open scoped Classical

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
  {F : Finset (Finset I)}

variable [PartialOrder P]

theorem constant_rows (K P : Type*) [Field K] [Fintype P] [PartialOrder P]
    {s : Finset I} (ne : s ≠ ∅) :
    (interaction (allPass (fun _ : I => P)) (charge (fun _ => id)) K s).rank =
      Fintype.card P := by
  let M := interaction (allPass (fun _ : I => P)) (charge (fun _ => id)) K s
  apply le_antisymm
  · simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_unit,one_pow,one_mul] using
      M.rank_le_card_width
  let x : P → I → P := fun a _ => a
  let y : P → (I → Unit) × P := fun b => (fun _ => (), b)
  have eq : M.submatrix x y = table K (fun a b : P => a ≤ b) := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
    ext a b
    simp [M,interaction,allPass,charge,table,x,y,show (∃ i, i ∈ s) from ⟨i,hi⟩]
  have low := M.rank_submatrix_le x y
  rwa [eq,comparison] at low

theorem rank (K P : Type*) [Field K] [Fintype P] [PartialOrder P] (down : Downward F) :
    (table K (serve (P := P) (F := F))).rank = (F.erase ∅).card * Fintype.card P := by
  have eq : table K (serve (P := P) (F := F)) =
      (table K (feasible (allPass (fun _ : I => P)) (charge (fun _ => id)) F)).submatrix
        (Equiv.refl _) (request F P) := by
    ext x z
    simp only [table,Matrix.of_apply,Matrix.submatrix_apply,serve_iff,Equiv.refl_apply]
  rw [eq,Matrix.rank_submatrix,stack _ _ _ down]
  have rem : F.erase ∅ = F.filter (· ≠ ∅) := by ext; simp [and_comm]
  rw [← smul_eq_mul,← sum_const,rem,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases e : s = ∅
  · simp [e]
  simp [e,constant_rows K P e]

end Mettapedia.Combinatorics.WitnessRigidity.MenuSum
