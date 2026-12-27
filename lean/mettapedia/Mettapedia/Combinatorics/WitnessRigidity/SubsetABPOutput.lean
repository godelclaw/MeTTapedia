import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPPaths
import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPDegree

/-!
# The coefficient on every word and the exact cut ranks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

def series (w : Weight K n) (x : Fin n → Fin n) :=
  if Function.Bijective x then weight w x n else 0

theorem final_node (s : Node n n) : s.val = univ :=
  eq_of_subset_of_card_le (subset_univ _) (by rw [count,card_fin])

theorem seen_all (x : Fin n → Fin n) : seen x n = univ ↔ Function.Bijective x := by
  rw [seen,complete]
  refine ⟨fun h => ?_,fun h => image_univ_of_surjective h.2⟩
  have g : Function.Surjective x := fun i =>
    let ⟨j,_,e⟩ := mem_image.mp (show i ∈ univ.image x by rw [h]; exact mem_univ _)
    ⟨j,e⟩
  exact ⟨Finite.injective_iff_surjective.mpr g,g⟩

theorem output (w : Weight K n) : (machine w).output = series w := by
  ext x
  let u : Node n n := ⟨univ,mem_powersetCard.mpr ⟨Subset.rfl,card_fin n⟩⟩
  rw [Program.output]
  erw [sum_eq_single (u : (machine w).State n)]
  · rw [left w x n le_rfl u,final_node]
    simp only [seen_all,series]
    exact mul_one _
  · intro t _ e
    exact False.elim (e (Subtype.ext (final_node t)))
  exact fun z => False.elim (z (mem_univ _))

def Full (w : Weight K n) := ∀ s j, j ∉ s → w s j ≠ 0

theorem fresh (x : Fin n → Fin n) (e : Function.Injective x) (j : Fin n) :
    x j ∉ seen x j.val := by
  intro t
  obtain ⟨i,u,v⟩ := mem_image.mp t
  have := e v
  subst i
  simp [front] at u

theorem support {w : Weight K n} (h : Full w) : Supported (series w) := by
  intro x
  by_cases e : Function.Bijective x
  · rw [series,ite_eq_left e]
    exact iff_of_true (prod_ne_zero_iff.mpr (fun i _ => h _ _ (fresh x e.1 i))) e
  rw [series,ite_eq_right e]
  exact iff_of_false (fun h => h rfl) e

theorem rank {w : Weight K n} (h : Full w) {k : ℕ} (a : k ≤ n) :
    CutChain.width (series w) (front n k) = n.choose k := by
  have e := minor (support h) (front n k)
  rw [front_card a,Fintype.card_fin] at e
  have g := (machine w).cut_le a
  rw [output,states] at g
  exact le_antisymm g e

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
