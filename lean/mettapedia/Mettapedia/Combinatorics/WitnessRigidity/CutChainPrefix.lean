import Mettapedia.Combinatorics.WitnessRigidity.CutChainSum
import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankCuts

/-!
# Summing ordinary prefix ranks when the differences exclude product vectors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutChain
open Finset Submodule Module
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [Fintype T]

noncomputable section

variable {n : ℕ} {F : (Fin n → J) → K} {c : T → K} {a : T → Fin n → J → K}

def front (n i : ℕ) := (univ : Finset (Fin n)).filter (fun j => j.val < i)

theorem prefix_eq (F : (Fin n → J) → K) (m : ℕ) :
    width F (front n m) = (PrefixRank.cut F m).rank := by
  have e : flatten F (front n m) = PrefixRank.cut F m := by
    ext x y
    simp only [flatten,Matrix.of_apply,PrefixRank.cut]
    apply congrArg F
    funext j
    simp [joinAt,front,PrefixRank.splice]
  rw [width,e]

theorem prefix_lower (h : Represents F c a) (l : ℕ → ℕ) (m : ℕ)
    (inc : ∀ i < m, l i ≤ l (i+1))
    (exc : ∀ i < m, Excludes F (front n (l (i+1)) \ front n (l i))) :
    ∑ i ∈ range (m+1), (PrefixRank.cut F (l i)).rank ≤ Fintype.card T := by
  simp_rw [← prefix_eq]
  apply lower h (fun i => front n (l i)) m _ exc
  intro i hi x hx
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 (inc i hi)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.CutChain
