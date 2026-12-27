import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPPadding
import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankCuts

/-!
# Nisan matrices indexed by prefixes and suffixes of actual lengths
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

open PrefixRank Matrix

variable {k l : ℕ}

theorem matrix_width (F : (Fin n → Letter n) → K) (j : ℕ) :
    (cut F j).rank = CutChain.width F (CutChain.front n j) := by
  have g : cut F j = flatten F (CutChain.front n j) := by
    ext x y
    rw [cut,flatten,of_apply,of_apply]
    apply congrArg F
    funext i
    simp [splice,joinAt,CutChain.front]
  rw [g]
  rfl

theorem lengths (F : (Fin (k+l) → Letter (k+l)) → K) :
    (cut F k).rank = (PrefixRank.split (m := k) (q := l) F).rank := by
  let v : Word (Letter (k+l)) (k+l) := fun i => (i,i)
  apply le_antisymm
  · have eq : cut F k = (PrefixRank.split F).submatrix (fun u i => u (Fin.castAdd l i))
        (fun a j => a (Fin.natAdd k j)) := by
      ext u a
      exact congrArg F (slice_append u a)
    rw [eq]
    exact rank_submatrix_le _ _ _
  have eq : PrefixRank.split (m := k) (q := l) F = (cut F k).submatrix
      (fun a => Fin.append a (fun j => v (Fin.natAdd k j)))
      (fun b => Fin.append (fun i => v (Fin.castAdd l i)) b) := by
    ext a b
    exact congrArg F (splice_append _ _ _ _).symm
  rw [eq]
  exact rank_submatrix_le _ _ _

theorem nisan {w : Weight K (k+l)} (h : Full w) :
    (PrefixRank.split (m := k) (q := l) (rowSeries (series w))).rank = (k+l).choose k := by
  rw [← lengths,matrix_width,row_rank]
  exact rank h (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
