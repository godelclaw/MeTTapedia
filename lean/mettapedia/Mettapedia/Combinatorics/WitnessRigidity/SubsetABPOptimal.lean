import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPNisan
import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPSign

/-!
# Simultaneously attaining every cut rank, vertex minimum and conditional edge minimum
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

def Optimal (F : (Fin n → Letter n) → K) :=
  (∃ M : Program K (Letter n) n, M.output = F ∧ M.vertices = 2^n ∧ M.cost = n*2^(n-1)) ∧
  (∀ M : Program K (Letter n) n, M.output = F → 2^n ≤ M.vertices ∧
    (M.vertices = 2^n → n*2^(n-1) ≤ M.cost ∧
      ∀ k < n, ∀ s : M.State k, n-k ≤ (M.out k s).card))

theorem lower {M : Program K (Letter n) n} {F : (Fin n → Fin n) → K}
    (h : M.output = rowSeries F) (e : Supported F) :
    2^n ≤ M.vertices ∧ (M.vertices = 2^n → n*2^(n-1) ≤ M.cost ∧
      ∀ k < n, ∀ s : M.State k, n-k ≤ (M.out k s).card) := by
  have g : Supported (cols M).output := (remove_rows h).symm ▸ e
  exact ⟨Program.vertex_floor g,fun v =>
    ⟨Program.cost_floor g v,fun _ a s => Program.at_least g v a s⟩⟩

theorem optimal {w : Weight K n} (h : Full w) : Optimal (rowSeries (series w)) := by
  refine ⟨⟨rows (machine w),?_,vertices w,cost w⟩,fun _ e => lower e (support h)⟩
  rw [row_output,output]

theorem inversion_twist {t : K} (h : t ≠ 0) :
    Optimal (rowSeries (series (twist n t))) :=
  optimal (twist_full h)

theorem cayley (K : Type*) [Field K] (n : ℕ) :
    Optimal (rowSeries (alternating K : (Fin n → Fin n) → K)) := by
  rw [← determinant]
  exact inversion_twist (neg_ne_zero.mpr one_ne_zero)

theorem unsigned (K : Type*) [Field K] (n : ℕ) :
    Optimal (rowSeries (fun x : Fin n → Fin n => if Function.Bijective x then (1:K) else 0)) := by
  rw [← show series (twist n (1:K)) = _ from funext permanent]
  exact inversion_twist one_ne_zero

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
