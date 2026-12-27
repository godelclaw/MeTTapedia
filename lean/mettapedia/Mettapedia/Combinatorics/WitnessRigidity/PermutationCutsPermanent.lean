import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsFront
import Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanentResidue

/-!
# Every field needs at least half the subset count for a nonzero permanent
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
open Finset CutChain
open scoped Classical

variable {K I T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype T]

noncomputable section

variable {n : ℕ} {F : (Fin n → Fin n) → K} {c : T → K} {a : T → Fin n → Fin n → K}

open IntegralPermanent

/-- Only exchanges along the matching need preserve the weight up to
a nonzero ratio shared by the completions of a given pair. -/
theorem pair_ratios (h : Supported F) (e : Represents F c a) (pos : n ≠ 0)
    (swap : ∀ i < n/2, ∀ j k : Fin n, j.val = 2*i → k.val = 2*i+1 →
      ∀ p q, ∃ r : K, ∀ x, x j = p → x k = q → F x = r * F (x ∘ Equiv.swap j k)) :
    2^(n-1) ≤ Fintype.card T := by
  apply paired_bound h e pos
  intro i hi
  let j : Fin n := ⟨2*i,by omega⟩
  let k : Fin n := ⟨2*i+1,by omega⟩
  let s := front n (2*(i+1)) \ front n (2*i)
  have aj : j ∈ s := by simp [s,front,j]
  have ak : k ∈ s := by simp [s,front,k]; omega
  have d : k ≠ j := by simp [j,k]
  apply Switches.excludes
  intro x
  obtain ⟨r,z⟩ := swap i hi j k rfl rfl (x j) (x k)
  refine ⟨x ∘ Equiv.swap j k,{j},r,fun y => ⟨?_,?_⟩⟩
  · change F (joinAt s x y) = r * F (joinAt s (x ∘ Equiv.swap j k) y)
    rw [exchange aj ak]
    exact z (joinAt s x y) (by simp [joinAt,aj]) (by simp [joinAt,ak])
  change F (joinAt s (joinAt {j} (x ∘ Equiv.swap j k) x) y) = 0
  by_contra v
  exact d (((h _).mp v).1 (by simp [joinAt,aj,ak,d]))

theorem permanent {d : K} (nz : d ≠ 0) (pos : n ≠ 0) (e : Formula d c a) :
    2^(n-1) ≤ Fintype.card T := by
  let P (x : Fin n → Fin n) : K := if Function.Bijective x then d else 0
  have h : Supported P := by
    intro x
    unfold P
    split <;> simp_all
  apply exchange_bound h (show Represents P c a from e) pos
  intro i j _
  refine ⟨1,fun x => ?_⟩
  have e : Function.Bijective (x ∘ Equiv.swap i j) ↔ Function.Bijective x :=
    ⟨fun u => by simpa [Function.comp_assoc] using u.comp (Equiv.swap i j).bijective,
      fun u => u.comp (Equiv.swap i j).bijective⟩
  simp only [P,e,one_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
