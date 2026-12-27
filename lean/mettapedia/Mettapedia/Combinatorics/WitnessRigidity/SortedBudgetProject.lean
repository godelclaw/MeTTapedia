import Mettapedia.Combinatorics.WitnessRigidity.SortedBudgetChart

/-!
# A sorted plan obtained by projecting two coordinates of any ordered law
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
open Finset JointTest LinearBudget
open scoped Classical

variable {I : Type*}
noncomputable section

open Quantile

variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
variable {t : Finset (∀ i, A i)} {w : (∀ i, A i) → ℝ}
variable {μ : ∀ i, A i → ℝ} {m : ℝ}

def pair (i j : I) (z : ∀ i, A i) := (z i, z j)

theorem project (h : Sorted t w μ m) (i j : I) :
    ∃ π, Joint (μ i) (μ j) π ∧ Ordered π := by
  let π := mass t w (pair i j)
  have he (z) (hz : 0 < π z) : ∃ x ∈ t, pair i j x = z := by
    by_contra hn
    have hh : π z = 0 := by
      apply sum_eq_zero
      intro x hx
      simp only [mem_filter] at hx
      exact (hn ⟨x,hx⟩).elim
    exact hz.ne' hh
  have hh (P : A i × A j → Prop) :
      mean π (bit P) = ∑ z ∈ t with P (pair i j z), w z := by
    rw [← sum_event t w (pair i j) P,sum_filter]
    simp [π,mean,bit,mul_ite]
  refine ⟨π,⟨?_,?_,?_⟩,?_⟩
  · intro z
    apply sum_nonneg
    intro x hx
    simp only [mem_filter] at hx
    exact h.nn _ hx.1
  · intro x
    rw [← rows]
    exact (hh (fun z => z.1 = x)).trans (h.marg i x)
  · intro y
    rw [← cols]
    exact (hh (fun z => z.2 = y)).trans (h.marg j y)
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := he x hx
    obtain ⟨b,hb,rfl⟩ := he y hy
    rcases h.chain a ha b hb with hn|hn
    · exact .inl ⟨hn i,hn j⟩
    · exact .inr ⟨hn i,hn j⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
