import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingExteriorTotal

/-!
# A correlated sample for every part of a graph partition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct CrossRead SkipLaw SkipTrace SkipSparse SkipLoad ConflictHybrid
open scoped Classical BigOperators

noncomputable section

variable {I J C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}

variable [Fintype J] {owner : I → J}

theorem donors (hg : Host G side paint s) (hr : PercentRead.Rich G)
    (he : 2*(right side).card = Fintype.card I)
    (hu : ∀ j, (part owner univ j).card ≤ 100*s) :
    ∃ σ : J → Equiv.Perm (Word I), (∀ i x, σ (owner i) x i = x i) ∧
      37508/100000 * (Fintype.card I : ℝ) ≤
        ∑ i ∈ right side, gain (nb G i) (nb G i) (σ (owner i)) := by
  choose σ fix lower using fun j => simultaneous hg.degree
    (part owner (right side) j) (part owner univ j)
  refine ⟨σ,fun i => fix _ i (mem_filter.mpr ⟨mem_univ _,rfl⟩),?_⟩
  have eq (j : J) : (∑ i ∈ part owner (right side) j, gain (nb G i) (nb G i) (σ j)) =
      ∑ i ∈ part owner (right side) j, gain (nb G i) (nb G i) (σ (owner i)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  have hl := sum_le_sum (s := univ) (fun j _ => lower j)
  simp_rw [eq,sum_sub_distrib,← mul_sum,← Nat.cast_sum,part_count] at hl
  simp only [sum_sub_distrib,← mul_sum,← Nat.cast_sum,part_count] at hl
  have ht : 100000 * ((right side).card : ℝ) ≤
      1000 * (↑(∑ j, (link G side owner j).card) : ℝ) + 1003 * Fintype.card I := by
    exact_mod_cast total_exterior hg hr he hu
  have hh : 2*((right side).card : ℝ) = Fintype.card I := by exact_mod_cast he
  rw [← sum_fiberwise _ owner]
  unfold link outside at ht
  unfold ConflictHybrid.part at hl ht
  linarith only [ht,hh,hl,Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
