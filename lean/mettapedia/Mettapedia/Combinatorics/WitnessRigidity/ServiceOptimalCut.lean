import Mettapedia.Combinatorics.WitnessRigidity.ServiceProfileProduct

/-!
# Every optimal cut respects the strict level sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}

theorem Profile.cut (h : Profile d s r w) (k : ℚ) (u : Finset X) (v : Finset Z)
    (hs : access d s u ⊆ v)
    (he : (u.card : ℚ) - k*v.card = excess w k) :
    high r k ⊆ u ∧ high w k ⊆ v ∧ (∀ z ∈ v, k ≤ w z) ∧ (u.card : ℚ) = ∑ z ∈ v, w z := by
  have ha := (h.cover u).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => h.nonneg z))
  have hb : ∑ z ∈ v, (w z-k) = (∑ z ∈ v, w z) - k*v.card := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm k]
  have hc (z) (_ : z ∈ v) : w z - k ≤ max (w z-k) 0 := le_max_left _ _
  have hd : (∑ z ∈ v, max (w z-k) 0) ≤ excess w k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)
  have heq : ∑ z ∈ v, (w z-k) = ∑ z ∈ v, max (w z-k) 0 :=
    le_antisymm (sum_le_sum hc) (hd.trans (he.symm.trans_le
      ((sub_le_sub ha le_rfl).trans_eq hb.symm)))
  have ht : (u.card : ℚ) = ∑ z ∈ v, w z := le_antisymm ha (by linarith)
  have hv : high w k ⊆ v := by
    intro z hz
    by_contra hn
    have hh : 0 < max (w z-k) 0 :=
      (sub_pos.mpr (mem_filter.mp hz).2).trans_le (le_max_left _ _)
    have hl : (∑ z ∈ v, max (w z-k) 0) < excess w k :=
      sum_lt_sum_of_subset (subset_univ _) (mem_univ _) hn hh fun _ _ _ => le_max_right _ _
    linarith
  refine ⟨?_,hv,?_,ht⟩
  · have hh : access d s (u ∪ high r k) ⊆ v := by
      rw [join_access]
      exact union_subset hs ((h.restrict k).trans hv)
    have hl := (h.cover _).trans ((sum_le_sum_of_subset_of_nonneg hh
      (fun z _ _ => h.nonneg z)).trans_eq ht.symm)
    have heq := eq_of_subset_of_card_le (subset_union_left (s₂ := high r k))
      (show (u ∪ high r k).card ≤ u.card by exact_mod_cast hl)
    rw [heq]
    exact subset_union_right
  intro z hz
  have hh := (sum_eq_sum_iff_of_le hc).mp heq z hz
  exact sub_nonneg.mp ((le_max_right _ _).trans_eq hh.symm)

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
