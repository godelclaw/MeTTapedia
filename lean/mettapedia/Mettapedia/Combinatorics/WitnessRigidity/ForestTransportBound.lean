import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportCharge
import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportSavings

/-!
# A local bound for an arbitrary number of matching observers
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {I X : Type*} [Fintype I] [Fintype X]

def tests (σ : Palette I X) (i : I) := miss (σ i) id

variable {p q : X → ℝ} {σ : Palette I X}

theorem credit (hp : Law p) (hq : Law q) (e : Equiv.Perm X) :
    1 - value p q (miss e id) ≤ ∑ x, min (p x) (q (e x)) := by
  obtain ⟨π,hπ,he⟩ := attained hp hq (miss e id)
  rw [← he,← (hπ.law hp).total]
  simp only [cost,mean,← sum_sub_distrib,Fintype.sum_prod_type,Function.uncurry]
  apply sum_le_sum
  intro x _
  rw [sum_eq_single (e x)]
  · simpa [miss] using le_min (hπ.le_row x (e x)) (hπ.le_col x (e x))
  · intro y _ h
    simp [miss,Ne.symm h]
  simp

theorem savings_bound [Nonempty I] (hp : Law p) (hq : Law q)
    (h : Forest left (right σ) (active σ p q)) (r : Bool × X) :
    (Fintype.card I : ℝ) * saving (tests σ) p q ≤
      (Fintype.card I - 1 : ℝ) * (2 - weight p q r) := by
  refine (by_agreement hp hq (fun i => unit_miss (σ i) id)).trans ?_
  have hnn : (0:ℝ) ≤ Fintype.card I - 1 := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)
  exact mul_le_mul_of_nonneg_left ((sum_le_sum (fun i _ => credit hp hq (σ i))).trans
    (le_sub_iff_add_le.mpr (private_bound hp hq h r))) hnn

theorem heavy {m : ℕ} (hp : Law p) (hm : (live p).card ≤ m) : ∃ x, 1 ≤ (m:ℝ) * p x := by
  have ht : ∑ x ∈ live p, p x = 1 := by
    rw [← hp.total]
    exact sum_subset (subset_univ _) (fun x _ hx => le_antisymm
      (le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))) (hp.nn x))
  have hn : (live p).Nonempty := by
    by_contra! h
    simp [h] at ht
  obtain ⟨x,hx,he⟩ := exists_max_image (live p) p hn
  have hl := sum_le_sum (s := live p) he
  rw [ht,sum_const,nsmul_eq_mul] at hl
  exact ⟨x,hl.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (hp.nn _))⟩

theorem local_bound [Nonempty I] {m : ℕ} (hm : 0 < m)
    (h : LocalForest left (right σ) (Fintype.card I * m))
    (hp : Law p) (hq : Law q) (hs : min (live p).card (live q).card ≤ m) :
    (Fintype.card I : ℝ) * saving (tests σ) p q ≤
      (Fintype.card I - 1 : ℝ) * (2 - 1 / m) := by
  have hn : (0:ℝ) < m := by positivity
  obtain ⟨r,hr⟩ : ∃ r, 1 / (m:ℝ) ≤ weight p q r := by
    rcases min_le_iff.mp hs with hu|hu
    · obtain ⟨x,hx⟩ := heavy hp hu
      exact ⟨(false,x),(div_le_iff₀' hn).mpr hx⟩
    obtain ⟨x,hx⟩ := heavy hq hu
    exact ⟨(true,x),(div_le_iff₀' hn).mpr hx⟩
  have hf := h _ ((active_bound σ p q).trans (Nat.mul_le_mul_left _ hs))
  exact (savings_bound hp hq hf r).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hr _) (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)))

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
