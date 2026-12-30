import Mettapedia.Combinatorics.WitnessRigidity.GapLock
import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockTail

/-!
# Avoiding all large conflict faces with one bit per directed edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad RereadGap
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I C : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n k : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x : Bits I}

variable {K L : Type*} [Fintype L]

def Dense (G : I → I → Prop) (side : I → Bool) :=
  ∃ T ⊆ right side, 45 * Fintype.card I < 91 * T.card ∧ ∀ j ∈ T, (nb G j).card = 100

theorem dense (hd : ∀ i, (nb G i).card ≤ 100) (hr : PercentRead.Rich G)
    (he : 2 * (right side).card = Fintype.card I) (hn : 0 < Fintype.card I) :
    Dense G side := by
  refine ⟨right side \ PercentRead.deficient G,sdiff_subset,?_,?_⟩
  · have hh := PercentRead.deficit hd
    have hu := card_le_card (show right side ∩ PercentRead.deficient G ⊆ PercentRead.deficient G from inter_subset_right)
    rw [card_sdiff,inter_comm]
    unfold PercentRead.Rich at hr
    omega
  · intro j hj
    by_contra h
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem small_tail (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (h : Dense G side) (hk : k ≤ 2^(Fintype.card I / 8)) :
    k * (∑ x ∈ univ.filter (fun x => ¬ Allowed G x),
      (2:ℝ)⁻¹ ^ (RereadGap.conflicts G x).card) < 1 := by
  obtain ⟨T,ht,hh,hf⟩ := h
  have he : (45:ℝ)*Fintype.card I < 91*T.card := by exact_mod_cast hh
  have hu : (8:ℝ)*↑(Fintype.card I / 8) ≤ Fintype.card I := by
    exact_mod_cast Nat.mul_div_le (Fintype.card I) 8
  have hp : (k:ℝ) ≤ exp (↑(Fintype.card I / 8)*log 2) := by
    rw [exp_nat_mul,exp_log (by norm_num)]
    exact_mod_cast hk
  apply lt_of_le_of_lt (mul_le_mul hp (tail hs hd ha ht hf) (sum_nonneg fun x _ => by positivity) (exp_pos _).le)
  rw [← exp_add,← add_mul,exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith only [he,hu]) (log_pos (by norm_num))

theorem budget (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (ha : Across G side) (h : Dense G side)
    (hb : Fintype.card L = 2) (hk : k ≤ 2^(Fintype.card I / 8)) :
    (∑ x ∈ univ.filter (fun x => ¬ Allowed G x),
      k * Fintype.card (↥(locked G x) → L)) < Fintype.card (Labels G L) := by
  have he := mul_lt_mul_of_pos_right (small_tail hs hd ha h hk)
    (by positivity : 0 < (2:ℝ)^(arcs G).card)
  rw [one_mul,mul_sum,sum_mul] at he
  have hx (x : Bits I) : (k:ℝ)*(2:ℝ)⁻¹ ^ (RereadGap.conflicts G x).card * 2^(arcs G).card =
      k * (2:ℝ)^(locked G x).card := by
    rw [← locked_count G x,pow_add,inv_pow]
    field_simp
  simp_rw [hx] at he
  simp only [Labels,Fintype.card_fun,Fintype.card_coe,hb]
  exact_mod_cast he

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
