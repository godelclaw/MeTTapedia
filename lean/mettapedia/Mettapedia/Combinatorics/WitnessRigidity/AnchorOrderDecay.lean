import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDiscrepancy

/-!
# Reciprocal and square reciprocal estimates for the middle range of primes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

namespace Sieve

variable {S : Finset ℕ} {r p A B D W : ℕ}

theorem telescoping (hr : 0 < r) (hy : r ≤ Y) :
    ∑ i ∈ Ioc r Y, 1/(i:ℝ)^2 ≤ 1/(r:ℝ)-1/Y := by
  induction Y, hy using Nat.le_induction with
  | base => simp
  | succ Y hy ih =>
    have hh : 0 < (Y:ℝ) := by exact_mod_cast hr.trans_le hy
    have hu : 1/((Y:ℝ)+1)^2 ≤ 1/(Y:ℝ) - 1/(Y+1) := by
      field_simp
      linarith
    have he : Ioc r (Y+1) = insert (Y+1) (Ioc r Y) := by
      ext i
      simp only [mem_Ioc,mem_insert]
      omega
    rw [he,sum_insert (by simp),Nat.cast_succ]
    linarith

theorem harmonic (m : ℕ) :
    ∑ i ∈ Ioc (0:ℕ) (2^m), 1/(i:ℝ) ≤ (m:ℝ)+1 := by
  induction m with
  | zero => norm_num [show Ioc (0:ℕ) 1 = {1} by decide]
  | succ m ih =>
    let k := 2^m
    have hk : 0 < (k:ℝ) := by unfold k; positivity
    have he : Ioc 0 (k*2) = Ioc 0 k ∪ Ioc k (k*2) := by
      ext i
      simp only [mem_Ioc,mem_union]
      omega
    have hd : Disjoint (Ioc 0 k) (Ioc k (k*2)) := by
      rw [disjoint_left]
      exact fun _ ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2
    have hh : ∑ i ∈ Ioc k (k*2), 1/(i:ℝ) ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ Ioc k (k*2), 1/(k:ℝ) :=
          sum_le_sum fun i hi => one_div_le_one_div_of_le hk
            (by exact_mod_cast (mem_Ioc.mp hi).1.le)
        _ = 1 := by
          rw [sum_const,Nat.card_Ioc,show k*2-k = k by omega,nsmul_eq_mul]
          field_simp
    rw [pow_succ,he,sum_union hd,Nat.cast_succ]
    exact (add_le_add ih hh).trans_eq (by ring)

theorem medium_tail (hr : 0 < r) (hy : Y ≤ 2^m) (hs : S ⊆ Ioc r Y) :
    ∑ i ∈ S, 1/(i:ℝ)^2 ≤ 1/(r:ℝ) ∧ ∑ i ∈ S, 1/(i:ℝ) ≤ (m:ℝ)+1 := by
  constructor
  · rcases le_or_gt r Y with hh|hh
    · exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
        ((telescoping hr hh).trans (sub_le_self _ (by positivity)))
    rw [Ioc_eq_empty_of_le hh.le] at hs
    rw [subset_empty.mp hs,sum_empty]
    positivity
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (harmonic m)
  exact hs.trans (Ioc_subset_Ioc (Nat.zero_le _) hy)

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
