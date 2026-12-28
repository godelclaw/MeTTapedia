import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityLaw

/-!
# Binary decisions can need all requests in the presence of positive slack
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

def ends (e : I × I) (a : Bool) : I := if a then e.1 else e.2
def unitWeight (e : I × I) : ℝ := if e.1 = e.2 then 0 else 1

omit [Fintype I] in
theorem pairs_avoid : Avoid (ends (I := I)) unitWeight := by
  rintro ⟨i,j⟩ h k
  by_cases hi : i = k
  · have hj : j ≠ k := by
      intro hj
      simp [unitWeight,hj,hi] at h
    exact ⟨false,hj⟩
  exact ⟨true,hi⟩

omit [Fintype I] in
theorem pairs_nn (e : I × I) : 0 ≤ unitWeight e := by
  unfold unitWeight
  split <;> simp

theorem pairs_count (s : Finset I) :
    inside ends unitWeight s = s.card * ((s.card : ℝ) - 1) := by
  rw [inside,Fintype.sum_prod_type]
  have h (i : I) : (∑ j, if ∀ a, ends (i,j) a ∈ s then unitWeight (i,j) else 0) =
      if i ∈ s then (s.card : ℝ) - 1 else 0 := by
    by_cases hi : i ∈ s
    · have h₁ (j : I) : (if ∀ a, ends (i,j) a ∈ s then unitWeight (i,j) else 0) =
          (if j ∈ s then (1 : ℝ) else 0) - (if i = j then 1 else 0) := by
        by_cases hij : i = j
        · subst j
          simp [unitWeight,hi]
        simp [ends,unitWeight,hij,hi]
      simp_rw [h₁]
      simp [sum_sub_distrib,hi]
    simp [ends,hi]
  trans ∑ i, if i ∈ s then (s.card : ℝ) - 1 else 0
  · apply sum_congr rfl
    intro i _
    refine Eq.trans ?_ (h i)
    apply sum_congr rfl
    intro j _
    split <;> simp_all only
  rw [← sum_filter]
  simp [mul_sub]

theorem pairs_test (k : ℕ) :
    Checks (ends (I := I)) unitWeight (fun _ => (k : ℝ) - 1) (fun s => s.card ≤ k) := by
  rw [sparse_iff pairs_avoid pairs_nn]
  intro s hs
  rw [pairs_count,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)

theorem pairs_fail {k : ℕ} (h : k < Fintype.card I) :
    ¬ Transfers (fine (ends (I := I)) unitWeight)
      (coarse (fine ends unitWeight) (observe Prod.fst)) (fun _ => (k : ℝ) - 1) := by
  rw [transfer pairs_avoid pairs_nn]
  intro ht
  have hh := ht univ
  rw [pairs_count,sum_const,nsmul_eq_mul,card_univ] at hh
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Nat.zero_le k).trans_lt h
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right (by exact_mod_cast h :
    (k : ℝ) < Fintype.card I) 1) hp).not_ge hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
