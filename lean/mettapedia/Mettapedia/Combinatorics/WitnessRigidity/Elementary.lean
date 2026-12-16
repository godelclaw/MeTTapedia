import Mettapedia.Combinatorics.WitnessRigidity.Cubic

/-!
# Pins and literals on dense subsets

An affine read that uses at most one direction and is Boolean
on a strict majority of the cube is a pin or a literal on the
entire cube. If it is Boolean everywhere, the bound on directions
is automatic in characteristic different from two.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K]
  {g h : Finset ι → K} {S Y z : Finset ι} {i j k : ι}

def Elementary (S : Finset ι) (h : Finset ι → K) : Prop :=
  (∀ z ⊆ S, h z = 0) ∨ (∀ z ⊆ S, h z = 1) ∨
    ∃ i ∈ S, (∀ z ⊆ S, h z = bit K i z) ∨ (∀ z ⊆ S, h z = 1 - bit K i z)

omit [DecidableEq K] in
theorem Elementary.bit (a : Elementary S h) (hz : z ⊆ S) : h z = 0 ∨ h z = 1 := by
  rcases a with e|e|⟨i,_,e|e⟩
  · exact .inl (e _ hz)
  · exact .inr (e _ hz)
  · rw [e _ hz]
    exact bit_eq_zero_or_one K i z
  · rw [e _ hz]
    rcases bit_eq_zero_or_one K i z with t|t <;> simp [t]

theorem successes.edge (hi : i ∈ S) (many : 2^S.card < 2 * successes S h) :
    ∃ z ⊆ S.erase i, (h z = 0 ∨ h z = 1) ∧ (h (insert i z) = 0 ∨ h (insert i z) = 1) := by
  by_contra hn
  have he (z) (hz : z ∈ (S.erase i).powerset) : good (h z) + good (h (insert i z)) ≤ 1 := by
    unfold good
    split_ifs with a b
    · exact (hn ⟨z,mem_powerset.mp hz,a,b⟩).elim
    all_goals decide
  have hs := sum_le_sum he
  rw [sum_add_distrib,← sum_powerset_insert (notMem_erase i S),insert_erase hi,
    sum_const_nat (m := 1) (fun _ _ => rfl),card_powerset,mul_one] at hs
  unfold successes at many
  conv_lhs at many => rw [← card_erase_add_one hi,pow_succ]
  omega

theorem LinearForm.elementary (hh : LinearForm h) (many : 2^S.card < 2 * successes S h)
    (small : (directions S h).card ≤ 1) : Elementary S h := by
  by_cases hn : ∃ i ∈ S, slope h i ≠ 0
  · obtain ⟨i,hi,bi⟩ := hn
    obtain ⟨z,hz,h₀,h₁⟩ := successes.edge hi many
    have zero (j) (hj : j ∈ S) (ne : j ≠ i) : slope h j = 0 := by
      by_contra he
      exact ne (card_le_one.mp small j (mem_filter.mpr ⟨hj,he⟩) i (mem_filter.mpr ⟨hi,bi⟩))
    obtain ⟨zs,iz⟩ := subset_erase.mp hz
    rw [hh.step iz] at h₁
    have e (y) (hy : y ⊆ S) : h y = h z + WitnessRigidity.bit K i y * slope h i := by
      rw [hh.expand z,sum_eq_zero (fun j hj => zero _ (zs hj) (by rintro rfl; contradiction)),
        add_zero,hh.expand y]
      by_cases iy : i ∈ y
      · rw [sum_eq_single_of_mem i iy (fun j hj => zero j (hy hj))]
        simp [WitnessRigidity.bit,iy]
      · rw [sum_eq_zero (fun j hj => zero _ (hy hj) (by rintro rfl; contradiction))]
        simp [WitnessRigidity.bit,iy]
    refine Or.inr (Or.inr ⟨i,hi,?_⟩)
    rcases h₀ with a|a <;> rcases h₁ with b|b
    · exact (bi (by linear_combination b - a)).elim
    · left; intro y hy
      rw [e _ hy,a,show slope h i = 1 by linear_combination b - a]
      ring
    · right; intro y hy
      rw [e _ hy,a,show slope h i = -1 by linear_combination b - a]
      ring
    · exact (bi (by linear_combination b - a)).elim
  · push Not at hn
    have e (z) (hz : z ⊆ S) : h z = h ∅ := by
      rw [hh.expand z,sum_eq_zero (fun j hj => hn j (hz hj)),add_zero]
    have hb : h ∅ = 0 ∨ h ∅ = 1 := by
      by_contra hc
      have hh : successes S h = 0 :=
        sum_eq_zero fun z hz => by rw [e _ (mem_powerset.mp hz),good,ite_eq_right hc]
      rw [hh,mul_zero] at many
      exact Nat.not_lt_zero _ many
    exact hb.elim (fun h => Or.inl (fun _ hz => (e _ hz).trans h))
      (fun h => Or.inr (Or.inl (fun _ hz => (e _ hz).trans h)))

theorem LinearForm.boolean (hh : LinearForm h) (ht : (2:K) ≠ 0)
    (hb : ∀ z ⊆ S, h z = 0 ∨ h z = 1) : Elementary S h := by
  have e : successes S h = 2^S.card := by
    have he (z) (hz : z ∈ S.powerset) : good (h z) = 1 :=
      ite_eq_left (hb z (mem_powerset.mp hz))
    rw [successes,sum_const_nat he,card_powerset,mul_one]
  refine hh.elementary (by rw [e]; have := Nat.two_pow_pos S.card; omega) ?_
  by_contra! hlarge
  obtain ⟨i,j,hi,hj,ij⟩ := one_lt_card_iff.mp hlarge
  obtain ⟨hi,bi⟩ := mem_filter.mp hi
  obtain ⟨hj,bj⟩ := mem_filter.mp hj
  have sq (z) (hz : z ⊆ S) : h z * (h z-1) = 0 := by
    rcases hb z hz with he|he <;> simp [he]
  have a := sq ∅ (empty_subset _)
  have b := sq {i} (singleton_subset_iff.mpr hi)
  have c := sq {j} (singleton_subset_iff.mpr hj)
  have d := sq (insert i {j}) (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
  have ei : h {i} = h ∅ + slope h i := hh.step (notMem_empty _)
  have ej : h {j} = h ∅ + slope h j := hh.step (notMem_empty _)
  rw [hh.step (by simp [ij] : i ∉ ({j} : Finset ι)),ej] at d
  rw [ei] at b
  rw [ej] at c
  apply mul_ne_zero (mul_ne_zero ht bi) bj
  linear_combination d - b - c + a

end Mettapedia.Combinatorics.WitnessRigidity
