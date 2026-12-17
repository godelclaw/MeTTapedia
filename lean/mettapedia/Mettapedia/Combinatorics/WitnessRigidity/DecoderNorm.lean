import Mettapedia.Combinatorics.WitnessRigidity.Spin
import Mettapedia.Combinatorics.WitnessRigidity.DecoderWidth

/-!
# An affine form of nonzero squared norm missing four words

Five sign columns restricted to four rows admit a relation. If its
coefficient norm vanishes over the ternary field, exactly three terms
are present. Three nonzero terms summing to zero must be equal, so a
two-term relation is available. The argument works with any signs.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

open Spin

variable {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem sign_relation (C : J → X → F) (nz : ∀ i x, C i x ≠ 0)
    (few : Fintype.card X < Fintype.card J) (small : Fintype.card J ≤ 5) :
    ∃ a : J → F, (∀ x, ∑ i, a i * C i x = 0) ∧ ∑ i, a i * a i ≠ 0 := by
  classical
  let L (a : J → F) (x : X) := ∑ i, a i * C i x
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt L (by
    rw [Fintype.card_fun,Fintype.card_fun,ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) few)
  let a := u-v
  let T := univ.filter fun i => a i ≠ 0
  have zero (x) : ∑ i, a i * C i x = 0 := by
    simp only [a,Pi.sub_apply,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun e x)
  by_cases h : ∑ i, a i * a i = 0
  swap
  · exact ⟨a,zero,h⟩
  have card : T.card = 3 := by
    have d : (T.card : F) = 0 := by
      rw [← h,← sum_filter_of_ne (p := fun i => a i ≠ 0) (by
        intro i _ z
        exact left_ne_zero_of_mul z)]
      rw [sum_congr rfl (g := fun _ => (1:F)) (fun i hi => sq (mem_filter.mp hi).2)]
      simp [T]
    have div := (ZMod.natCast_eq_zero_iff T.card 3).mp d
    have l := (card_le_univ T).trans small
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have m := card_pos.mpr (show T.Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ _,sub_ne_zero.mpr hi⟩⟩)
    omega
  obtain ⟨i,j,k,ij,ik,jk,t⟩ := card_eq_three.mp card
  have live (l) (hl : l ∈ T) := (mem_filter.mp hl).2
  have n₁ := live i (by simp [t])
  have n₂ := live j (by simp [t])
  have n₃ := live k (by simp [t])
  have equal (x : X) : a i * C i x = a j * C j x := by
    have z : ∑ l ∈ T, a l * C l x = 0 := by
      refine (sum_subset (subset_univ T) ?_).trans (zero x)
      intro l _ hl
      have r : a l = 0 := by simpa [T] using hl
      rw [r,zero_mul]
    rw [t,sum_insert (by simp [ij,ik]),sum_pair jk] at z
    exact (show ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + (y+z) = 0 → x = y by decide)
      _ _ _ (mul_ne_zero n₁ (nz _ _)) (mul_ne_zero n₂ (nz _ _)) (mul_ne_zero n₃ (nz _ _)) z
  let b (l) := if l = i then a i else if l = j then -a j else 0
  have reduce (g : J → F) (f : ∀ l, b l = 0 → g l = 0) : ∑ l, g l = g i + g j := by
    rw [← sum_subset (subset_univ ({i,j} : Finset J)) (fun l _ hl => f _ (by
      simp only [mem_insert,mem_singleton,not_or] at hl
      simp [b,hl])),sum_pair ij]
  refine ⟨b,fun x => ?_,?_⟩
  · rw [reduce _ (by intro l e;rw [e,zero_mul])]
    simp [b,ij.symm,equal]
  · rw [reduce _ (by intro l e;rw [e,zero_mul])]
    simp [b,ij.symm,sq n₁,sq n₂]
    decide

omit [DecidableEq J] in
theorem norm_sum (C : J → X → F) {v : F}
    (unit : ∀ i, pair (C i) (C i) = v)
    (orth : ∀ i j, i ≠ j → pair (C i) (C j) = 0) (a : J → F) :
    pair (fun x => ∑ i, a i * C i x) (fun x => ∑ i, a i * C i x) =
      (∑ i, a i * a i) * v := by
  classical
  unfold pair
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_sum]
  rw [sum_comm]
  have entry (j) : (∑ x, a i * C i x * (a j * C j x)) =
      a i * a j * pair (C i) (C j) := by
    rw [pair,mul_sum]
    exact sum_congr rfl (fun x _ => mul_mul_mul_comm ..)
  simp_rw [entry]
  rw [sum_eq_single_of_mem i (mem_univ _),unit]
  intro j _ ne
  rw [orth i j ne.symm,mul_zero]

end Mettapedia.Combinatorics.WitnessRigidity.Observation
