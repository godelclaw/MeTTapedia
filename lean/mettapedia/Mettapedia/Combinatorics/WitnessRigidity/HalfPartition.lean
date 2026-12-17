import Mettapedia.Combinatorics.WitnessRigidity.QuadraticBalance

/-!
# A balanced part of a minimum word cannot be corrected at one point

Project the two parts to a pivot of the minimum word. After
normalization one part becomes a balanced indicator. A one-point
correction of order two lower would give a quadratic off by one.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

open Spin

theorem projection_rigid (h : Vanishes f (S.card-2)) (big : 5 ≤ S.card)
    (u : ∀ x ⊆ S, g x = 0 ∨ g x = 1) (half : tally S g = 2^(S.card-1))
    (hz : z ⊆ S) (same : ∀ x ⊆ S, x ≠ z → projected f S x = g x) :
    projected f S z = g z := by
  have b := one_exception ((h.projected_cost S).mono (by omega)) big z
    (fun x hx n => by rw [same x hx n]; exact u x hx)
  by_contra n
  apply projected_balance h (by omega) b
  rw [← half]
  unfold tally
  have inside := mem_powerset.mpr hz
  rw [← add_sum_erase _ _ inside,← add_sum_erase _ (fun x => present (g x)) inside]
  have e : ∑ x ∈ S.powerset.erase z, present (projected f S x) =
      ∑ x ∈ S.powerset.erase z, present (g x) := by
    refine sum_congr rfl fun x hx => ?_
    rw [same x (mem_powerset.mp (mem_erase.mp hx).2) (mem_erase.mp hx).1]
  rw [e]
  rcases b z hz with a|a <;> rcases u z hz with c|c <;>
    simp [a,c,present] at n ⊢ <;> omega

theorem normalized_part (p : Pivot u S) (w : weight u = 2^S.card)
    (agree : ∀ x, f x ≠ 0 → u x = f x) :
    let g := projected (fun x => (face u S ∅)⁻¹ * f x) S
    (∀ x ⊆ S, g x = 0 ∨ g x = 1) ∧ tally S g = weight f := by
  let c := (face u S ∅)⁻¹
  let g := projected (fun x => c * f x) S
  have e (x) (hx : x ⊆ S) : (g x = 0 ∨ g x = 1) ∧ present (g x) = (cell f S x).card := by
    have lin : g x = c * ((-1:F)^x.card * face f S x) := by
      unfold g projected signed face
      rw [inter_eq_left.mpr hx,← mul_sum,mul_left_comm]
    have sub : cell f S x ⊆ cell u S x := by
      intro z hz
      obtain ⟨a,b⟩ := mem_cell.mp hz
      exact mem_cell.mpr ⟨by rwa [agree z a],b⟩
    have n : (cell u S x).card = 1 := by
      have low (z) (hz : z ∈ S.powerset) : 1 ≤ (cell u S z).card :=
        card_pos.mpr (p.nonempty (mem_powerset.mp hz))
      exact ((sum_eq_sum_iff_of_le low).mp (by simp [sum_cell_card,w])
        _ (mem_powerset.mpr hx)).symm
    by_cases zero : cell f S x = ∅
    · rw [lin,face_eq_sum,zero]
      simp
    have sets := eq_of_subset_of_card_le sub (by rw [n]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr zero))
    have same : face f S x = face u S x := by
      rw [face_eq_sum,face_eq_sum,← sets]
      exact sum_congr rfl fun z hz => (agree z (mem_cell.mp hz).1).symm
    rw [lin,same,sets,n]
    change (c * signed u S x = 0 ∨ c * signed u S x = 1) ∧ present (c * signed u S x) = 1
    rw [p.lower.constant le_rfl hx,show c * face u S ∅ = 1 from inv_mul_cancel₀ p.detects]
    simp [present]
  refine ⟨fun x hx => (e x hx).1,?_⟩
  rw [tally,← sum_cell_card f S]
  exact sum_congr rfl (fun x hx => (e x (mem_powerset.mp hx)).2)

theorem half_partition (big : 3 ≤ m) (ord : Vanishes u (m+2))
    (w : weight u = 2^(m+2)) (half : weight f = 2^(m+1))
    (agree : ∀ x, f x ≠ 0 → u x = f x) (o : Finset ι) (c : F) (nz : c ≠ 0)
    (low : Vanishes (fun x => f x - if o = x then c else 0) m) : False := by
  obtain ⟨S,p⟩ := exists_pivot (weight_pos.mp (show 0 < weight u by rw [w]; positivity))
  have sz : S.card = m+2 := by
    have a := p.le ord
    have b := p.minimum
    by_contra ne
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+2+1 ≤ S.card by omega)
    rw [pow_succ] at this
    have := Nat.two_pow_pos (m+2)
    omega
  obtain ⟨ind,wt⟩ := normalized_part p (by rw [sz,w]) agree
  let a := (face u S ∅)⁻¹
  have da (y) (hy : y ⊆ S) :
      projected (fun x => a * (f x - if o = x then c else 0)) S y =
      projected (fun x => a * f x) S y - (-1:F)^y.card * (if o ∩ S = y then a*c else 0) := by
    simp only [projected,inter_eq_left.mpr hy,signed,face,mul_sub,sum_sub_distrib,
      mul_ite,mul_zero]
    rw [sum_ite_eq]; simp
  have he := projection_rigid (S := S) (z := o ∩ S) (low.scale a |>.mono (by omega))
    (by omega) ind (by rw [wt,half,sz,show m+2-1 = m+1 by omega]) inter_subset_right
    (fun x hx n => by rw [da x hx]; simp [a,Ne.symm n])
  rw [da _ inter_subset_right] at he
  simp [a,p.detects,nz] at he

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
