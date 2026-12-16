import Mettapedia.Combinatorics.WitnessRigidity.Endpoint

/-!
# Nondegeneracy and the sharp three-extension bound

A centered observable can be tested against another one as soon as
one of its nonzero values occurs in a cell with at most four points.
Otherwise the weighted observable restricted to the cell would have
order at least two, yet only three nonzero entries. This excludes the
fourth point left open by the two-coordinate projection bound.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {D : Finset (Finset ι)}

theorem Pivot.detect_local (p : Pivot f Y) (hg : Centered f Y g) (hx : x ∈ cell f Y y)
    (gx : g x ≠ 0) (small : (cell f Y y).card ≤ 4) :
    ∃ h, Centered f Y h ∧ pairing f Y g h y ≠ 0 := by
  by_contra! hn
  have hy : y ⊆ Y := (mem_cell.mp hx).2 ▸ inter_subset_right
  let k := fun a => f a * g a
  let w := fun a => if a ∩ Y = y then k a else 0
  have hv : Vanishes w 2 := by
    intro S hs
    have hc : face k Y y = 0 := hg.zero y hy
    rcases Nat.eq_zero_or_pos S.card with e|e
    · rw [card_eq_zero.mp e]
      simpa only [face,w,sum_filter,inter_empty,ite_true] using hc
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have hm := hn _ (p.centered_bit i)
    have eq : face w {i} ∅ =
        (1 - predict f Y i y) * face k Y y - pairing f Y g (deviation f Y i) y := by
      unfold pairing face
      rw [sum_filter,sum_filter,sum_filter,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      by_cases ha : a ∩ Y = y
      · by_cases hi : i ∈ a
        · simp [w,k,ha,deviation,predict_eq ha,bit,hi,inter_singleton_of_mem]
          ring
        · simp [w,k,ha,deviation,predict_eq ha,bit,hi,inter_singleton_of_notMem]
          ring
      · simp [w,ha]
    rw [eq,hc,mul_zero,hm,sub_zero]
  have hw : w x ≠ 0 := by
    simp [w,k,(mem_cell.mp hx).2,(mem_cell.mp hx).1,gx]
  have bound : 4 ≤ weight w := hv.minimum (weight_pos.mpr ⟨x,hw⟩)
  let A := univ.filter (fun a => w a ≠ 0)
  have mem (a) : a ∈ A ↔ a ∈ cell f Y y ∧ g a ≠ 0 := by
    simp [A,w,k,and_assoc,and_comm]
  have eq : A = cell f Y y :=
    eq_of_subset_of_card_le (fun a ha => ((mem a).mp ha).1) (small.trans bound)
  have he (a) (ha : a ∈ cell f Y y) : g a * g a = 1 := by
    rw [← eq] at ha
    exact (show ∀ u : F, u ≠ 0 → u*u = 1 by decide) _ ((mem a).mp ha).2
  have test := hn _ hg
  rw [pairing_sum, sum_congr rfl (g := f) (fun a ha => by rw [he a ha,mul_one]),
    ← face_eq_sum] at test
  exact p.face_ne hy test

theorem Pivot.detect (p : Pivot f Y) (t : 2 * weight f ≤ 3 * 2^Y.card)
    (hg : Centered f Y g) (lg : Live f g) :
    ∃ h, Centered f Y h ∧ 0 < weight (pairing f Y g h) := by
  obtain ⟨x,hx,gx⟩ := lg
  obtain ⟨h,hh,ne⟩ := p.detect_local hg (mem_cell.mpr ⟨hx,rfl⟩) gx (p.at_most_four t _)
  exact ⟨h,hh,weight_pos.mpr ⟨_,ne⟩⟩

/-- If all pairs of nonzero tests have a common double then the centered
forms have rank at most one, even if the full excess bound is tight. -/
theorem Pivot.truncated_rank (p : Pivot f Y) (t : 2 * weight f ≤ 3 * 2^Y.card)
    (b : 2 * ∑ u ∈ Y.powerset, min 2 (allowance f Y ∅ u) < 2 ^ Y.card)
    (hg : Centered f Y g) (hh : Centered f Y h) (lg : Live f g) (lh : Live f h) :
    (∀ x, f x ≠ 0 → g x = h x) ∨ (∀ x, f x ≠ 0 → g x = -h x) := by
  refine p.rank_one_of_mixed b ?_ (zeroOn_empty _) (zeroOn_empty _) hg hh lg lh
  intro u v zu zv hu hv lu lv
  obtain ⟨r,hr,ar⟩ := p.detect t hu lu
  obtain ⟨s,hs,as'⟩ := p.detect t hv lv
  obtain ⟨w,hw,hc,ha,hb⟩ := p.common_double_of_bound b zu zv hu hr hv hs ar as'
  obtain ⟨a,d,ne,e⟩ := card_eq_two.mp hc
  rw [hu.pairing_double hr p hw e ne] at ha
  rw [hv.pairing_double hs p hw e ne] at hb
  have au : u a ≠ 0 := fun h₀ => ha (by rw [h₀,zero_mul,mul_zero])
  have av : v a ≠ 0 := fun h₀ => hb (by rw [h₀,zero_mul,mul_zero])
  refine weight_pos.mpr ⟨w, ?_⟩
  rw [hu.pairing_double hv p hw e ne]
  exact mul_ne_zero (p.face_ne hw) (mul_ne_zero au av)

theorem Pivot.at_most_three (p : Pivot f Y) (t : 2 * weight f ≤ 3 * 2^Y.card)
    (y : Finset ι) : (cell f Y y).card ≤ 3 := by
  by_contra! hn
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (cell f Y y).card by omega)
  have hy : y ⊆ Y := (mem_cell.mp hx).2 ▸ inter_subset_right
  have bound (u) (hu : u ∈ Y.powerset) :
      min 2 (allowance f Y ∅ u) + 1 ≤ (cell f Y u).card := by
    have := card_pos.mpr (p.nonempty (mem_powerset.mp hu))
    unfold allowance
    omega
  have lt : min 2 (allowance f Y ∅ y) + 1 < (cell f Y y).card := by omega
  have hc := sum_lt_sum bound ⟨y,mem_powerset.mpr hy,lt⟩
  rw [sum_add_distrib, sum_cell_card, sum_const_nat (m := 1) (fun _ _ => rfl),
    card_powerset] at hc
  have b : 2 * ∑ u ∈ Y.powerset, min 2 (allowance f Y ∅ u) < 2 ^ Y.card := by omega
  obtain ⟨i,hi⟩ := exists_active (show 1 < (cell f Y y).card by omega)
  obtain ⟨z,hz⟩ := card_pos.mp hi
  have l : Live f (deviation f Y i) := varies_iff.mpr (weight_pos.mpr ⟨z,(mem_cell.mp hz).1⟩)
  obtain ⟨a,ha,ga⟩ := (show Live f (deviation f Y i) from l)
  obtain ⟨S,hs,hS,h⟩ := p.interpolate {a}
  rw [card_singleton] at hS
  have r : AffineProjection f S := by
    apply h.exact
    intro g hg zg lg
    apply ga
    rcases p.truncated_rank t b (p.centered_bit i) hg l lg with e|e <;>
      simp [e a ha,zg a (by simp)]
  have he := (r.cell_bound hs y).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show S.card - Y.card ≤ 1 by omega))
  omega

end Mettapedia.Combinatorics.WitnessRigidity
