import Mettapedia.Combinatorics.WitnessRigidity.BoundaryMasks

/-!
# A high-rank table of twice minimum weight has a binary split

A nonconstant affine multiplier preserving order either takes two
values, or its three complements put a strict cap on the rank.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


omit [DecidableEq ι] in
theorem three_counts (f : Finset ι → F) (z : F → Finset ι → F)
    (e : ∀ a x, z a x = 0 ↔ g x = a) :
    weight (f*z 0) + weight (f*z 1) + weight (f*z 2) = 2*weight f := by
  have w (v : Finset ι → F) : weight v = ∑ x, if v x ≠ 0 then 1 else 0 := by
    rw [← sum_filter]
    simp [weight]
  simp only [w,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [Pi.mul_apply,ne_eq,mul_eq_zero,e]
  rcases (show ∀ a : F, a = 0 ∨ a = 1 ∨ a = 2 by decide) (g x) with l|l|l <;>
    by_cases v : f x = 0 <;> simp [l,v,show (2:F) ≠ 0 by decide,show (2:F) ≠ 1 by decide,
      show (1:F) ≠ 2 by decide,show (0:F) ≠ 2 by decide]

theorem mask_cap (ord : Vanishes (f*g) n) (lh : LinearForm h)
    (cover : ∀ x, g x ≠ 0 ∨ h x ≠ 0) (pos : 0 < weight (f*(g*h)))
    (dim : 1+n+4 ≤ finrank F (readings f)) (total : weight f = 2*2^n)
    (off : ∀ x, g x ≠ 0 → h x ≠ 0 → u x = 0) :
    2*weight (f*u) ≤ 3*2^n ∧ 2*(1+n)+3 ≤
      finrank F (readings (f*g)) + finrank F (readings (f*h)) := by
  have o : Vanishes (f*(g*h)) (n-1) := by rw [← mul_assoc]; exact ord.mul_linear lh
  have d := dimension_min o pos
  have a := submodular f cover
  have q := o.minimum pos
  have := pow_pred n
  constructor
  · have x : weight (f*(g*h)) + weight (f*u) ≤ weight f := by
      let S := univ.filter (fun x => (f*(g*h)) x ≠ 0)
      let T := univ.filter (fun x => (f*u) x ≠ 0)
      have dis : Disjoint S T := by
        apply disjoint_left.mpr
        intro x hx ht
        have r := (mem_filter.mp hx).2
        have l := (mem_filter.mp ht).2
        simp only [Pi.mul_apply,ne_eq,mul_eq_zero,not_or] at r l
        exact l.2 (off _ r.2.1 r.2.2)
      change S.card + T.card ≤ _
      rw [← card_union_of_disjoint dis]
      apply card_le_card
      intro x hx
      rcases mem_union.mp hx with l|l <;>
        exact mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul (mem_filter.mp l).2⟩
    omega
  omega

theorem two_values (o : Vanishes f n) (lg : LinearForm g) (deep : Vanishes (f*g) n)
    (dim : 1+n+4 ≤ finrank F (readings f)) (total : weight f = 2*2^n) :
    ∃ a : F, ∀ x, f x ≠ 0 → g x ≠ a := by
  by_contra! all
  let z (a : F) := fun x => g x - a
  have ze (a x) : z a x = 0 ↔ g x = a := sub_eq_zero
  have good (a) : Vanishes (f*z a) n := by
    convert deep.sub (o.scale a) using 1
    ext x; simp [z,mul_sub,mul_comm]
  have pos (a) : 0 < weight (f*z a) := by
    obtain ⟨x,hx,e⟩ := all (a+1)
    exact weight_pos.mpr ⟨x,mul_ne_zero hx (mt (ze _ _).mp (by simp [e]))⟩
  have pair (a b c : F) (ne : a ≠ b) (ac : c ≠ a) (bc : c ≠ b)
      (three : ∀ t, t ≠ a → t ≠ b → t = c) :
      2*weight (f*z c) ≤ 3*2^n ∧ 2*(1+n)+3 ≤
        finrank F (readings (f*z a)) + finrank F (readings (f*z b)) := by
    refine mask_cap (good a) (lg.sub (LinearForm.const b)) ?_ ?_ dim total ?_
    · intro x
      by_cases h : g x = a
      · exact .inr (mt (ze _ _).mp (h ▸ ne))
      exact .inl (mt (ze _ _).mp h)
    · obtain ⟨x,hx,e⟩ := all c
      exact weight_pos.mpr ⟨x,mul_ne_zero hx (mul_ne_zero
        (mt (ze _ _).mp (e.symm ▸ ac)) (mt (ze _ _).mp (e.symm ▸ bc)))⟩
    intro x u v
    exact (ze _ _).mpr (three _ (mt (ze _ _).mpr u) (mt (ze _ _).mpr v))
  obtain ⟨e0,d0⟩ := pair 1 2 0 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨e1,d1⟩ := pair 2 0 1 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨e2,d2⟩ := pair 0 1 2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r0,s0,t0⟩ := dimension_cap (good 0) (pos 0) e0
  obtain ⟨r1,s1,t1⟩ := dimension_cap (good 1) (pos 1) e1
  obtain ⟨r2,s2,t2⟩ := dimension_cap (good 2) (pos 2) e2
  have := three_counts f z ze
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
