import Mettapedia.Combinatorics.WitnessRigidity.BoundaryMasks

/-!
# Order three requires two disjoint information sets

Interpolate on a minimal separating sample. Orthogonality to every
weighted affine reading makes the complementary sample separating too.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


omit [DecidableEq ι] in
theorem interpolate_sample {D : Finset (Finset ι)}
    (z : ∀ u ∈ V, ZeroOn D u → u = 0) (sz : D.card ≤ finrank F V) :
    D.card = finrank F V ∧ ∀ g : D → F, ∃ u ∈ V, ∀ x : D, u x = g x := by
  let L : V →ₗ[F] (D → F) := (LinearMap.funLeft F F Subtype.val).comp V.subtype
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    exact Subtype.ext (z _ u.property (fun x hx => congrFun hu ⟨x,hx⟩))
  have a := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe] at a
  have sur : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj,finrank_pi,Fintype.card_coe]
    exact le_antisymm a sz
  refine ⟨le_antisymm sz a,fun g => ?_⟩
  obtain ⟨u,h⟩ := sur g
  exact ⟨_,u.property,congrFun h⟩

theorem two_samples (o : Vanishes f 3) : 2*finrank F (readings f) ≤ weight f := by
  classical
  obtain ⟨D,s,z⟩ := samples (readings f)
  obtain ⟨size,r⟩ := interpolate_sample z s
  let S := univ.filter (fun x => f x ≠ 0)
  have sub : D ⊆ S := by
    intro x hx
    obtain ⟨_,⟨g,_,rfl⟩,e⟩ := r (fun _ => 1)
    exact mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul (show f x*g x ≠ 0 from
      (e ⟨x,hx⟩).trans_ne one_ne_zero)⟩
  let L : readings f →ₗ[F] (↥(S \ D) → F) :=
    (LinearMap.funLeft F F Subtype.val).comp (readings f).subtype
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨_,g,l,rfl⟩ zero
    refine Subtype.ext (z _ ⟨_,l,rfl⟩ (fun x hx => ?_))
    obtain ⟨_,⟨h,lh,rfl⟩,pick⟩ := r (fun y => if y.val = x then 1 else 0)
    have w : Vanishes (f*g*h) 1 := (o.mul_linear l).mul_linear lh
    have e := w ∅ (by simp)
    simp only [face,inter_empty,filter_true] at e
    rw [sum_eq_single x] at e
    · have a : f x * h x = 1 := by simpa using pick ⟨x,hx⟩
      have n : h x ≠ 0 := right_ne_zero_of_mul (a.trans_ne one_ne_zero)
      exact (mul_eq_zero.mp e).resolve_right n
    · intro y _ yx
      by_cases yd : y ∈ D
      · have d : f y * h y = 0 := by simpa [yx] using pick ⟨y,yd⟩
        rw [Pi.mul_apply,Pi.mul_apply,mul_right_comm,d,zero_mul]
      by_cases ys : f y = 0
      · simp [ys]
      have a : (f*g) y = 0 := congrFun zero ⟨y,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ys⟩,yd⟩⟩
      simp [a]
    simp
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe,card_sdiff_of_subset sub,size] at this
  change _ ≤ S.card
  omega

theorem Tight.large_order (w : Tight f m r) (big : 4 ≤ r) : 4 ≤ m := by
  have t := w.light
  have pos := tariff_mono big
  rw [← w.eq,charge_le,tariff,price_eq (by decide)] at pos
  norm_num at pos
  have p : 15*2^m ≤ 8*weight f := by
    exact_mod_cast (show 15*(2:ℚ)^m ≤ 8*weight f by linarith)
  have i : 3 ≤ m := by
    by_contra! no
    interval_cases m <;> norm_num at p t <;> omega
  by_contra! no
  rw [show m = 3 by omega] at w t
  norm_num at t
  have e := two_samples w.lower
  rw [w.dim] at e
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
