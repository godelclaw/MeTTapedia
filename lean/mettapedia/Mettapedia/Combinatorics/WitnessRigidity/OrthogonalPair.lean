import Mettapedia.Combinatorics.WitnessRigidity.OrthogonalCells

/-!
# Two independent directions with one isotropic

In a totally isotropic ternary plane every one of the four
projective directions spends its entire weight out of the excess.
They cannot all be minimum, by counting their supports modulo three.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}

def Independent (f g h : Finset ι → F) := ∀ c : F, ∃ x, f x ≠ 0 ∧ h x ≠ g x * c

def adjust (h g : Finset ι → F) (c : F) (x : Finset ι) := h x - g x * c

theorem Direction.lower (d : Direction f Y g m) (hr : r ≤ m) :
    Direction f Y g r := ⟨d.toCentered,d.live,d.depth.mono hr⟩

theorem Direction.adjust (d : Direction f Y g m) (e : Direction f Y h m)
    (ind : Independent f g h) (c : F) : Direction f Y (adjust h g c) m := by
  obtain ⟨x,nz,hx⟩ := ind c
  refine ⟨e.sub (d.scale c),⟨x,nz,sub_ne_zero.mpr hx⟩,?_⟩
  have t : Vanishes (fun x => (f*g) x * c) m := by
    intro S h
    unfold face
    rw [← sum_mul]
    exact (congrArg (· * c) (d.depth S h)).trans (zero_mul c)
  convert e.depth.sub t using 1
  funext x
  simp [Filtration.adjust,mul_sub,mul_assoc]

theorem symm (f : Finset ι → F) (Y : Finset ι) (g h : Finset ι → F) :
    pairing f Y g h = pairing f Y h g := by
  funext y
  rw [pairing_sum,pairing_sum]
  exact sum_congr rfl fun x _ => by rw [mul_comm (g x)]

theorem pair_adjust (f : Finset ι → F) (Y : Finset ι)
    (u h g : Finset ι → F) (c : F) (y) :
    pairing f Y u (adjust h g c) y = pairing f Y u h y - pairing f Y u g y * c := by
  unfold pairing face adjust
  simp_rw [mul_sub,← mul_assoc, sum_sub_distrib,← sum_mul]

theorem adjust_zero (a : pairing f Y g g = 0) (b : pairing f Y g h = 0)
    (d : pairing f Y h h = 0) (c : F) :
    pairing f Y (adjust h g c) (adjust h g c) = 0 := by
  funext y
  have e := (symm f Y h g).trans b
  rw [pair_adjust,symm f Y _ h,symm f Y _ g,pair_adjust,pair_adjust,a,b,d,e]
  simp

omit [DecidableEq ι] in
/-- Count the four projective directions of a plane over the ternary field. -/
theorem four_counts (f g h : Finset ι → F) :
    3 ∣ weight (f*g) + weight (f*h) + weight (f*adjust h g 1) + weight (f*adjust h g (-1)) := by
  have dw (u : Finset ι → F) : weight u = ∑ x, if u x ≠ 0 then 1 else 0 := by
    rw [← card_filter]
    rfl
  rw [dw,dw,dw,dw,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply dvd_sum
  intro x _
  exact (show ∀ a b c : F, 3 ∣ (if a*b ≠ 0 then 1 else 0 : ℕ) +
    (if a*c ≠ 0 then 1 else 0) + (if a*(c-b*1) ≠ 0 then 1 else 0) +
    (if a*(c-b*(-1)) ≠ 0 then 1 else 0) by decide) (f x) (g x) (h x)

theorem Direction.self_lower (d : Direction f Y g m) (nz : pairing f Y g g ≠ 0) :
    2^m ≤ 2 * weight (pairing f Y g g) := by
  have pos : 0 < weight (pairing f Y g g) := by
    rw [weight_pos]
    by_contra! h
    exact nz (funext h)
  have k : Vanishes (pairing f Y g g) (m-1) := (d.depth.mul_linear d.linear).project Y
  have := k.minimum pos
  have := pow_pred m
  omega

theorem isotropic_pair (p : Pivot f Y) (a : Direction f Y g m) (d : Direction f Y h m)
    (ind : Independent f g h) (sg : pairing f Y g g = 0) (mix : pairing f Y g h = 0) :
    5 * 2^m + 4 * 2^Y.card ≤ 4 * weight f := by
  by_cases sh : pairing f Y h h = 0
  · by_contra! small
    have eq {u} (k : Direction f Y u m) (z : pairing f Y u u = 0) :
        weight (f*u) = 2^m := by
      have := fewer p z
      have := k.minimum
      have : 0 < 2^m := by positivity
      rcases k.depth.gap with h|h|h <;> omega
    have e := four_counts f g h
    rw [eq a sg,eq d sh,eq (a.adjust d ind 1) (adjust_zero sg mix sh _),
      eq (a.adjust d ind (-1)) (adjust_zero sg mix sh _),
      show 2^m+2^m+2^m+2^m = 2^(m+2) by ring] at e
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow e)
  have := d.self_lower sh
  have := orthogonal p a d.toCentered sg mix
  omega

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
