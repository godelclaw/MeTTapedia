import Mettapedia.Combinatorics.WitnessRigidity.PeirceDual

/-!
# Necessity of the scalar and dual-number factors
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
  {P : V →ₗ[ZMod 3] V →ₗ[ZMod 3] V} {S : Submodule (ZMod 3) V} {x y e : V}

variable [Fintype V]
local instance : NeZero (2 : ZMod 3) := ⟨by decide⟩

theorem Laws.single_standard (h : Laws P) (c : Closed P S) (w : Whole P S)
    (u : #((points S).image (value P)) = 2 ^ finrank (ZMod 3) S) :
    Standard P S := by
  by_cases b : 3 ≤ finrank (ZMod 3) S
  · have t := h.large c w b
    rw [u] at t
    have r : 0 < 2 ^ finrank (ZMod 3) S := by positivity
    omega
  by_cases zero : finrank (ZMod 3) S = 0
  · exact .empty zero
  rcases h.alternative c w with i|⟨a,j,k⟩
  · rw [card_image_iff.mpr (fun _ x _ y => i (mem_points.mp x) (mem_points.mp y)),
        size,ZMod.card] at u
    rcases (show finrank (ZMod 3) S = 1 ∨ finrank (ZMod 3) S = 2 by omega) with z|z <;>
      rw [z] at u <;> norm_num at u
  by_cases l : finrank (ZMod 3) S = 1
  · exact .field l (j.line k l)
  have f : finrank (ZMod 3) S = 2 := by omega
  have t := (h.square_count c w j k).trans (Nat.mul_le_mul_left 2 (h.square_le j))
  rw [u,f] at t
  have r : #(bad P S) + #(good P S) = #(points S) :=
    card_filter_add_card_filter_not (s := points S) (Singular P S)
  rw [size,f,ZMod.card] at r
  have v : ¬bad P S ⊆ {0} := by
    intro i
    have d := card_le_card i
    rw [card_singleton] at d
    omega
  obtain ⟨x,p,q⟩ := not_subset.mp v
  obtain ⟨y,n⟩ := mem_filter.mp p
  have nz : x ≠ 0 := by simpa using q
  exact .dual f (h.dual c w j k (mem_points.mp y) nz n f) nz

theorem Laws.standard (h : Laws P) (c : Closed P S)
    (u : #((points S).image (value P)) = 2 ^ finrank (ZMod 3) S) :
    Standard P S := by
  induction S using (measure (fun T : Submodule (ZMod 3) V => finrank (ZMod 3) T)).wf.induction with
  | h S ih =>
    by_cases w : Whole P S
    · exact h.single_standard c w u
    obtain ⟨A,B,e,d⟩ := h.decompose c w
    rw [d.image h,d.dimension,pow_add] at u
    have l := h.lower d.first
    have r := h.lower d.second
    have a : #((points A).image (value P)) = 2 ^ finrank (ZMod 3) A := by
      by_contra v
      have m := Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_ne l (Ne.symm v)) r
        (by have q : 0 < 2 ^ finrank (ZMod 3) B := by positivity
            omega)
      exact m.ne u.symm
    rw [a] at u
    have b := Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ finrank (ZMod 3) A by positivity) u
    exact .split d (ih _ (Submodule.finrank_lt_finrank_of_lt d.left) d.first a)
      (ih _ (Submodule.finrank_lt_finrank_of_lt d.right) d.second b)

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
