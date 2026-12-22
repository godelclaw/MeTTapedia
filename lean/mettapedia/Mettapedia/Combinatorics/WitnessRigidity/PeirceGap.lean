import Mettapedia.Combinatorics.WitnessRigidity.PeirceImage

/-!
# A gap above the ternary minimum
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
  {P : V →ₗ[ZMod 3] V →ₗ[ZMod 3] V} {S : Submodule (ZMod 3) V} {x y e : V}

local instance : NeZero (2 : ZMod 3) := ⟨by decide⟩

theorem scale (m : ℕ) : 5 * 2^(m+3) ≤ 4 * (3^(m+2) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have i : 1 ≤ 3^(m+2) := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ 2 (m+3),pow_succ 3 (m+2)]
    omega

variable [Fintype V]

theorem Laws.lower (h : Laws P) (c : Closed P S) :
    2 ^ finrank (ZMod 3) S ≤ #((points S).image (value P)) := by
  simpa only [ZMod.card] using h.image c

theorem Laws.single (h : Laws P) (c : Closed P S) (w : Whole P S) :
    3 ^ finrank (ZMod 3) S + 3 ≤ 3 * #((points S).image (value P)) ∨
      finrank (ZMod 3) S = 0 := by
  rcases h.alternative c w with i|⟨a,j,k⟩
  · rw [card_image_iff.mpr (fun _ x _ y => i (mem_points.mp x) (mem_points.mp y)),
        size,ZMod.card]
    by_cases q : finrank (ZMod 3) S = 0
    · exact Or.inr q
    have r := Nat.pow_le_pow_right (show 0 < 3 by decide)
      (show 1 ≤ finrank (ZMod 3) S by omega)
    left
    omega
  have t := h.local_count c w j k
  simp only [size,ZMod.card] at t
  left
  omega

theorem Laws.large (h : Laws P) (c : Closed P S) (w : Whole P S)
    (b : 3 ≤ finrank (ZMod 3) S) :
    5 * 2 ^ finrank (ZMod 3) S ≤ 4 * #((points S).image (value P)) := by
  rcases h.single c w with i|i
  · obtain ⟨m,j⟩ := Nat.exists_eq_add_of_le b
    rw [add_comm] at j
    rw [j,pow_succ 3 (m+2)] at i
    rw [j]
    have t := scale m
    omega
  omega

theorem Laws.gap (h : Laws P) (c : Closed P S) :
    #((points S).image (value P)) = 2 ^ finrank (ZMod 3) S ∨
    5 * 2 ^ finrank (ZMod 3) S ≤ 4 * #((points S).image (value P)) := by
  induction S using (measure (fun T : Submodule (ZMod 3) V => finrank (ZMod 3) T)).wf.induction with
  | h S ih =>
    by_cases w : Whole P S
    · by_cases b : 3 ≤ finrank (ZMod 3) S
      · exact Or.inr (h.large c w b)
      have p := Nat.pow_le_pow_right (show 0 < 2 by decide)
        (show finrank (ZMod 3) S ≤ 2 by omega)
      have a := h.lower c
      omega
    obtain ⟨A,B,e,d⟩ := h.decompose c w
    rw [d.image h,d.dimension,pow_add]
    rcases ih A (Submodule.finrank_lt_finrank_of_lt d.left) d.first with a|a
    · rcases ih B (Submodule.finrank_lt_finrank_of_lt d.right) d.second with b|b
      · exact Or.inl (by rw [a,b])
      right
      rw [a]
      nlinarith only [Nat.mul_le_mul_left (2 ^ finrank (ZMod 3) A) b]
    right
    nlinarith only [Nat.mul_le_mul a (h.lower d.second)]

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
