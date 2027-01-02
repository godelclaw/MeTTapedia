import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceColor

/-!
# The bill distinguishes repeated ones on each side and all repeated zeros
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
open Finset CrossMass CrossRead SkipLaw
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable [Fintype B]
variable [Fintype I]
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I}

def bill (r e : ℕ) : ℝ := 300 ^ r * 2 ^ e

def chargeAt (side : I → Bool) (t : Bool) (x : Bits I) (i : I) : ℝ :=
  (if x i = true ∧ side i = t then 300 else 1) * (if x i = false then 2 else 1)

omit [Fintype I] [Fintype B] in
theorem charges (side : I → Bool) (t : Bool) (x : Bits I) (S : Finset I) :
    bill (onSide side t x S) (off x S) = ∏ i ∈ S, chargeAt side t x i := by
  simp only [bill,onSide,off,← prod_const,prod_filter,chargeAt,prod_mul_distrib]

omit [Fintype B] in
theorem charge_point (h : Pins G (fixedSide G side t O z) z m) (hx : m x ≠ 0) (i : I) :
    1 ≤ chargeAt side t x i * matchProb (rate (fixedSide G side t O z) z) x i := by
  cases hi : x i
  · have hh := h.match_off hx hi
    simp [chargeAt,hi]
    linarith
  · by_cases hg : side i = t
    · have hh := h.match_on hx hi
      simp [chargeAt,hi,hg]
      linarith
    · have hh := h.match_fixed hx (show i ∈ fixedSide G side t O z by simp [fixedSide,hg])
      simp [chargeAt,hi,hg,hh]

omit [Fintype B] in
theorem charge_sum (h : Pins G (fixedSide G side t O z) z m) (hx : m x ≠ 0)
    (S : Finset I) :
    1 ≤ bill (onSide side t x S) (off x S) *
      ∏ i ∈ S, matchProb (rate (fixedSide G side t O z) z) x i := by
  rw [charges,← prod_mul_distrib]
  exact one_le_prod₀ (fun i _ => charge_point h hx i)

omit [Fintype I] in
theorem read_overlap (ha : Agrees z x U) (hu : U = outside d a c x) :
    ((view I).reads (recordOf (d a) U z x) ∩
      (view I).reads (recordOf (d c) U z x)) = shared d a c x := by
  rw [reads_id _ ha,reads_id _ ha,hu,shared]
  ext i
  simp
  tauto

theorem double_off (ha : Agrees z x U) (hu : U = outside d a c x) :
    (Overlaps (view I) (view I) (recordOf (d a) U z x)
      (recordOf (d c) U z x)).card ≤ zeros d a c x := by
  apply card_le_card
  intro i hi
  obtain ⟨_,⟨hl,hh⟩,hr,_⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨?_,((self_fits _ _ _ _ _ hl).trans hh)⟩
  rw [← read_overlap ha hu]
  exact mem_inter.mpr ⟨hl,hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
