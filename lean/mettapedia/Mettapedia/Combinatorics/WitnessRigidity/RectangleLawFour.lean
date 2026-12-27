import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawExact

/-!
# A simultaneous coupling from four separate scalar optimizations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C : Type*} {u : X → C} {v : Y → C} {e : X × Y → Prop}
variable {r s l k m : ℝ} {a : X → ℝ} {b : Y → ℝ}

def Scalar (p : X → ℝ) (q : Y → ℝ) (u : X → C) (v : Y → C) (e : X × Y → Prop)
    (r s l k : ℝ) :=
  ∃ π, Joint p q π ∧ l * mean π (bit (outside u v)) + k * mean π (bit (inside u v e))
    ≤ l*r + k*s

theorem Fits.scalar (h : Fits p q u v e r s) (hl : 0 ≤ l) (hk : 0 ≤ k) :
    Scalar p q u v e r s l k := by
  obtain ⟨π,hπ,hr,hs⟩ := h
  exact ⟨π,hπ,add_le_add (mul_le_mul_of_nonneg_left hr hl) (mul_le_mul_of_nonneg_left hs hk)⟩

theorem four (hp : Law p) (hq : Law q) :
    Fits p q u v e r s ↔
      Scalar p q u v e r s 1 0 ∧ Scalar p q u v e r s 0 1 ∧
      Scalar p q u v e r s 1 1 ∧ Scalar p q u v e r s 1 2 := by
  constructor
  · intro h
    exact ⟨h.scalar zero_le_one le_rfl,h.scalar le_rfl zero_le_one,
      h.scalar zero_le_one zero_le_one,h.scalar zero_le_one zero_le_two⟩
  rintro ⟨⟨_,h₀,h₁⟩,⟨_,h₂,h₃⟩,⟨_,h₄,h₅⟩,⟨_,h₆,h₇⟩⟩
  apply (fits_iff hp hq).mpr
  refine ⟨cuts_of_joint h₀ (by simpa using h₁),cuts_of_joint h₂ (by simpa using h₃),
    cuts_of_joint h₄ ?_,?_⟩
  · have hh : bit (either u v e) = bit (outside u v) + bit (inside u v e) := by
      funext z
      by_cases he : u z.1 = v z.2 <;> simp [bit,either,inside,outside,he]
    rw [hh,mean_add]
    simpa using h₅
  · intro c A B he
    have hh := (sector_price (u := u) (v := v) he c).weak h₆
    rw [mean_fill hp,mean_fill hq,mean_scale,mean_scale] at hh
    linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
