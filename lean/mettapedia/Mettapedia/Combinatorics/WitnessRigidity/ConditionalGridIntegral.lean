import Mettapedia.Combinatorics.WitnessRigidity.ConditionalGridRows

/-!
# A finite integer certificate for the entire threshold spectrum
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
open Finset JointTest ThreePoint
open scoped Classical

variable {X : Type*} [Lattice X]
variable {f g : X → ℝ} {x y : X}

noncomputable section

/-- Labels 1, -1 and 0 code the event inside the condition, its
relative complement and the exterior. Only the sign is used. -/
def z (w : X → ℤ) (x : X) : ℤ := if w x = 0 then 0 else 1

def e (w : X → ℤ) (x : X) : ℤ := if 0 < w x then 1 else 0

def raw (w : X → ℤ) (x : X) : ℤ := 2 * e w x - z w x

def diff (w : X → ℤ) (x y : X) := w (x ⊓ y) + w (x ⊔ y) - (w x + w y)

abbrev Has (w : X → ℤ) (s : ℤ) :=
  ∃ x y, diff (z w) x y = 2*s ∧ diff (e w) x y = s

abbrev Good (w : X → ℤ) :=
  ∀ x y, 0 < diff (raw w) x y →
    (0 < raw w x + raw w y ∧
      ∀ a, ((x ⊓ y ≤ a ∨ a ≤ x ⊓ y) ∧ (x ⊔ y ≤ a ∨ a ≤ x ⊔ y)) → 0 ≤ raw w a) ∨
    (raw w x + raw w y < 0 ∧
      ∀ a, ((x ⊓ y ≤ a ∨ a ≤ x ⊓ y) ∧ (x ⊔ y ≤ a ∨ a ≤ x ⊔ y)) → raw w a ≤ 0)

def yes (w : X → ℤ) (x : X) := 0 < w x
def active (w : X → ℤ) (x : X) := w x ≠ 0

variable (w : X → ℤ)

omit [Lattice X] in
theorem indicator (x : X) :
    bit (fun a => yes w a ∧ active w a) x = (e w x : ℝ) ∧
      bit (active w) x = (z w x : ℝ) := by
  rcases lt_trichotomy (w x) 0 with h|h|h
  · simp [bit,yes,active,e,z,h.not_gt,h.ne]
  · simp [bit,yes,active,e,z,h]
  · simp [bit,yes,active,e,z,h,h.ne']

theorem switch_iff (s : ℤ) :
    Switch (yes w) (active w) s ↔ Has w s := by
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  simp only [change,(indicator w _).1,(indicator w _).2,diff]
  norm_cast

omit [Lattice X] in
theorem center (x : X) :
    cost (yes w) (active w) (1/2) x = (raw w x : ℝ)/2 := by
  simp only [cost,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    (indicator w _).1,(indicator w _).2,raw,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

theorem good_iff : Test (cost (yes w) (active w) (1/2)) ↔ Good w := by
  rw [finite_test]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  have hr : Rises (cost (yes w) (active w) (1/2)) x y ↔ 0 < diff (raw w) x y := by
    simp only [Rises,center,diff,sub_pos,← add_div,div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
    norm_cast
  rw [hr]
  simp only [Above,Below,Aligned,center,← add_div,
    div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2),
    le_div_iff₀ (by norm_num : (0:ℝ)<2),div_lt_iff₀ (by norm_num : (0:ℝ)<2),
    div_le_iff₀ (by norm_num : (0:ℝ)<2),zero_mul]
  norm_cast

theorem integer_test {a : ℝ} (ha : Interior a) :
    Test (cost (yes w) (active w) a) ↔ Good w ∧
      (Has w 1 → 1 ≤ 2*a) ∧ (Has w (-1) → 2*a ≤ 1) := by
  rw [spectrum ha,good_iff,← switch_iff,← switch_iff,Int.cast_one,Int.cast_neg,Int.cast_one]

end

end Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
