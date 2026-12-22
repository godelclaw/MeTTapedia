import Mathlib.Data.Fin.VecNotation
import MettapediaFourColor.LocalLadderRow

/-! # A six-letter colouring independent of the starting state

From north to south, read vertical edge colours as 012210, then
221122 and 112211 alternately, ending in 021120. Each repeated
pair can be inserted as often as needed. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

abbrev Digit := Fin 6
def at6 (i : ℕ) : Digit := ⟨i%6,by omega⟩
def caps (b : Bool) : Digit → T :=
  if b then ![0,2,1,1,2,0] else ![0,1,2,2,1,0]
def inside (b : Bool) : Digit → T :=
  if b then ![1,1,2,2,1,1] else ![2,2,1,1,2,2]

theorem at6_add (i : ℕ) : at6 (i+1) = at6 i + 1 := by
  apply Fin.ext
  simp only [at6,Fin.val_add,Fin.val_one]
  omega

theorem at6_next (j : I k) : at6 (next j).val = at6 j.val + 1 := by
  rw [← at6_add]
  apply Fin.ext
  simp only [at6,next,m]
  split <;> omega

theorem at6_prev (j : I k) : at6 (prev j).val = at6 j.val - 1 := by
  simpa only [next_prev] using (eq_sub_iff_add_eq.mpr (at6_next (prev j)).symm)

theorem at6_col (b q : Bool) (i : J k) :
    at6 (col b q i).val = if b = q then at6 i.val else 5 - at6 i.val := by
  have v : i.val < 6*k+24 := i.isLt
  apply Fin.ext
  cases b <;> cases q <;>
    simp only [at6,col,localAt,swap,ray,m,Fin.sub_def,Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, Fin.isValue] <;>
    first | omega | split_ifs <;> omega

theorem caps_flip (b q : Bool) (i : J k) :
    caps b (at6 (col b q i).val) = caps b (at6 i.val) := by
  rw [at6_col]
  split
  · rfl
  exact (show ∀ b u, caps b (5-u) = caps b u by decide +kernel) b _

def tint (k : ℕ) (i : ℕ) (z : Digit) : T :=
  if i = 0 then caps false z else if i = h k + 1 then caps true z
  else inside (decide (i%2 = 0)) z

def top (t : Row k) (j : I k) := tint k t (at6 j.val)
def bottom (t : Row k) (j : I k) := tint k (t.val+1) (at6 j.val)
def third (a b : T) := -(a + b)

theorem unique_third (x y : T) (e : x ≠ y) : third x y ≠ x ∧ third x y ≠ y :=
  (show ∀ x y, x ≠ y → third x y ≠ x ∧ third x y ≠ y by decide +kernel) x y e

def step6 (f g : Digit → T) (a : Bool) : Prop :=
  ∀ i : Digit, f i ≠ g i ∧ (decide (i.val%2 = 1) = a →
    third (f i) (g i) = third (f (i+1)) (g (i+1)))

theorem two (k : ℕ) (t : Row k) :
    step6 (tint k t) (tint k (t.val+1)) (decide (t.val%2 = 0)) := by
  have two : 2 ≤ h k := by unfold h; omega
  by_cases a : t.val = 0
  · rw [a]
    have e : tint k 0 = caps false := by ext; simp [tint]
    have u : tint k (0+1) = inside false := by
      funext i
      simp [tint,h]
    rw [e,u]
    exact (show ∀ i : Digit, caps false i ≠ inside false i ∧
      (decide (i.val%2 = 1) = true → third (caps false i) (inside false i) =
      third (caps false (i+1)) (inside false (i+1))) by decide +kernel)
  have e : t.val ≠ h k + 1 := by omega
  have tt : t.val+1 ≠ 0 := by omega
  by_cases b : t.val = h k
  · have u : t.val%2 = 0 := by rw [b]; unfold h; omega
    have top' : tint k t = inside true := by funext i; simp [tint,a,e,u,-Fin.val_eq_zero_iff]
    have bot' : tint k (t.val+1) = caps true := by funext i; simp [tint,b]
    rw [top',bot',u]
    exact (show ∀ i : Digit, inside true i ≠ caps true i ∧
      (decide (i.val%2 = 1) = true → third (inside true i) (caps true i) =
      third (inside true (i+1)) (caps true (i+1))) by decide +kernel)
  have z : t.val+1 ≠ h k + 1 := by omega
  have r : decide ((t.val+1)%2 = 0) = !decide (t.val%2 = 0) := by
    apply Bool.eq_iff_iff.mpr; simp; omega
  simp only [show tint k t = inside (decide (t.val%2 = 0)) by
    funext j; simp only [tint,ite_eq_right a,ite_eq_right e],
    show tint k (t.val+1) = inside (!decide (t.val%2 = 0)) by
      funext j; simp only [tint,ite_eq_right tt,ite_eq_right z,r]]
  exact (show ∀ b, step6 (inside b) (inside (!b)) b by unfold step6; decide +kernel) _

theorem distinct_ink (t : Row k) (j : I k) : top t j ≠ bottom t j := ((two k t) _).1

theorem rung_ink (t : Row k) (j : I k) : third (top t j) (bottom t j) =
    third (top t (mate t j)) (bottom t (mate t j)) := by
  have f (i : I k) (e : east t i) :
      third (top t i) (bottom t i) = third (top t (next i)) (bottom t (next i)) := by
    have eq : decide ((at6 i.val).val%2 = 1) = decide (t.val%2 = 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [at6,decide_eq_true_eq]
      unfold east at e
      omega
    simp only [top,bottom,at6_next]
    exact ((two k t) _).2 eq
  unfold mate
  split
  · exact f _ ‹_›
  simpa using (f (prev j) ((east_prev _ _).mpr ‹_›)).symm

end
end FourColor.Augment.Local.Ladder
