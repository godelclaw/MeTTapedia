import Mettapedia.Combinatorics.WitnessRigidity.ServiceSequentialCost

/-!
# A signed lower certificate for every three-site column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


abbrev Kind := Fin 4

def kind (c : Bool) (x : Symbol) : Kind :=
  if c then (if x = 2 then 3 else 2) else (if x = 0 then 0 else 1)

def size : Kind → ℕ := ![3,12,6,15]
def first : Kind → ℕ := ![0,1,0,2]
def second : Kind → ℕ := ![0,1,1,0]

def feature (p c : Bool) (x : Symbol) : ℚ :=
  if p then second (kind c x) else first (kind c x)

theorem size_kind (c : Bool) (x : Symbol) : W c x = (size (kind c x) : ℚ) := by
  cases c <;> fin_cases x <;> rfl

theorem feature_mass (p c : Bool) : ∑ x, feature p c x = 2 := by
  rw [Fin.sum_univ_three]
  cases p <;> cases c
  · change (0 : ℚ) + 1 + 1 = 2
    norm_num
  · change (0 : ℚ) + 0 + 2 = 2
    norm_num
  · change (0 : ℚ) + 1 + 1 = 2
    norm_num
  · change (1 : ℚ) + 1 + 0 = 2
    norm_num

theorem finite_certificate : ∀ i j k : Kind,
    27 * (88 * (first i * first j * first k) +
      24 * (second i * first j * first k + first i * second j * first k +
        first i * first j * second k)) + 8 * 999 ≤
    8 * max (size i * size j * size k) 999 +
      27 * 12 * (second i * second j * first k + first i * second j * second k +
        second i * first j * second k) := by
  decide

def score (a b c d e f : ℚ) : ℚ :=
  (27 / 8) * (88*(a*b*c) + 24*(d*b*c + a*e*c + a*b*f) - 12*(d*e*c + a*e*f + d*b*f))

theorem cell_bound (a b c : Bool) (x y z : Symbol) :
    score (feature false a x) (feature false b y) (feature false c z)
      (feature true a x) (feature true b y) (feature true c z) ≤
      max (W a x * W b y * W c z - 999) 0 := by
  let i := kind a x
  let j := kind b y
  let k := kind c z
  have h : (27 : ℚ) * (88 * (first i * (first j : ℚ) * first k) +
      24 * (second i * (first j : ℚ) * first k + first i * (second j : ℚ) * first k +
        first i * (first j : ℚ) * second k)) + 8 * 999 ≤
    8 * max (size i * (size j : ℚ) * size k) 999 +
      27 * 12 * (second i * (second j : ℚ) * first k + first i * (second j : ℚ) * second k +
        second i * (first j : ℚ) * second k) := by exact_mod_cast finite_certificate i j k
  rw [size_kind,size_kind,size_kind]
  have he (u : ℚ) : max (u-999) 0 = max u 999 - 999 := by
    rcases le_total u 999 with hu|hu
    · rw [max_eq_right hu,max_eq_right (sub_nonpos.mpr hu),sub_self]
    rw [max_eq_left hu,max_eq_left (sub_nonneg.mpr hu)]
  rw [he]
  simp only [feature,score,Bool.false_eq_true,↓reduceIte]
  unfold i j k at h
  linarith only [h]

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
