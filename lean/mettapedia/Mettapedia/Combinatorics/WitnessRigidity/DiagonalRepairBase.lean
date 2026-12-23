import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairMaximal

/-!
# A pair of populations with exactly one shared layer
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
def step (n : ℕ) := ((denom n : ℝ) + 3)⁻¹

def extra (n : ℕ) (b : Bool) (x : World n) : ℝ :=
  if x.1 = 0 ∧ x.2.1 ≠ b then step n else 0

def source (n : ℕ) (b : Bool) := ramp n b (step n) + extra n b

def bottom (n : ℕ) (a : ℝ) (x : World n) := if x.1 = 0 then a else 0

def keep (n : ℕ) (b : Bool) (t : ℝ) := ramp n b t + bottom n (step n - t)

def amount (n : ℕ) (t : ℝ) := (denom n : ℝ)*t + 6*(step n-t)

theorem pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem total (n : ℕ) : ((denom n : ℝ)+3)*step n = 1 :=
  mul_inv_cancel₀ (by positivity)

theorem extra_sum (n : ℕ) (b : Bool) : ∑ x, extra n b x = 3 * step n := by
  cases b <;> simp [extra,Fintype.sum_prod_type]

theorem bottom_sum (n : ℕ) (a : ℝ) : ∑ x, bottom n a x = 6 * a := by
  rw [Fintype.sum_prod_type,sum_eq_single 0]
  · simp [bottom]
  · intro l _ hl
    simp [bottom,hl]
  · simp

theorem law (n : ℕ) (b : Bool) : Law (source n b) := by
  constructor
  · intro x
    have hh := pos n
    simp only [source,Pi.add_apply,extra,ramp]
    split_ifs <;> positivity
  simp only [source,Pi.add_apply,sum_add_distrib,ramp_sum,extra_sum]
  exact (add_mul _ _ _).symm.trans (total n)

theorem keep_sum (n : ℕ) (b : Bool) (a : ℝ) : ∑ x, keep n b a x = amount n a := by
  simp only [keep,Pi.add_apply,sum_add_distrib,ramp_sum,bottom_sum,amount]

theorem low_source (n : ℕ) (b c : Bool) (x : Fin 3) :
    source n b (0,c,x) = step n := by
  by_cases he : c = b <;> simp [source,ramp,extra,he]

theorem low_keep (n : ℕ) (b c : Bool) (x : Fin 3) (a : ℝ) :
    keep n b a (0,c,x) = if c = b then step n else step n - a := by
  by_cases he : c = b <;> simp [keep,ramp,bottom,he]

theorem top_source (b c : Bool) {l : Level n} (hl : l ≠ 0) (x : Fin 3) :
    source n b (l,c,x) = if c = b then 2^l.val * step n else 0 := by
  simp [source,ramp,extra,hl]

theorem top_keep (b c : Bool) {l : Level n} (hl : l ≠ 0) (x : Fin 3) (a : ℝ) :
    keep n b a (l,c,x) = if c = b then 2^l.val * a else 0 := by
  simp [keep,ramp,bottom,hl]

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
