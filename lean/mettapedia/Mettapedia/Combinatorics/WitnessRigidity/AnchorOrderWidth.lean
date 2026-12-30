import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderIntervals

/-!
# A short row interval that pays for all sieve rounding errors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

namespace Sieve

variable {S : Finset ℕ} {r p A B D W : ℕ}

def width (r : ℕ) := 2*r^3*2^r.primeCounting
def rows (r A : ℕ) := kept r.primesLE (A-width r) A

theorem width_pos (hr : 0 < r) : 0 < width r := by unfold width; positivity

theorem counts (hr : 0 < r) (ha : width r ≤ A) :
    0 < (rows r A).card ∧
    density r.primesLE * width r ≤ 2*((rows r A).card:ℝ) ∧
    error r.primesLE * (r:ℝ)^2 ≤ (rows r A).card := by
  let d := density r.primesLE
  let E := error r.primesLE
  have he : 0 < E := by unfold E error; positivity
  have hw : (width r:ℝ) = 2*r^3*E := by
    simp [width,E,error,Nat.primesLE_card_eq_primeCounting]
  have hl : 1 ≤ d*r := lower_density hr
  have hv : 2*E*r^2 ≤ d*width r := by
    rw [hw]
    linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ E*(r:ℝ)^2)]
  have hs : E ≤ E*r^2 := le_mul_of_one_le_right he.le
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ r from hr)))
  have hh : -(E-1) ≤ ((rows r A).card:ℝ)-d*width r := by
    have := (abs_le.mp (discrepancy (primes r) (Nat.sub_le A (width r)))).1
    rwa [Nat.cast_sub ha,sub_sub_cancel] at this
  change _ ∧ d * width r ≤ _ ∧ E * (r:ℝ)^2 ≤ _
  refine ⟨?_,by linarith,by linarith⟩
  exact_mod_cast (show (0:ℝ) < (rows r A).card by linarith)

theorem medium_count (ha : width r ≤ A) (hb : Y ≤ B) (hr : m+1 ≤ r) (hy : Y ≤ 2^m) :
    r*(rectangles (rows r A) B Y r).card ≤ 6*Y*(rows r A).card := by
  have hp : 0 < r := by omega
  obtain ⟨_,hd,he⟩ := counts hp ha
  have hh := rectangle_bound ha hb hp hy
  have hu : (m:ℝ)+1 ≤ r := by exact_mod_cast hr
  have h₀ : (0:ℝ) < r := by positivity
  have h₁ : ((rectangles (rows r A) B Y r).card:ℝ)*r ≤
      density r.primesLE * width r * (2*Y) + error r.primesLE * (2*Y) * (m+1)*r := by
    have := mul_le_mul_of_nonneg_right hh h₀.le
    rwa [add_mul, mul_assoc _ (1/(r:ℝ)),one_div, inv_mul_cancel₀ h₀.ne',mul_one] at this
  have hf : 0 ≤ error r.primesLE := by unfold error; positivity
  have : ((rectangles (rows r A) B Y r).card:ℝ)*r ≤ 6*Y*(rows r A).card := by
    linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg Y),
      mul_le_mul_of_nonneg_right he (Nat.cast_nonneg Y),
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ error r.primesLE*Y*r)]
  rw [mul_comm r]
  exact_mod_cast this

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
