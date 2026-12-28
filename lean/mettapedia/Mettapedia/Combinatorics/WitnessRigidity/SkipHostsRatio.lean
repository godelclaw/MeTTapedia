import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsLocal
import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsChoose

/-!
# A geometric estimate uniform in the size of the host
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


def base : ℕ := 128 * 2^100

def dilation : ℕ := base^20000 * 2

theorem base_pos : 0 < base := by unfold base; positivity

theorem dilation_ge : 2 ≤ dilation := by
  have hh : 1 ≤ base^20000 := Nat.one_le_of_lt (pow_pos base_pos _)
  unfold dilation
  exact le_trans (by decide : 2 ≤ 1 * 2) (Nat.mul_le_mul_right _ hh)

theorem ratio {m s : ℕ} (hh : dilation*s ≤ m) :
    base^s * (2*s)^excess s ≤ m^excess s := by
  have he : s ≤ 20000 * excess s := by unfold excess; omega
  calc
    _ ≤ base^(20000 * excess s) * (2*s)^excess s :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right base_pos he)
    _ = (dilation*s)^excess s := by rw [pow_mul,← mul_pow,← Nat.mul_assoc]; rfl
    _ ≤ _ := Nat.pow_le_pow_left hh _

theorem size_estimate {m s : ℕ} (hh : dilation*s ≤ m) :
    8^s * ((m+m).choose s * (2^(100*s) * (2*s)^cutoff s)) ≤ m^cutoff s := by
  calc
    _ = ((m+m).choose s * s^s) * (8^s * (2^(100*s) * 2^s)) * (2*s)^excess s := by
      rw [cutoff,pow_add,mul_pow]; ring
    _ ≤ (8*m)^s * (8^s * (2^(100*s) * 2^s)) * (2*s)^excess s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (choose_le _ _))
    _ = m^s * (base^s * (2*s)^excess s) := by
      rw [pow_mul,← mul_pow,← mul_pow,← mul_pow]
      have he : 8*m*(8*(2^100*2)) = m*base := by unfold base; ring
      rw [he,mul_pow,mul_assoc]
    _ ≤ m^s * m^excess s := Nat.mul_le_mul_left _ (ratio hh)
    _ = _ := by rw [cutoff,pow_add]

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
