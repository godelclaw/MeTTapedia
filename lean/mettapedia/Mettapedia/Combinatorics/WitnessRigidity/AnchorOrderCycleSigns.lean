import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderEdgeSigns

/-!
# The exact delay can coexist with agreement on every simple cycle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Completion

variable {H L : ℕ} {t δ : ℝ} {f : X → ℝ}

namespace Concordance

variable {u : ℤ}

open Arithmetic

theorem even_strong {m : ℕ} (hm : 2 ≤ m) (hh : 8*(2*m) ≤ H) :
    Strong (2*m) H (cutoff (2*m) H) := by
  apply strong (even_example hm (by omega)) (by omega) hh
  have he : 1 ≤ (2*m+1)^2/2 := by
    have := Nat.pow_le_pow_left (by omega : 2 ≤ 2*m+1) 2
    omega
  have h := Nat.le_mul_of_pos_left H he
  unfold cutoff
  omega

theorem odd_strong {m : ℕ} (hm : 2 ≤ m) (hh : 8*(2*m-1) ≤ H) :
    Strong (2*m-1) H (horizonOdd m H) := by
  have hl := long_enough hm (by omega : 2 ≤ H)
  exact strong (odd_example hm (by omega)) (by omega) hh (by omega)

theorem exact_delay (hn : 3 ≤ n) (hh : 8*n ≤ H) : ∃ L, Optimal n H L ∧ Strong n H L := by
  rcases Nat.even_or_odd n with ⟨m,he⟩|⟨m,he⟩
  · rw [show n = 2*m by omega] at hn hh ⊢
    exact ⟨_,even (by omega) (by omega),even_strong (by omega) hh⟩
  rw [show n = 2*(m+1)-1 by omega] at hn hh ⊢
  exact ⟨_,odd (by omega) (by omega),odd_strong (by omega) hh⟩

end Concordance

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
