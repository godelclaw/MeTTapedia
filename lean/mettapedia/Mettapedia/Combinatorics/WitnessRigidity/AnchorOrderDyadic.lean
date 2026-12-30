import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderWindow

/-!
# A finite upper bound in terms of the bit length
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

theorem dyadic_bound (ht : 2 ≤ t) (hH : 2 ≤ H) (ha : 2*t ≤ 2^D) (hb : H ≤ 2^D)
    (hm : 0 < m) (hs : 8*m*(D+1) ≤ 2^m) :
    defect t H ≤ width (16*m) * 2^m := by
  apply rectangle ht hH ha hb (m := m) (by omega) le_rfl (by positivity)
  have he := enough (by positivity : 0 < 2^m) (le_refl _)
  linarith [show 1 ≤ m from hm,show 0 < 2^m by positivity]

theorem size (ht : 2 ≤ t) (hH : 2 ≤ H) (ha : 2*t*H ≤ 2^D) (hm : 0 < m)
    (hs : 8*m*(D+1) ≤ 2^m) :
    defect t H ≤ width (16*m) * 2^m :=
  dyadic_bound ht hH ((Nat.le_mul_of_pos_right _ (by omega : 0 < H)).trans ha)
    ((Nat.le_mul_of_pos_left H (by omega : 0 < 2*t)).trans ha) hm hs

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
