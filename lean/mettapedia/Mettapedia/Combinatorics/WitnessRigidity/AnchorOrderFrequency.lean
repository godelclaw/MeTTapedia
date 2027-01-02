import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDivision

/-!
# Upper and lower bounds on the survivor density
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

def density (S : Finset ℕ) := ∏ p ∈ S, (1 - 1/(p:ℝ))
def error (S : Finset ℕ) := (2:ℝ)^S.card

theorem bounds (hs : Primes S) : 0 ≤ density S ∧ density S ≤ 1 := by
  have hh (p : ℕ) (hp : p ∈ S) : 0 ≤ 1 - 1/(p:ℝ) := by
    have hu : (1:ℝ) ≤ p := by exact_mod_cast (hs p hp).pos
    exact sub_nonneg.mpr (div_le_one_of_le₀ hu (Nat.cast_nonneg _))
  exact ⟨prod_nonneg hh,prod_le_one₀ hh (fun _ _ => sub_le_self _ (by positivity))⟩

theorem primes (r : ℕ) : Primes (Nat.primesLE r) := fun _ h => Nat.prime_of_mem_primesLE h

theorem lower_density (hr : 1 ≤ r) : 1 ≤ density (Nat.primesLE r)*r := by
  induction r, hr using Nat.le_induction with
  | base => simp [density]
  | succ r hr ih =>
    have hp : (0:ℝ) < r+1 := by positivity
    have hh := (bounds (primes r)).1
    by_cases h : (r+1).Prime
    · have he : Nat.primesLE (r+1) = insert (r+1) (Nat.primesLE r) := by
        ext p
        rw [mem_insert,Nat.mem_primesLE,Nat.mem_primesLE]
        grind
      have hn : r+1 ∉ Nat.primesLE r := by simp [Nat.mem_primesLE]
      rw [he,density,prod_insert hn,Nat.cast_succ]
      change 1 ≤ (1-1/((r:ℝ)+1))*density (Nat.primesLE r)*(r+1)
      have hl := div_mul_cancel₀ (1:ℝ) hp.ne'
      linarith [congrArg (fun z : ℝ => z*density (Nat.primesLE r)) hl]
    have he : Nat.primesLE (r+1) = Nat.primesLE r := by
      ext p
      rw [Nat.mem_primesLE,Nat.mem_primesLE]
      grind
    rw [he,Nat.cast_succ]
    linarith

theorem div_error (hp : 0 < p) (a : ℕ) :
    ((a/p:ℕ):ℝ) ≤ (a:ℝ)/p ∧ (a:ℝ)/p < ((a/p:ℕ):ℝ)+1 := by
  have hr : (0:ℝ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ hr,div_lt_iff₀ hr]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a p,
    by exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (a/p))⟩

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
