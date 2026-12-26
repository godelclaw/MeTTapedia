import Mettapedia.Combinatorics.WitnessRigidity.IntegralWidthExact
import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryExact

/-!
# A uniform width bound over arbitrary commutative rings

Descend from the rationals to the integers, then change coefficients.
The zero-variable convention is handled by two different states.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
open Finset Matrix PrefixRank Module
open scoped Classical nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

open MvPolynomial PowerElementary

variable {n k r w : ℕ}

theorem map_target {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (n k r : ℕ) :
    MvPolynomial.map f (target S n k r) = target T n k r := by
  simp [target,map_esymm,psum]

theorem reduce {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (h : Realizes (table (r+1) (target S n k r)) w) :
    Realizes (table (r+1) (target T n k r)) w := by
  rw [← map_target f,table_map]
  exact transport h f

theorem over_integers (hn : 0 < n) (hk : k ≤ n) (hr : 0 < r) (hw : 0 < w) :
    Realizes (table (r+1) (target ℤ n k r)) w ↔ width ℚ n k r ≤ w := by
  rw [← any_iff (box ℤ n k r),polynomial ℚ hn hw,map_target,exact_width ℚ hn hk hr hw]

theorem universal (S : Type*) [CommRing S] (hn : 0 < n) (hk : k ≤ n)
    (hr : 0 < r) (hw : 0 < w) (h : width ℚ n k r ≤ w) :
    Realizes (table (r+1) (target S n k r)) w :=
  reduce (Int.castRingHom S) ((over_integers hn hk hr hw).mpr h)

def upper (n k : ℕ) := 2 * (min k (n-k) + 1)

theorem width_le (n k r : ℕ) : width ℚ n k r ≤ upper n k := by
  unfold width upper peak tick
  split_ifs <;> omega

theorem all_rings (S : Type*) [CommRing S] (n k r : ℕ) (hk : k ≤ n) (hr : 1 ≤ r) :
    ∃ (M : Fin n → Fin (r+2) →
          Matrix (Fin (2 * (min k (n-k)+1))) (Fin (2 * (min k (n-k)+1))) S)
        (i j : Fin (2 * (min k (n-k)+1))), ∀ e : Fin n → Fin (r+2),
      (esymm (Fin n) S k * psum (Fin n) S r).coeff
        (Finsupp.equivFunOnFinite.symm (fun x => ((e x : Fin (r+2)) : ℕ))) =
      (List.ofFn (fun x => M x (e x))).prod i j := by
  change Realizes (table (r+1) (target S n k r)) (upper n k)
  cases n with
  | zero =>
    have : k = 0 := by omega
    subst k
    refine ⟨0,⟨0,by decide⟩,⟨1,by decide⟩,fun e => ?_⟩
    simp [table,target,psum,run]
  | succ n =>
    exact universal S (by omega) hk hr (by unfold upper; omega) (width_le _ _ _)

end Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
