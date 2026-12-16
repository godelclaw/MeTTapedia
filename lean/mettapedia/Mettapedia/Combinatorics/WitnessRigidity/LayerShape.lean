import Mettapedia.Combinatorics.WitnessRigidity.LayerDigits

/-!
# A small grid for Boolean interpolation in positive characteristic

Split the counts in pairs of base-p digits. Each slot has a
capacity less than p and a weight equal to a power of p when
starting at unit weight. The resulting box has at most (n+1)²
points. Its rows and columns are indexed by the same box.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K : Type*} [Field K] {p b n w : ℕ}

inductive Grid where
  | slot (w a : ℕ)
  | pair (g h : Grid)
  deriving Repr

namespace Grid

def Index : Grid → Type
  | slot _ a => Fin (a+1)
  | pair g h => Index g × Index h

instance finite : (g : Grid) → Fintype (Index g)
  | slot _ a => inferInstanceAs (Fintype (Fin (a+1)))
  | pair g h => @instFintypeProd (Index g) (Index h) (finite g) (finite h)

def table (K : Type*) [Field K] : (g : Grid) → Table K (Index g)
  | slot w a => interval K w a
  | pair g h => (table K g) ×ᵂ (table K h)

def size (g : Grid) := Fintype.card g.Index

theorem size_slot (w a : ℕ) : (slot w a).size = a+1 := Fintype.card_fin _

theorem size_pair (g h : Grid) : (pair g h).size = g.size*h.size := Fintype.card_prod g.Index h.Index

def low (p w n : ℕ) :=
  pair (slot w (min n (p-1))) (slot w (n - (p-1)))

theorem low_spec (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (w : ℕ)
    (h : n < p-1+p) : Equivalent (cube K w n) ((low p w n).table K) := by
  have pos := hp.out.pos
  have a := regular_small K p (show min n (p-1) < p by omega)
  have b := regular_small K p (show n-(p-1) < p by omega)
  exact (split_eq K w (show n = min n (p-1) + (n-(p-1)) by omega)).trans
    ((a.cube_interval w).prod (b.cube_interval w))

theorem low_bound (p w n : ℕ) : (low p w n).size ≤ (n+1)^2 := by
  rw [low,size_pair,size_slot,size_slot,pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem low_digit (hp : 0 < p) (w r : ℕ) :
    (low p w (p-1+r)).size = p*(r+1) := by
  rw [low,size_pair,size_slot,size_slot,min_eq_right (by omega),Nat.sub_add_cancel hp,
    Nat.add_sub_cancel_left]

def high (p n : ℕ) := (n+1)/p - 1

theorem high_lt (hp : 1 < p) (h : p-1+p ≤ n) : high p n < n := by
  have := Nat.div_lt_self (show 0 < n+1 by omega) hp
  unfold high
  omega

def compress (p w n : ℕ) : Grid :=
  if _h : 1 < p ∧ p-1+p ≤ n then
    pair (low p w (p-1+(n+1)%p)) (compress p (w*p) (high p n))
  else low p w n
termination_by n
decreasing_by exact high_lt _h.1 _h.2

theorem decomposition (hp : 0 < p) (h : p-1+p ≤ n) :
    n = p-1 + (n+1)%p + p * high p n := by
  have ht : 1 ≤ (n+1)/p := (Nat.le_div_iff_mul_le hp).mpr (by rw [one_mul]; omega)
  have he := Nat.mod_add_div (n+1) p
  have hq : (n+1)/p = high p n + 1 := (Nat.sub_add_cancel ht).symm
  rw [hq,Nat.mul_succ] at he
  omega

theorem compress_spec (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (w n : ℕ) : Equivalent (cube K w n) ((compress p w n).table K) := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rw [compress]
    by_cases h : 1 < p ∧ p-1+p ≤ n
    · rw [dite_eq_left h]
      have u := carry_many K p w (high p n)
        (n := p-1+(n+1)%p) (fun _ => Nat.le_add_right _ _)
      rw [← decomposition hp.out.pos h.2] at u
      exact u.trans ((low_spec K p w (by have := Nat.mod_lt (n+1) hp.out.pos; omega)).prod
        (ih _ (high_lt h.1 h.2) (w*p)))
    · rw [dite_eq_right h]
      exact low_spec K p w (by have := hp.out.one_lt; omega)

theorem compress_bound (p w n : ℕ) : (compress p w n).size ≤ (n+1)^2 := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rw [compress]
    split
    · rename_i h
      have hp : 0 < p := by omega
      have r : (n+1)%p < p := Nat.mod_lt _ hp
      have u : p*(high p n+1) ≤ n+1 := by
        have := decomposition hp h.2
        rw [Nat.mul_succ]
        omega
      rw [size_pair,low_digit hp]
      calc
        _ ≤ p*p*(high p n+1)^2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ r) (ih _ (high_lt h.1 h.2) _)
        _ = (p*(high p n+1))^2 := by rw [mul_pow,sq p]
        _ ≤ _ := Nat.pow_le_pow_left u _
    · exact low_bound _ _ _

end Grid

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
