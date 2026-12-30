import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadError

/-!
# Finite thresholds sufficient for the normalized inequality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


def Necessary (n m u : ℕ) :=
  ∀ t p d l : ℕ, m < 2^t → 0 < p → 0 < d → Joint n m u d t p l

theorem sufficient (hn : 0 < n) (hw : 0 < u) (he : x*u = n)
    (hc : 0 < C) (hc' : C < x) (hx : 1 < x) (hh : 1 ≤ log x)
    (hm : (m:ℝ)/x^2 ≤ C) (hb : 0 ≤ β) (hp : 3 ≤ p)
    (hs : normalizedCost p C β x ≤ log n/(x*log x)) (ad : Necessary n m u) :
    relation (m/x^2) β (1/p) ≤ (m/x^2)^2 := by
  let d := ⌈(p:ℝ)*C*x⌉₊
  let l := ⌈β*x⌉₊
  have hp' : 0 < p := by omega
  have hx' : 0 < x := by linarith
  have hx'' := log_pos hx
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have he' := (div_le_iff₀ (by positivity : 0 < x^2)).mp hm
  have hd' : (d:ℝ) ≤ (p*C+1)*x := by
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (p:ℝ)*C*x)).le.trans (by linarith)
  have hl : (l:ℝ) ≤ β*x+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ β*x)).le
  have hz : p*shortBudget m d (rounds x) p l ≤ n := by
    apply cheap hx.le hn hp' he' hd' hl
    have hh' := (le_div_iff₀ (by positivity : 0 < x*log x)).mp hs
    rw [cost_mul p C β hx] at hh'
    exact le_trans (add_le_add (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (log_rate hp' hh) (by positivity))) (le_refl _)) hh'
  exact (ad _ _ d l (rounds_enough hx hc' he') hp' hd).normalized hd
    (row_trim hx' he hm (Nat.le_ceil _)) hz hp hw hx' he hb (Nat.le_ceil _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
