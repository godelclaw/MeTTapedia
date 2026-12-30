import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadScale

/-!
# Normalizing the two contributions by the row density
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


def relation (c β a : ℝ) :=
  (1-a)*(1-2*a)^2*c + (1-3*a)^2*β^2

theorem Joint.normalized (h : Joint n m u d t p l) (hd : 0 < d)
    (hu : p*(m*u) ≤ d*n) (hz : p*shortBudget m d t p l ≤ n)
    (hp : 3 ≤ p) (hw : 0 < u) (hx : 0 < x)
    (he : x*u = n) (hb : 0 ≤ β) (hl : β*x ≤ l) :
    relation (m/x^2) β (1/p) ≤ (m/x^2)^2 := by
  have hh : ((p:ℝ)-1)*m*((p-2 : ℝ)*n)^2 + p*((l:ℝ)*((p-3:ℝ)*n))^2 ≤
      p*((p:ℝ)*(m*u))^2 := by
    have := h.scale hd hu hz
    have h' := Nat.cast_le (α := ℝ) |>.mpr this
    push_cast [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_sub (by omega : 2 ≤ p),
      Nat.cast_sub hp] at h'
    exact h'
  rw [← he] at hh
  have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
    (show 0 ≤ (p:ℝ)*(((p:ℝ)-3)*(x*u))^2 by positivity)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (p:ℝ)^3*x^4*u^2 by positivity)
  calc
    _ = ((p:ℝ)-1)*m*((p-2:ℝ)*(x*u))^2 + p*(β*x*((p-3:ℝ)*(x*u)))^2 := by
        unfold relation
        field_simp
    _ ≤ p*((p:ℝ)*(m*u))^2 := by linarith
    _ = _ := by field_simp

theorem row_trim (hx : 0 < x) (he : x*u = n) (hm : (m:ℝ)/x^2 ≤ C)
    (hd : (p:ℝ)*C*x ≤ d) : p*(m*u) ≤ d*n := by
  have hm' := (div_le_iff₀ (by positivity : 0 < x^2)).mp hm
  have he' : (p:ℝ)*(m*u) ≤ (d:ℝ)*n := by
    rw [← he]
    linarith [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ (p:ℝ)*u),
      mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ x*u)]
  exact_mod_cast he'

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
