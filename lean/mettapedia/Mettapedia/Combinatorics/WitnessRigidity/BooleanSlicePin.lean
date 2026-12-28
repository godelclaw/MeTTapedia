import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceExtraction

/-!
# One coordinate of Boolean interpolation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V]

def pin (i : V) (b : R) (j : V) : MvPolynomial V R := if j = i then C b else X j

def interpolate (i : V) : MvPolynomial V R →+ MvPolynomial V R where
  toFun p := (1-X i) * aeval (pin i 0) p + X i * aeval (pin i 1) p
  map_zero' := by simp
  map_add' p q := by rw [map_add,map_add,mul_add,mul_add,add_add_add_comm]

theorem Cost.pin (h : Cost f n) (i : V) (b : R) :
    Cost (aeval (BooleanSlice.pin i b) f) n := by
  apply h.assign
  intro j
  unfold BooleanSlice.pin
  split
  · exact .const _
  exact .var _

theorem Cost.interpolate (h : Cost f n) (i : V) :
    Cost (interpolate i f) (n+n+9) := by
  have x : Cost (X i : MvPolynomial V R) 1 := (Gate.var _).make
  have y : Cost (1-X i : MvPolynomial V R) 5 := by
    have hh := (Make.one _).add (((Gate.const (S := ∅) (-1 : R)).make).mul x)
    simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg,Cost] using hh
  exact ((Make.mul y (h.pin i 0)).add (Make.mul x (h.pin i 1))).more (by omega)

def power (t : Finset V) (d : V →₀ ℕ) (i : V) := if i ∈ t then 1 else d i

def term (t : Finset V) (d : V →₀ ℕ) (a : R) : MvPolynomial V R :=
  C a * ∏ i ∈ d.support, X i ^ power t d i

theorem power_pos {d : V →₀ ℕ} {i : V} (t : Finset V) (hi : i ∈ d.support) :
    power t d i ≠ 0 := by
  unfold power
  split
  · decide
  exact Finsupp.mem_support_iff.mp hi

theorem pin_term (i : V) (b : R) (t : Finset V) (d : V →₀ ℕ) (a : R) :
    aeval (pin i b) (term t d a) =
      C a * ∏ j ∈ d.support, pin i b j ^ power t d j := by
  simp only [term,map_mul,map_prod,map_pow,aeval_X,aeval_C]
  rfl

theorem step_term (i : V) (t : Finset V) (d : V →₀ ℕ) (a : R) :
    interpolate i (term t d a) = term (insert i t) d a := by
  change (1-X i) * aeval (pin i (0 : R)) (term t d a) + X i * aeval (pin i (1 : R)) (term t d a) = _
  rw [pin_term,pin_term,term]
  have hs (b : R) (j : V) (h : j ≠ i) :
      pin i b j ^ power t d j = X j ^ power (insert i t) d j := by
    simp [pin,power,h]
  by_cases hi : i ∈ d.support
  · have hz : (∏ j ∈ d.support, pin i (0 : R) j ^ power t d j) = 0 := by
      exact prod_eq_zero hi (by simp [pin,zero_pow (power_pos t hi)])
    rw [hz,mul_zero,mul_zero,zero_add,← mul_prod_erase _ _ hi,
      ← mul_prod_erase _ (fun j => (X j : MvPolynomial V R)^power (insert i t) d j) hi]
    have he := prod_congr (s₁ := d.support.erase i) rfl
      (fun j hj => hs 1 j (mem_erase.mp hj).1)
    rw [he,show pin i (1 : R) i = 1 by simp [pin],one_pow,one_mul,
      show power (insert i t) d i = 1 by simp [power],pow_one,mul_left_comm]
  have he (b : R) := prod_congr (s₁ := d.support) rfl
    (fun j hj => hs b j (by rintro rfl; contradiction))
  rw [he,he,← add_mul,sub_add_cancel,one_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
