import Mettapedia.Combinatorics.WitnessRigidity.Layout
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Pulling independent factors through a layout

A product of unary weights on all positions pulls back to one product
per source. This holds for every commutative monoid. Signed parity and
the likelihood of an assignment are two special cases.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x : Finset ι}
variable {C : Layout ι} {u v : F} {A : Type*} [CommMonoid A]

def mass (w : ι → F → A) (x : Finset ι) : A := ∏ i, w i (bit F i x)

/-- Unary factor of a source after merging all its occurrences. -/
def Layout.factor (C : Layout ι) (w : ι → F → A) (s : Source ι) (a : F) : A :=
  ∏ i ∈ C.block s, w i (flip (C i).invert a)

theorem Layout.regroup (C : Layout ι) (w : ι → A) :
    (∏ i, w i) =
    ((∏ i ∈ C.block (.inl none), w i) *
      ∏ j : ι, ∏ i ∈ C.block (.inl (some j)), w i) *
    ((∏ i ∈ C.block (.inr true), w i) * ∏ i ∈ C.block (.inr false), w i) := by
  rw [← prod_fiberwise univ (fun i => (C i).src) w,
    Fintype.prod_sum_type, Fintype.prod_option, Fintype.prod_bool]
  rfl

theorem Layout.pull (C : Layout ι) (w : ι → F → A) (y : Finset ι)
    (hu : u ≠ 2) (hv : v ≠ 2) :
    mass w (C.encode y u v) =
    (C.factor w (.inl none) 0 *
      ∏ j : ι, C.factor w (.inl (some j)) (bit F j y)) *
    (C.factor w (.inr true) v * C.factor w (.inr false) u) := by
  have he (s : Source ι) :
      (∏ i ∈ C.block s, w i (bit F i (C.encode y u v))) =
        C.factor w s (sourceValue s y u v) := by
    apply prod_congr rfl
    intro i hi
    rw [C.bit_encode y hu hv i, Wire.value, (mem_filter.mp hi).2]
  unfold mass
  rw [C.regroup]
  simp_rw [he]
  rfl

theorem Layout.Valid.pull (h : C.Valid Y) (w : ι → F → A) (y : Finset ι)
    (hu : u ≠ 2) (hv : v ≠ 2) :
    mass w (C.encode y u v) =
    (C.factor w (.inl none) 0 *
      ∏ j ∈ Y, C.factor w (.inl (some j)) (bit F j y)) *
    (C.factor w (.inr true) v * C.factor w (.inr false) u) := by
  rw [C.pull w y hu hv, prod_subset (subset_univ Y)]
  intro j _ hj
  apply prod_eq_one
  intro i hi
  exact (hj (h.inputs i j (mem_filter.mp hi).2)).elim

/-- Sign character on bits, extended arbitrarily to the third value. -/
def sign (u : F) : F := if u = 1 then -1 else 1

theorem sign_flip (b : Bool) (hu : u ≠ 2) :
    sign (flip b u) = sign (flip b 0) * sign u := by revert b u; decide

theorem mass_sign (x : Finset ι) : mass (fun _ => sign) x = (-1:F)^x.card := by
  have he (i : ι) : sign (bit F i x) = if i ∈ x then -1 else 1 := by
    by_cases h : i ∈ x <;> simp [bit,sign,h]
  unfold mass
  simp_rw [he]
  rw [prod_ite_mem univ x (fun _ => (-1:F)), univ_inter, prod_const]

def Layout.mult (C : Layout ι) (r : Source ι) : ℕ := (C.block r).card

def Layout.baseSign (C : Layout ι) : F := ∏ i, sign (flip (C i).invert 0)

def Layout.inputSign (C : Layout ι) (y : Finset ι) : F :=
  ∏ j ∈ y, (-1:F)^C.mult (.inl (some j))

theorem Layout.phase (C : Layout ι) (y : Finset ι) (hu : u ≠ 2) (hv : v ≠ 2) :
    (-1:F)^(C.encode y u v).card =
      C.baseSign * (C.inputSign y *
      (sign v ^ C.mult (.inr true) * sign u ^ C.mult (.inr false))) := by
  have eq (i : ι) :
      sign (bit F i (C.encode y u v)) = sign (flip (C i).invert 0) *
        sign (sourceValue (C i).src y u v) := by
    rw [C.bit_encode y hu hv, Wire.value]
    apply sign_flip
    cases (C i).src with
    | inl r => exact read_ok r y
    | inr b => cases b <;> assumption
  have grp (r : Source ι) : (∏ i ∈ C.block r, sign (sourceValue (C i).src y u v)) =
      sign (sourceValue r y u v) ^ C.mult r := by
    rw [mult, ← prod_const]
    apply prod_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  have inputs (i : ι) : sign (sourceValue (.inl (some i)) y u v) ^ C.mult (.inl (some i)) =
      if i ∈ y then (-1:F) ^ C.mult (.inl (some i)) else 1 := by
    by_cases h : i ∈ y <;> simp [sourceValue,read,bit,sign,h]
  rw [← mass_sign, mass]
  simp_rw [eq]
  rw [prod_mul_distrib,C.regroup (fun i => sign (sourceValue (C i).src y u v))]
  simp_rw [grp,inputs]
  rw [prod_ite_mem univ y (fun i => (-1:F)^C.mult (.inl (some i))), univ_inter,
    show sign (sourceValue (.inl none) y u v) = 1 by
      change sign 0 = 1; decide, one_pow, one_mul]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity
