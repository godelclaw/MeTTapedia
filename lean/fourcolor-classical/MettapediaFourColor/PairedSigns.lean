import MettapediaFourColor.PairedOrientation
import MettapediaFourColor.SphericalTurns

/-!
# From a geometric pairing to Heawood signs

A chart consists of the three turns of a real face. The two charts
of a pair start at opposite darts of the same edge. Bijectivity checks
that each physical corner is used exactly once. No quotas are part of
this geometry. A separate cut condition decides whether the prescribed
quotas and the signs of the unpaired faces are compatible.
-/
namespace FourColor.PairedSigns

open Mettapedia.GraphTheory.FourColor
open SphericalTurns EulerianSphere PairedOrientation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (base : I → R.D) (solo : J → R.D)

def corner (d : R.D) : Fin 3 → R.D
  | 0 => d
  | 1 => R.phi d
  | 2 => R.phi (R.phi d)

def start : I ⊕ I ⊕ J → R.D
  | .inl i => base i
  | .inr (.inl i) => R.alpha (base i)
  | .inr (.inr j) => solo j

def place (a : (I ⊕ I ⊕ J) × Fin 3) : R.D := corner R (start R base solo a.1) a.2

def tip (d : R.D) := R.vertOf (R.phi (R.phi d))

def point (v w : V) : ℕ := if w = v then 1 else 0

def ends (d : R.D) (v : V) := point v (R.vertOf d) + point v (R.vertOf (R.alpha d))

def hits (d : R.D) (v : V) := ends R d v + point v (tip R d)

variable [Fintype I] [Fintype J] (neg : J → Bool)

/-- One minus at both base vertices, plus all negative singletons. -/
def fixed (v : V) : ℕ :=
  (∑ i, ends R (base i) v) + ∑ j, if neg j then hits R (solo j) v else 0

def first (i : I) := tip R (base i)

def second (i : I) := tip R (R.alpha (base i))

def minus (head : I → V) : I ⊕ I ⊕ J → Bool
  | .inl i => decide (head i = first R base i)
  | .inr (.inl i) => !decide (head i = first R base i)
  | .inr (.inr j) => neg j

private theorem face_count (d : R.D) (v : V) :
    ∑ j, point v (R.vertOf (corner R d j)) = hits R d v := by
  have eq : R.vertOf (R.phi d) = R.vertOf (R.alpha d) := R.vert_rho _
  rw [Fin.sum_univ_three]
  change point v (R.vertOf d) + point v (R.vertOf (R.phi d)) +
    point v (tip R d) = _
  rw [eq]
  rfl

variable (head : I → V)

omit [Fintype I] [Fintype J] in
private theorem pair_count (i : I) (v : V)
    (choose : head i = first R base i ∨ head i = second R base i) :
    (if minus R base neg head (.inl i) then hits R (base i) v else 0) +
    (if minus R base neg head (.inr (.inl i)) then hits R (R.alpha (base i)) v else 0) =
    ends R (base i) v + point v (head i) := by
  by_cases hit : head i = first R base i
  · simp [minus,hit,hits,first]
  · have other := choose.resolve_left hit
    simp only [minus, decide_eq_false hit, Bool.false_eq_true, ite_false, Bool.not_false,
      ite_true, zero_add]
    rw [other]
    simp only [hits,ends,R.alpha_involutive,second,add_comm (point v (R.vertOf (R.alpha _)))]

private theorem count (v : V)
    (choose : ∀ i, head i = first R base i ∨ head i = second R base i) :
    (∑ z, if minus R base neg head z then hits R (start R base solo z) v else 0) =
      fixed R base solo neg v + load head v := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc,← Finset.sum_add_distrib]
  simp only [start]
  simp_rw [pair_count R base neg head _ v (choose _)]
  rw [Finset.sum_add_distrib, add_right_comm]
  simp [fixed, minus, load, point, Finset.sum_boole, add_comm]

variable (partition : Function.Bijective (place R base solo))

def flag (d : R.D) : Bool :=
  minus R base neg head ((Equiv.ofBijective _ partition).symm d).1

omit [Fintype I] [Fintype J] in
theorem at_place (z : I ⊕ I ⊕ J) (i : Fin 3) :
    flag R base solo neg head partition (place R base solo (z,i)) =
      minus R base neg head z := by
  let e := Equiv.ofBijective _ partition
  change minus R base neg head (e.symm (e (z,i))).1 = _
  rw [e.symm_apply_apply]

private theorem negatives (v : V)
    (choose : ∀ i, head i = first R base i ∨ head i = second R base i) :
    (∑ d ∈ R.dartsAt v, if flag R base solo neg head partition d then 1 else 0 : ℕ) =
      fixed R base solo neg v + load head v := by
  rw [← count R base solo neg head v choose, RotationSystem.dartsAt, Finset.sum_filter,
    ← Equiv.sum_comp (Equiv.ofBijective _ partition), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.ofBijective_apply, at_place]
  cases h : minus R base neg head z
  · simp
  · simpa only [Bool.true_eq,ite_true,point,place] using
      face_count R (start R base solo z) v

/-- Each slot is visited once, even when both tips of a pair coincide. -/
theorem supply (geo : Geometry R) (k : V → ℕ)
    (balance : ∀ v, (degree R v : K) - 2 * k v = 0)
    (enough : ∀ v, fixed R base solo neg v ≤ k v)
    (cuts : Feasible (first R base) (second R base) (fun v => k v - fixed R base solo neg v)) :
    ∃ choice : I → V, (∀ i, choice i = first R base i ∨ choice i = second R base i) ∧
      (∀ v, (∑ d ∈ R.dartsAt v, if flag R base solo neg choice partition d then 1 else 0 : ℕ) =
        k v) ∧
      Signing R (fun d => if flag R base solo neg choice partition d then -1 else 1) := by
  obtain ⟨pick,valid,amount⟩ :=
    (quota _ _ _ _).mpr ⟨enough,cuts⟩
  let m := flag R base solo neg pick partition
  have exactCount (v : V) := (negatives R base solo neg pick partition v valid).trans (amount v)
  refine ⟨pick,valid,exactCount,?_,?_,?_⟩
  · intro d
    split <;> decide +kernel
  · intro d
    obtain ⟨⟨z,i⟩,rfl⟩ := partition.2 d
    have next : R.phi (place R base solo (z,i)) = place R base solo (z,i+1) := by
      fin_cases i <;> first | rfl | exact EulerianDartGeometry.triangular R geo _
    rw [next,at_place,at_place]
  · intro v
    have cast : (∑ d ∈ R.dartsAt v, ((if m d then 1 else 0 : ℕ) : K)) = k v := by
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast (exactCount v)
    have one (d : R.D) : (if m d then -1 else 1 : K) =
        1 - 2 * ((if m d then 1 else 0 : ℕ) : K) := by
      cases h : m d <;> simp
      ring
    change (∑ d ∈ R.dartsAt v, if m d then -1 else 1 : K) = 0
    simp_rw [one]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, cast, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact balance v

end
end FourColor.PairedSigns
