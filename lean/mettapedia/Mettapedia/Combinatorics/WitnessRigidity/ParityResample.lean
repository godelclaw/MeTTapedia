import Mettapedia.Combinatorics.WitnessRigidity.ParitySelection

/-!
# Resampling columns inside a subspace

A parity-preserving change supported on these columns preserves
the quotient of the sum. Each such change is a permutation of the
sample space, even with no columns retained in some blocks.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V X Y B J : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [Fintype X] [Fintype Y] [Nonempty Y] [Fintype B] [Fintype J]

theorem resample (E Q : X → Prop) (φ : Y → X → X) (c : ℝ)
    (inv : ∀ y, Function.Involutive (φ y))
    (sub : ∀ y x, E (φ y x) → Q x) (small : ∀ x, Q x → (𝔼 y, hit (E (φ y x))) ≤ c) :
    (𝔼 x, hit (E x)) ≤ c * 𝔼 x, hit (Q x) := by
  have eq (y : Y) : (𝔼 x, hit (E (φ y x))) = 𝔼 x, hit (E x) :=
    Fintype.expect_equiv ⟨φ y,φ y,inv y,inv y⟩ _ _ fun _ => rfl
  calc
    _ = 𝔼 y, 𝔼 x, hit (E (φ y x)) := by simp_rw [eq,Fintype.expect_const]
    _ ≤ _ := by
      rw [expect_comm,mul_expect]
      refine expect_le_expect fun x _ => ?_
      by_cases h : Q x
      · rw [hit_true h,mul_one]; exact small x h
      rw [hit_false h,mul_zero]
      exact expect_le univ_nonempty fun y _ => (hit_false (mt (sub y x) h)).le

def shift (y x : Masks J) : Masks J :=
  ⟨fun j => x.val j ^^ y.val j,by simp only [spin_xor,prod_mul_distrib,x.property,y.property,mul_one]⟩

theorem shift_twice (y : Masks J) : Function.Involutive (shift y) := by
  intro x
  apply Subtype.ext
  funext j
  simp [shift]

variable [DecidableEq J]

def extendMask (T : Finset J) (y : Masks T) : Masks J :=
  ⟨fun j => if h : j ∈ T then y.val ⟨j,h⟩ else false,by
    rw [← prod_subset (subset_univ T),← prod_attach]
    · refine Eq.trans ?_ y.property
      refine prod_congr rfl fun j _ => ?_
      simp [j.property]
    intro j _ hj
    simp [hj,spin]⟩

variable (a : B → J → V) (U : Submodule F V)

noncomputable def reshift (y : ∀ b, Masks (inside a U b)) (x : B → Masks J) (b : B) :=
  shift (extendMask (inside a U b) (y b)) (x b)

omit [Module.Finite F V] [Fintype B] in
theorem reshift_twice (y : ∀ b, Masks (inside a U b)) : Function.Involutive (reshift a U y) :=
  fun x => funext fun b => shift_twice _ (x b)

omit [Module.Finite F V] in
theorem difference (x : B → Masks J) (y : ∀ b, Masks (inside a U b)) :
    randomSum a (reshift a U y x) - randomSum a x =
      U.subtype (randomSum (retained a U x) y - ∑ b, ∑ j, retained a U x b j) := by
  unfold randomSum
  rw [map_sub,map_sum,map_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [map_sum,map_sum,← sum_sub_distrib,← sum_sub_distrib]
  rw [← sum_subset (subset_univ (inside a U b)),← sum_attach]
  · refine sum_congr rfl fun j _ => ?_
    simp only [reshift,shift,extendMask,dite_eq_left j.property,spin_xor,retained,map_smul,
      Submodule.subtype_apply,smul_smul]
    rw [mul_comm]
  intro j _ hj
  simp [reshift,shift,extendMask,hj]

variable [DecidableEq B]

theorem reshift_bound {t : ℕ} (ht : 0 < t) (best : ∀ W : Submodule F V,
    score a W + t * finrank F U ≤ score a U + t * finrank F W) (z : V) :
    (𝔼 x, hit (randomSum a x = z)) ≤ decayRate t^finrank F U *
      𝔼 x, hit (U.mkQ (randomSum a x) = U.mkQ z) := by
  refine resample _ _ (reshift a U) _ (reshift_twice a U) ?_ ?_
  · intro y x eq
    rw [← eq,eq_comm]
    exact (Submodule.Quotient.eq U).mpr (by
      rw [difference]
      apply fun v : U => (show U.subtype v ∈ U from v.property))
  intro x h
  let v : U := ⟨z - randomSum a x,(Submodule.Quotient.eq U).mp h.symm⟩
  let w := ∑ b, ∑ j, retained a U x b j
  refine le_trans ?_ (capacity_bound ht (retained_capacity U x best) (v+w))
  refine expect_le_expect fun y _ => ?_
  by_cases eq : randomSum a (reshift a U y x) = z
  · have yes : randomSum (retained a U x) y = v+w := by
      apply sub_eq_iff_eq_add.mp
      apply U.subtype_injective
      unfold w
      rw [← difference,eq]
      rfl
    rw [hit_true yes,hit_true eq]
  rw [hit_false eq]
  exact hit_nonneg _

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
