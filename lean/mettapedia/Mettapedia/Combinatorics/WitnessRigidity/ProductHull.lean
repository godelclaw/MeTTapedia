import Mettapedia.Combinatorics.WitnessRigidity.LocalDifferences

/-!
# First vanishing equations on a product

On the product of the degree-d closures, every equation of
degree at most d + 1 valid on the product splits into a sum
of local equations of that degree. The converse is immediate.
The closure degree can be arbitrary.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {J K : Type*} [DecidableEq J] [Field K]
  {X : J → Type*} {V : ∀ j, Set (X j → K)} {P : ∀ j, X j → Prop}
  {f g : (∀ j, X j) → K} {d : ℕ} {a b : ∀ j, X j} {j : J}

open Function

def Hull {Y : Type*} (V : Set (Y → K)) (P : Y → Prop) (d : ℕ) (x : Y) :=
  ∀ f ∈ power V d, (∀ y, P y → f y = 0) → f x = 0

def All (P : ∀ j, X j → Prop) (a : ∀ j, X j) := ∀ j, P j (a j)

theorem hull_of_mem {Y : Type*} {V : Set (Y → K)} {P : Y → Prop} {x : Y} (h : P x) :
    Hull V P d x := fun _ _ z => z x h

theorem update_all (h : All P a) {x : X j} (q : P j x) : All P (update a j x) := by
  intro i
  by_cases e : i = j
  · subst i; simpa
  simpa [e] using h i

variable [Fintype J]

theorem extend_product (localDegree : ∀ j x, restrictAt f j x ∈ power (V j) d)
    (zero : ∀ x, All P x → f x = 0) (h : ∀ j, Hull (V j) (P j) d (a j)) : f a = 0 := by
  suffices v : ∀ (S : Finset J) (y : ∀ i, X i), (∀ j, j ∉ S → P j (y j)) →
      (∀ j ∈ S, Hull (V j) (P j) d (y j)) → f y = 0 from
    v univ a (by simp) (fun j _ => h j)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun y q _ => zero y (fun i => q i (notMem_empty _))
  | @insert j S hj ih =>
    intro y q r
    have e : restrictAt f j y (y j) = 0 := by
      apply r j (mem_insert_self ..) _ (localDegree j y)
      intro u g
      apply ih (update y j u)
      · intro i v
        by_cases eq : i = j
        · subst i; simpa
        simpa [eq] using q i (by simp [eq,v])
      intro i v
      have ne : i ≠ j := by rintro rfl; contradiction
      simpa [ne] using r i (mem_insert_of_mem v)
    simpa [restrictAt] using e

theorem hull_product :
    Hull (localReads V) (All P) d a ↔ ∀ j, Hull (V j) (P j) d (a j) := by
  refine ⟨fun h j u g e => h _ (lift_local g) (fun y z => e _ (z j)),?_⟩
  exact fun h _ v z => extend_product (section_power v) z h

/-- Subtract all one-component sections at a fixed base point. -/
def remainder (f : (∀ j, X j) → K) (b x : ∀ j, X j) :=
  f x - ∑ j, restrictAt f j b (x j)

theorem remainder_power (h : f ∈ power (localReads V) (d+1)) (b : ∀ j, X j)
    (j : J) (x : ∀ j, X j) :
    restrictAt (remainder f b) j x ∈ power (V j) d := by
  let c := ∑ i ∈ univ.erase j, restrictAt f i b (x i)
  have e : restrictAt (remainder f b) j x =
      (restrictAt f j x - restrictAt f j b) - (fun _ => c) := by
    funext y
    have z : ∑ i ∈ univ.erase j, restrictAt f i b (update x j y i) = c := by
      apply sum_congr rfl
      intro i hi
      rw [update_of_ne (mem_erase.mp hi).1]
    rw [restrictAt,remainder]
    simp only [Pi.sub_apply]
    rw [← add_sum_erase _ _ (mem_univ j),z,update_self,sub_add_eq_sub_sub]
    rfl
  rw [e]
  exact (power (V j) d).sub_mem (section_difference h j x b) (constant c)

theorem split_on_hull (h : f ∈ power (localReads V) (d+1))
    (zero : ∀ x, All P x → f x = 0) (base : All P b)
    (g : ∀ j, Hull (V j) (P j) d (a j)) :
    f a = ∑ j, restrictAt f j b (a j) := by
  have z (x) (hx : All P x) : remainder f b x = 0 := by
    rw [remainder,zero x hx,sum_eq_zero,sub_zero]
    exact fun j _ => zero _ (update_all base (hx j))
  exact sub_eq_zero.mp (extend_product (remainder_power h b) z g)

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
