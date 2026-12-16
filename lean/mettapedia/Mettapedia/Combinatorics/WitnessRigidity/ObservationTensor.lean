import Mettapedia.Combinatorics.WitnessRigidity.ObservationDual

/-!
# Exact additivity on products of independent domains

Observations read one component at a time. A polynomial may mix
arbitrary components. To see the lower bound, assign each factor in
a monomial to the component it reads. If there are too few factors
one component has a vanishing local moment.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]
  {X : J → Type*} {V : ∀ j, Set (X j → K)} {f μ : ∀ j, X j → K} {d : J → ℕ}

/-- The union of the local families pulled back by coordinate projections. -/
def localReads (V : ∀ j, Set (X j → K)) : Set ((∀ j, X j) → K) :=
  {u | ∃ j, ∃ g ∈ V j, u = fun x => g (x j)}

def tensor (f : ∀ j, X j → K) (x : ∀ j, X j) := ∏ j, f j (x j)

omit [Fintype J] [DecidableEq J] in
theorem lift_local {j : J} {g : X j → K} {k : ℕ} (h : g ∈ power (V j) k) :
    (fun x : ∀ j, X j => g (x j)) ∈ power (localReads V) k := by
  have b := pullback (W := localReads V) (fun x => x j)
    (fun u hu => observe (show (fun x => u (x j)) ∈ localReads V from ⟨j,u,hu,rfl⟩)) h
  rwa [Nat.mul_one] at b

omit [DecidableEq J] in
theorem tensor_upper (h : ∀ j, f j ∈ power (V j) (d j)) :
    tensor f ∈ power (localReads V) (∑ j, d j) :=
  product univ (fun j (x : ∀ i, X i) => f j (x j)) d (fun j _ => lift_local (h j))

omit [Fintype J] in
theorem extend_local {u : (∀ j, X j) → K} (hu : u ∈ localReads V) :
    ∃ j, ∃ g : ∀ j, X j → K, g j ∈ V j ∧ ∀ x, u x = g j (x j) := by
  obtain ⟨j,g,h,rfl⟩ := hu
  let v : ∀ i, X i → K := fun i => if e : j = i then e ▸ g else 0
  have hv : v j = g := by simp [v]
  exact ⟨j,v,by rwa [hv],fun _ => by rw [hv]⟩

variable [∀ j, Fintype (X j)]

theorem pair_tensor (μ f : ∀ j, X j → K) :
    pair (tensor μ) (tensor f) = ∏ j, pair (μ j) (f j) := by
  simp only [pair,tensor,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun j x => μ j x * f j x)).symm

theorem Order.tensor_order (h : ∀ j, Order (V j) (μ j) (d j)) :
    Order (localReads V) (tensor μ) (∑ j, d j) := by
  intro n hn u hu
  choose q v good eq using fun i => extend_local (hu i)
  let S := fun j => univ.filter (fun i => q i = j)
  let g : ∀ j, X j → K := fun j x => ∏ i ∈ S j, v i j x
  have prod_eq (x : ∀ j, X j) : (∏ i, u i x) = tensor g x := by
    rw [← prod_fiberwise univ q (fun i => u i x)]
    apply prod_congr rfl
    intro j _
    apply prod_congr rfl
    intro i hi
    rw [eq i x,(mem_filter.mp hi).2]
  rw [funext prod_eq,pair_tensor]
  have low : ∃ j, (S j).card < d j := by
    by_contra! h
    have le := sum_le_sum (s := univ) (fun j _ => h j)
    unfold S at le
    rw [sum_card_fiberwise_eq_card_filter] at le
    simp at le
    omega
  obtain ⟨j,hj⟩ := low
  apply prod_eq_zero (mem_univ j)
  refine (h j).on_finset (S j) (fun i => v i j) ?_ hj
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact good i

theorem Detects.tensor_lower (h : ∀ j, Detects (V j) (f j) (d j)) :
    Detects (localReads V) (tensor f) (∑ j, d j) := by
  choose μ hm hf using h
  refine ⟨tensor μ,Order.tensor_order hm,?_⟩
  rw [pair_tensor]
  exact prod_ne_zero_iff.mpr (fun j _ => hf j)

theorem Exact.tensor_exact (h : ∀ j, Exact (V j) (f j) (d j)) :
    Exact (localReads V) (tensor f) (∑ j, d j) :=
  exact_iff.mpr ⟨tensor_upper (fun j => (h j).2.1),
    Detects.tensor_lower (fun j => (exact_iff.mp (h j)).2)⟩

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
