import Mettapedia.Combinatorics.WitnessRigidity.SquarePairWord

/-!
# Extract each private letter by subtracting an erasure
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SquarePair
open Finset Matrix SubsetTest ResidualKernel
open scoped Classical

variable {K V A D : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] [Fintype D] [DecidableEq D] {t : ℕ}

/-- The factor indexed by i alone can contain the i-th private letter.
If the entire product is homogeneous of top degree, replace each factor
with its difference from its own erasure, preserving the product. -/
theorem extract (f : D → A →ₐ[K] A) (a b : D → A) (u v : A)
    (hu : ∀ i, f i u = u) (hv : ∀ i, f i v = 0)
    (ha : ∀ i j, j ≠ i → f i (a j) = a j)
    (hb : ∀ i j, j ≠ i → f i (b j) = b j)
    (diff : ∀ i, a i - f i (a i) = b i) (eq : u * (∏ i, a i) = v) :
    u * (∏ i, b i) = v := by
  suffices h : ∀ s : Finset D, u * (∏ i, if i ∈ s then b i else a i) = v by
    simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using eq
  | @insert i s hi ih =>
    let q := fun j => if j ∈ s then b j else a j
    let r := fun j => if j ∈ insert i s then b j else a j
    let m := u * ∏ j ∈ univ.erase i, q j
    have same : f i m = m := by
      unfold m
      rw [map_mul,hu,map_prod]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      dsimp [q]
      split
      · exact hb _ _ (mem_erase.mp hj).1
      · exact ha _ _ (mem_erase.mp hj).1
    have orig : m * a i = v := by
      unfold m
      rw [show a i = q i by simp [q,hi],mul_assoc,prod_erase_mul _ _ (mem_univ i)]
      exact ih
    have erase : m * f i (a i) = 0 := by
      rw [← same,← map_mul,orig,hv]
    have other : (∏ j ∈ univ.erase i, r j) = ∏ j ∈ univ.erase i, q j := by
      exact prod_congr rfl fun j hj => by simp [r,q,(mem_erase.mp hj).1]
    change u * (∏ j, r j) = v
    rw [← prod_erase_mul _ r (mem_univ i),other,show r i = b i by simp [r],← mul_assoc]
    change m * b i = v
    rw [← diff,mul_sub,orig,erase,sub_zero]

def slot (H G : Finset D) (i : D) (x a : A) :=
  (if i ∈ H then x-a else 1) * (if i ∈ G then x-a else 1) * (x+a)

def coeff (H G : Finset D) (i : D) (a : A) :=
  if i ∈ H then (if i ∈ G then -(a^2) else 0) else (if i ∈ G then 0 else 1)

omit [Fintype D] in
theorem difference (H G : Finset D) (i : D) (x a : A) (hz : x ^ 2 = 0) :
    slot H G i x a - slot H G i 0 a = coeff H G i a * x := by
  by_cases h : i ∈ H <;> by_cases k : i ∈ G <;> simp [slot,coeff,h,k] <;> ring_nf <;>
    simp [hz,show x ^ 3 = 0 by rw [pow_succ,hz,zero_mul]]

omit [Fintype D] in
theorem map_slot (f : A →ₐ[K] A) (H G : Finset D) (i : D) (x a : A) :
    f (slot H G i x a) = slot H G i (f x) (f a) := by
  by_cases h : i ∈ H <;> by_cases k : i ∈ G <;> simp [slot,h,k]

omit [Fintype D] in
theorem map_coeff (f : A →ₐ[K] A) (H G : Finset D) (i : D) (a : A) :
    f (coeff H G i a) = coeff H G i (f a) := by
  by_cases h : i ∈ H <;> by_cases k : i ∈ G <;> simp [coeff,h,k]

theorem center (f : D → A →ₐ[K] A) (x a : D → A) (H G : Finset D) (u v : A)
    (hu : ∀ i, f i u = u) (hv : ∀ i, f i v = 0) (hz : ∀ i, x i ^ 2 = 0)
    (hx : ∀ i j, f i (x j) = if j = i then 0 else x j)
    (ha : ∀ i j, f i (a j) = a j)
    (eq : (u * (word (fun i => x i - a i) H * word (fun i => x i - a i) G)) *
      (∏ i, (x i + a i)) = v) :
    u * ((∏ i, coeff H G i (a i)) * ∏ i, x i) = v := by
  rw [← Finset.prod_mul_distrib]
  refine extract f (fun i => slot H G i (x i) (a i)) _ u v hu hv ?_ ?_ ?_ ?_
  · intro i j h
    rw [map_slot,hx,ite_eq_right h,ha]
  · intro i j h
    rw [map_mul,map_coeff,ha,hx,ite_eq_right h]
  · intro i
    rw [map_slot,hx,ite_eq_left rfl,ha]
    exact difference H G i _ _ (hz i)
  simpa only [slot,Finset.prod_mul_distrib,Finset.prod_ite_mem,univ_inter,word,mul_assoc]
    using eq

end Mettapedia.Combinatorics.WitnessRigidity.SquarePair
