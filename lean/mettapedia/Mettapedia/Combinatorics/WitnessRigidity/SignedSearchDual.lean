import Mettapedia.Combinatorics.WitnessRigidity.CubePriceOptimal

/-!
# Signed rectangle certificates for relations

A leaf chooses a witness licensed throughout its rectangle. Its allowance can
depend on the witness. Signed entries charge a disjoint partition exactly.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
open Finset
open scoped Classical

variable {X Y L J : Type*}

noncomputable section

def mass (w : X → Y → ℤ) (A : Finset X) (B : Finset Y) :=
  ∑ y ∈ B, ∑ x ∈ A, w x y

def Valid (S : L → X → Y → Prop) (l : L) (A : Finset X) (B : Finset Y) :=
  ∀ x ∈ A, ∀ y ∈ B, S l x y

def Certificate (S : L → X → Y → Prop) (w : X → Y → ℤ) (k : L → ℤ) :=
  ∀ l A B, Valid S l A B → mass w A B ≤ k l

variable {S : L → X → Y → Prop} {w : X → Y → ℤ} {k : L → ℤ}

/-- Every exact incidence count gives an identity, including multiplicity. -/
theorem count [Fintype X] [Fintype Y] [Fintype J] (w : X → Y → ℤ)
    (A : J → Finset X) (B : J → Finset Y) (m : X → Y → ℤ)
    (cover : ∀ x y, (∑ j, if x ∈ A j ∧ y ∈ B j then (1:ℤ) else 0) = m x y) :
    mass (fun x y => m x y * w x y) univ univ = ∑ j, mass w (A j) (B j) := by
  unfold mass
  simp_rw [← cover,sum_mul]
  rw [sum_comm (s := (univ : Finset Y))]
  calc
    _ = ∑ j, ∑ x, ∑ y, (if x ∈ A j ∧ y ∈ B j then (1:ℤ) else 0) * w x y := by
      rw [sum_comm (s := (univ : Finset J))]
      exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine Eq.trans ?_ (show (∑ y ∈ (univ : Finset Y), if y ∈ B j then
          ∑ x ∈ A j, w x y else 0) = _ by rw [sum_ite_mem,univ_inter])
      refine sum_congr rfl fun y _ => ?_
      by_cases h : y ∈ B j
      · simp [h,sum_ite_mem]
      · simp [h]

theorem partition [Fintype X] [Fintype Y] [Fintype J] (cert : Certificate S w k)
    (l : J → L) (A : J → Finset X) (B : J → Finset Y)
    (legal : ∀ j, Valid S (l j) (A j) (B j))
    (cover : ∀ x y, ∃! j, x ∈ A j ∧ y ∈ B j) :
    mass w univ univ ≤ ∑ j, k (l j) := by
  have one : ∀ x y, (∑ j, if x ∈ A j ∧ y ∈ B j then (1:ℤ) else 0) = 1 := by
    intro x y
    obtain ⟨j,hj,h⟩ := cover x y
    rw [sum_eq_single j]
    · simp [hj]
    · exact fun i _ ne => ite_eq_right fun a => ne (h i a)
    · simp
  have e := count w A B (fun _ _ => 1) one
  simp only [one_mul] at e
  exact e.le.trans (sum_le_sum fun j _ => cert _ _ _ (legal j))

/-- The worst columns for a prescribed row set are exactly its legal columns
with positive subtotal, up to arbitrary choices on ties. -/
def cap [Fintype Y] (S : L → X → Y → Prop) (w : X → Y → ℤ) (l : L)
    (A : Finset X) : ℤ :=
  ∑ y, if ∀ x ∈ A, S l x y then max (∑ x ∈ A, w x y) 0 else 0

theorem test [Fintype Y] : Certificate S w k ↔ ∀ l A, cap S w l A ≤ k l := by
  constructor
  · intro cert l A
    let B := univ.filter fun y => (∀ x ∈ A, S l x y) ∧ 0 < ∑ x ∈ A, w x y
    refine le_trans (le_of_eq ?_) (cert l A B (fun x hx y hy => (mem_filter.mp hy).2.1 x hx))
    unfold mass B cap
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : ∀ x ∈ A, S l x y
    · by_cases g : 0 < ∑ x ∈ A, w x y
      · simp [g,max_eq_left g.le]
      · simp [g,max_eq_right (not_lt.mp g)]
    · simp [h]
  · intro c l A B h
    apply le_trans _ (c l A)
    unfold cap
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ B) ?_)
    · refine sum_le_sum fun y hy => ?_
      rw [ite_eq_left (show ∀ x ∈ A, S l x y from fun x hx => h x hx y hy)]
      exact le_max_left ..
    · intro y _ _
      split
      · exact le_max_right ..
      · exact le_rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
