import Mettapedia.Combinatorics.WitnessRigidity.LatticePackingCost

/-!
# Finite packings and the charge to any cover
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
open Finset
open scoped Classical

variable {X V M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

def usage (d : X → Finset V) (w : X → M) (t : Finset X) (v : V) :=
  ∑ x ∈ t with v ∈ d x, w x

structure Packing (s : Finset X) (d : X → Finset V) (b : V → M)
    (t : Finset X) (w : X → M) : Prop where
  inside : t ⊆ s
  nn : ∀ x ∈ t, 0 ≤ w x
  fits : ∀ v, usage d w t v ≤ b v

variable {s t : Finset X} {d : X → Finset V} {c : Finset V} {u : V} {a : X}
variable {b : V → M} {w : X → M} {δ : M}

theorem Packing.bound (hp : Packing s d b t w) (hc : Hits s d c) :
    ∑ x ∈ t, w x ≤ ∑ v ∈ c, b v := by
  calc
    _ ≤ ∑ x ∈ t, ∑ v ∈ c, if v ∈ d x then w x else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨v,hv,hvx⟩ := hc x (hp.inside hx)
      have h := single_le_sum (s := c) (f := fun u => if u ∈ d x then w x else 0)
        (fun _ _ => by split <;> first | exact hp.nn x hx | exact le_rfl) hv
      simpa only [ite_eq_left hvx] using h
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro v _
      simpa only [usage,sum_filter] using hp.fits v

def pay (a : X) (δ : M) (w : X → M) (x : X) :=
  if x = a then δ else w x

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem pay_sum (ha : a ∉ t) (δ : M) (w : X → M) :
    (∑ x ∈ insert a t, pay a δ w x) = δ + ∑ x ∈ t, w x := by
  rw [sum_insert ha,show pay a δ w a = δ by simp [pay]]
  exact congrArg (δ + ·) (sum_congr rfl fun x hx =>
    ite_eq_right (show x ≠ a from fun h => ha (h ▸ hx)))

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem pay_usage (ha : a ∉ t) (δ : M) (w : X → M) (d : X → Finset V) (v : V) :
    usage d (pay a δ w) (insert a t) v =
      (if v ∈ d a then δ else 0) + usage d w t v := by
  simp only [usage,sum_filter,sum_insert ha,show pay a δ w a = δ by simp [pay]]
  congr 1
  exact sum_congr rfl (fun x hx => by
    have ne : x ≠ a := fun h => ha (h ▸ hx)
    simp only [pay,ite_eq_right ne])

theorem Packing.lift (hp : Packing (avoid s d u) d (debit b (d a) δ) t w)
    (ha : a ∈ s) (hu : u ∈ d a) (hn : 0 ≤ δ) :
    Packing s d b (insert a t) (pay a δ w) := by
  have hat : a ∉ t := fun h => (mem_avoid.mp (hp.inside h)).2 hu
  constructor
  · exact insert_subset ha (hp.inside.trans (filter_subset _ _))
  · intro x hx
    unfold pay
    split
    · exact hn
    · exact hp.nn x ((mem_insert.mp hx).resolve_left ‹_›)
  · intro v
    rw [pay_usage hat,add_comm]
    exact le_sub_iff_add_le.mp (hp.fits v)

end

end Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
