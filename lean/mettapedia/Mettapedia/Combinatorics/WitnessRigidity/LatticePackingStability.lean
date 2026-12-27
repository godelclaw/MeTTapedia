import Mettapedia.Combinatorics.WitnessRigidity.LatticePackingProfile

/-!
# Each atom changes by at most the total capacity perturbation

In a partial order a strict lower set may fail to be an ideal. Its trace
on one chain always has a greatest element when nonempty.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
open Finset
open scoped Classical

variable {X V M : Type*} [Lattice X] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable {s t t' : Finset X} {d : X → Finset V} {b b' : V → M} {w w' : X → M}

def below (t : Finset X) (w : X → M) (x : X) := ∑ y ∈ t with y < x, w y

omit [IsOrderedAddMonoid M] [LinearOrder M] in
theorem split_atom (t : Finset X) (w : X → M) (x : X) :
    cdf t w x = atom t w x + below t w x := by
  by_cases hx : x ∈ t
  · have hh : t.filter (· ≤ x) = insert x (t.filter (· < x)) := by
      ext y
      simp only [mem_filter,mem_insert]
      exact ⟨fun h => h.2.eq_or_lt.imp_right (fun k => ⟨h.1,k⟩),
        by rintro (rfl|⟨hy,h⟩); exact ⟨hx,le_rfl⟩; exact ⟨hy,h.le⟩⟩
    rw [cdf,hh,sum_insert (by simp)]
    simp [atom,hx,below]
  · have hh : t.filter (· ≤ x) = t.filter (· < x) := by
      ext y
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.lt_of_ne (fun he => hx (he ▸ h.1))⟩,fun h => ⟨h.1,h.2.le⟩⟩
    simp [cdf,hh,below,atom,hx]

theorem below_le {ε : M} (hn : ∀ x ∈ t', 0 ≤ w' x)
    (ht : ∀ x ∈ t, ∀ y ∈ t, x ≤ y ∨ y ≤ x)
    (he : 0 ≤ ε) (h : ∀ z, cdf t w z ≤ cdf t' w' z + ε) (x : X) :
    below t w x ≤ below t' w' x + ε := by
  let a := t.filter (· < x)
  rcases a.eq_empty_or_nonempty with ha|ha
  · have nn : 0 ≤ below t' w' x := sum_nonneg fun y hy => hn y (mem_filter.mp hy).1
    change ∑ y ∈ a, w y ≤ _
    rw [ha,sum_empty]
    exact add_nonneg nn he
  let z := a.sup' ha id
  have hz : z ∈ a := by
    refine sup'_induction ha id ?_ (fun _ hi => hi)
    intro i hi j hj
    rcases ht i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 with h|h
    · rwa [sup_eq_right.mpr h]
    · rwa [sup_eq_left.mpr h]
  have lt := (mem_filter.mp hz).2
  have sub : ∀ u : Finset X, u.filter (· ≤ z) ⊆ u.filter (· < x) := fun _ _ hy =>
    mem_filter.mpr ⟨(mem_filter.mp hy).1,lt_of_le_of_lt (mem_filter.mp hy).2 lt⟩
  have eq : a = t.filter (· ≤ z) :=
    Subset.antisymm (fun _ hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,le_sup' id hy⟩) (sub t)
  change ∑ y ∈ a, w y ≤ _
  rw [eq]
  exact (h z).trans (add_le_add_left (sum_le_sum_of_subset_of_nonneg (sub t')
    fun y hy _ => hn y (mem_filter.mp hy).1) ε)

theorem Canonical.atom_shift {ε η : M} (h : Canonical s d b t w)
    (h' : Canonical s d b' t' w') (he : Shift b b' ε) (hf : Shift b' b η) (x : X) :
    atom t w x ≤ atom t' w' x + (ε + η) := by
  have hh := h'.shift h.pack he x
  have hl := below_le h.pack.nn h'.chain hf.nonneg (h.shift h'.pack hf) x
  rw [split_atom,split_atom] at hh
  have h1 := add_le_add hh hl
  rw [add_assoc (atom t w x),add_comm (below t w x),← add_assoc,
      add_add_add_comm (atom t' w' x + below t' w' x) ε (below t w x) η] at h1
  apply (add_le_add_iff_right (below t' w' x + below t w x)).mp
  convert h1 using 1 <;> ac_rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
