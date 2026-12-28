import Mettapedia.Combinatorics.WitnessRigidity.CoincidentTranspose

/-!
# Every truth table is a restriction of a coincident table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Coincident
open Finset MvPolynomial BooleanSlice
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

noncomputable section

variable {f g : Finset V → R} {n m : ℕ}

variable [CharP R 2]

def oriented (f : Finset V → R) (u : Finset (V ⊕ V)) := incidence f u.toLeft u.toRight

def reverse (f : Finset V → R) (u : Finset (V ⊕ V)) := incidence f u.toRight u.toLeft

def peak (f : Finset V → R) (u : Finset (V ⊕ V)) :=
  if u = univ then f univ else 0

def extend (f : Finset V → R) (u : Finset (V ⊕ V)) :=
  oriented f u + reverse f u + peak f u

omit [Fintype V] in
theorem forward (f : Finset V → R) (u : Finset (V ⊕ V)) :
    zeta (oriented f) u = reverse f u :=
  (split_sum (incidence f) _).trans (transpose _ _ _)

omit [Fintype V] in
theorem backward (f : Finset V → R) (u : Finset (V ⊕ V)) :
    zeta (reverse f) u = oriented f u := by
  rw [show reverse f = pair (fun s t => incidence f t s) by rfl,split_sum,sum_comm]
  exact transpose _ _ _

omit [CharP R 2] in
theorem peak_fixed (f : Finset V → R) (u : Finset (V ⊕ V)) :
    zeta (peak f) u = peak f u := by
  rw [zeta]
  simp only [peak,sum_ite_eq',mem_powerset,univ_subset_iff]

theorem fixed (f : Finset V → R) : zeta (extend f) = extend f := by
  funext u
  change (∑ t ∈ u.powerset, (oriented f t + reverse f t + peak f t)) = _
  rw [sum_add_distrib,sum_add_distrib]
  exact congrArg₂ (· + ·) ((congrArg₂ (· + ·) (forward f u) (backward f u)).trans
    (add_comm _ _)) (peak_fixed f u)

theorem section_eq (f : Finset V → R) (s : Finset V) :
    extend f (s.disjSum univ) = f s := by
  have he : s.disjSum (univ : Finset V) = univ ↔ s = univ := by
    constructor
    · intro h
      simpa using congrArg toLeft h
    rintro rfl
    ext (i|i) <;> simp
  simp only [extend,oriented,reverse,incidence,peak,toLeft_disjSum,toRight_disjSum,
    subset_univ,ite_true,he,univ_subset_iff,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem injective : Function.Injective (extend (V := V) (R := R)) := by
  intro f g h
  funext s
  rw [← section_eq f s,h,section_eq]

end

end Mettapedia.Combinatorics.WitnessRigidity.Coincident
