import Mettapedia.Combinatorics.WitnessRigidity.CoincidentCost

/-!
# One table lookup suffices for both values and coefficients
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Coincident
open Finset MvPolynomial BooleanSlice
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

noncomputable section

variable {f g : Finset V → R} {n m : ℕ}

variable {p q : MvPolynomial V R}

def permitted (s t : Finset V) :=
  s ⊂ t ∨ t ⊂ s ∨ s = univ ∧ t = univ

omit [DecidableEq V] in
theorem read_top (u : Finset (V ⊕ V)) :
    u = univ ↔ u.toLeft = univ ∧ u.toRight = univ := by
  constructor
  · intro h
    simp [h]
  rintro ⟨hl,hr⟩
  rw [← toLeft_disjSum_toRight (u := u),hl,hr]
  ext (i | i) <;> simp

variable [CharP R 2]

theorem lookup (f : Finset V → R) (u : Finset (V ⊕ V)) :
    extend f u = if permitted u.toLeft u.toRight then f (u.toLeft ∩ u.toRight) else 0 := by
  by_cases hu : u = univ
  · simp [hu,extend,peak,oriented,reverse,incidence,permitted,CharTwo.add_self_eq_zero]
  have hn := mt (read_top u).mpr hu
  rw [extend,peak,ite_eq_right hu,add_zero,oriented,reverse,incidence,incidence]
  by_cases h : u.toLeft ⊆ u.toRight
  · rw [ite_eq_left h,inter_eq_left.mpr h]
    by_cases h' : u.toRight ⊆ u.toLeft
    · have he := Subset.antisymm h h'
      have hi : ¬ permitted u.toLeft u.toRight :=
        fun h₁ => h₁.elim (fun hs => hs.2 h') (fun hh => hh.elim (fun hs => hs.2 h) hn)
      rw [ite_eq_right hi,ite_eq_left h',he,CharTwo.add_self_eq_zero]
    rw [ite_eq_right h',add_zero,ite_eq_left (show permitted u.toLeft u.toRight from
      Or.inl ⟨h,h'⟩)]
  rw [ite_eq_right h,zero_add]
  by_cases h' : u.toRight ⊆ u.toLeft
  · rw [ite_eq_left h',inter_eq_right.mpr h',ite_eq_left (show permitted u.toLeft u.toRight from
      Or.inr (Or.inl ⟨h',h⟩))]
  have hi : ¬ permitted u.toLeft u.toRight :=
    fun h₁ => h₁.elim (fun hs => h hs.1) (fun hh => hh.elim (fun hs => h' hs.1) hn)
  rw [ite_eq_right h',ite_eq_right hi]

theorem one_query (p : MvPolynomial V R) (u : Finset (V ⊕ V)) :
    coeff (index u) (lift p) = eval (point R u) (lift p) ∧
    eval (point R u) (lift p) =
      if permitted u.toLeft u.toRight then eval (point R (u.toLeft ∩ u.toRight)) p else 0 :=
  ⟨(coincident _).2 u,(lift_eval _ _).trans (lookup _ _)⟩

theorem mask (f : Finset V → R) (u : Finset (V ⊕ V)) :
    extend f u = extend (fun _ => (1 : R)) u * f (u.toLeft ∩ u.toRight) := by
  rw [lookup,lookup]
  split <;> simp

end

end Mettapedia.Combinatorics.WitnessRigidity.Coincident
