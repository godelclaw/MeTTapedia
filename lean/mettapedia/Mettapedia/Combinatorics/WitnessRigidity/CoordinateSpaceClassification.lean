import Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpaceModel

/-!
# Exactly which constant spaces attain all the column basis bounds?

Every successful laminar instance admits a disjoint realization.
The coordinate alternative applies only with a free row.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion AssignmentTrace BinaryRealization LaminarMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] [Fintype J] {V : Submodule K (J → K)}

theorem coordinate_model (wide : r < Fintype.card J)
    (room : Module.finrank K V < r) (coord : Coordinate V) : Realizes V r := by
  obtain ⟨k,inj,sp⟩ := coord
  let a := Module.finrank K V
  obtain ⟨s,_,card⟩ := exists_subset_card_eq
    (show a ≤ (univ : Finset (Fin r)).card by simpa [a] using room.le)
  have ex : (sᶜ : Finset (Fin r)).Nonempty := by
    rw [← card_pos,card_compl,Fintype.card_fin,card]
    exact Nat.sub_pos_of_lt room
  obtain ⟨h,hh⟩ := ex
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans card)
  let w := fun i : s => axes K k (e i)
  have large : Large (axes K k) := ⟨k,by rw [identity_minor K inj]; exact one_ne_zero⟩
  have full := extend_large wide.le e (axes K k) (pad_row w) large
  let t := k ∘ e
  have sub := subtract (D := pad w) (mem_compl.mp hh) t
    (fun i l => congrFun (pad_row w i) l)
  have ne := scale_ne K h t
  have ok := optimal wide (sub.large ne full) full (sub.sub ne)
  rw [pad_span,show w = (fun i => axes K k i) ∘ e from rfl,
    e.surjective.range_comp,← sp] at ok
  exact ⟨copies s h t,CoordinateSpace.apart s h t,CoordinateSpace.laminar s h t,
    CoordinateSpace.rectangles s h t,ok⟩

theorem classification (wide : r < Fintype.card J) : Realizes V r ↔ Eligible V r := by
  constructor
  · rintro ⟨_,_,lam,rect,opt⟩
    exact necessary lam rect opt
  rintro ⟨room,gen,zero | one | ⟨lt,coord⟩⟩
  · exact realize wide room gen (.inl zero)
  · exact realize wide room gen (.inr one)
  exact coordinate_model wide lt coord

theorem disjoint_model [Fintype σ] {U : σ → Set (Fin r × J)} (wide : r < Fintype.card J)
    (lam : Laminar U) (rect : Rectangles U) (opt : Optimal V (board K U)) :
    Realizes V r :=
  (classification wide).mpr (necessary lam rect opt)

end Mettapedia.Combinatorics.WitnessRigidity.CoordinateSpace
