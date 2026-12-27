import Mettapedia.Combinatorics.WitnessRigidity.ForestCutPairs

/-!
# Two alternating matchings give a nonzero function vanishing on all colourings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ForestCut
open Finset DynamicCover Profile Priced SpokeFit MenuForce BinaryGrid
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {s : Finset V}

variable {K : Type*} [Field K] {l : List V} {y : V → Colour}

theorem separate (K : Type*) [Field K] (a b c : V)
    (nd : (a::b::c::l).Nodup) (two : ∀ i, y i ≠ 2) (one : pairs K (c::l) y = 1) :
    ∃ z, pairs K (a::b::c::l) z - pairs K ((b::c::l)++[a]) z ≠ 0 := by
  let z := fun i => if i = a then (2:Colour) else if i = b then y c else y i
  obtain ⟨ha,hb,t⟩ := show a ≠ b ∧ a ∉ c::l ∧ b ∉ c::l from
    ⟨fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl e)),
     fun h => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inr h)),
     (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1⟩
  have rest (i) (hi : i ∈ c::l) : z i = y i := by
    have d : i ≠ a := fun e => hb (e ▸ hi)
    have e : i ≠ b := fun e => t (e ▸ hi)
    simp [z,d,e]
  have first : pairs K (a::b::c::l) z = 1 := by
    rw [pairs,pairs_congr rest,one]
    simp [z,neq,ha.symm,two c]
  have second : pairs K ((b::c::l)++[a]) z = 0 := by
    rw [List.cons_append,List.cons_append,pairs,rest c (by simp)]
    simp [z,neq,ha.symm]
  exact ⟨z,by rw [first,second,sub_zero]; exact one_ne_zero⟩

theorem Circuit.witness (h : Circuit E) (zero : (2:K) = 0)
    (proper : Proper E y) (two : ∀ i, y i ≠ 2) :
    ∃ (s : Finset V) (f : (V → Colour) → K) (z : V → Colour), On s f ∧ f z ≠ 0 ∧
      ∀ w, Proper E w → f w = 0 := by
  obtain ⟨a,b,t,ne,nd,path⟩ := h
  obtain ⟨c,l,rfl⟩ := List.exists_cons_of_ne_nil ne
  have left := path.left_of_append
  have right : ((b::c::l)++[a]).IsChain E := path.tail
  have even := (parity proper two a a path).mpr rfl
  have even' : ((b::c::l)++[a]).length % 2 = 0 := by simpa using even
  have even'' : (c::l).length % 2 = 0 := by
    simp only [List.length_cons] at even ⊢
    omega
  have nd' : ((b::c::l)++[a]).Nodup := List.nodup_append_comm.mpr nd
  have g := on_pairs zero nd'
  rw [show ((b::c::l)++[a]).toFinset = (a::b::c::l).toFinset by ext; simp; tauto] at g
  obtain ⟨z,hz⟩ := separate K a b c nd two (pairs_one K left.tail.tail even'' proper)
  refine ⟨_,_,z,(on_pairs zero nd).sub g,hz,?_⟩
  intro w hw
  exact sub_eq_zero.mpr ((pairs_one K left even hw).trans (pairs_one K right even' hw).symm)

end Mettapedia.Combinatorics.WitnessRigidity.ForestCut
