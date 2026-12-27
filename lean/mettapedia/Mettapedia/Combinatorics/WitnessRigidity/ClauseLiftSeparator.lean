import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftCoordinates

/-!
# Binary monotone formula size and depth for the two input families
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

theorem separator_lower (h : U) (a : Formula Index) (ok : Separates h a) :
    512 ≤ a.leaves ∧ 9 ≤ a.depth := by
  let l : Label := (0,0,0)
  have e : Correct h (Formula.toTree (decode h) l pos (neg h) a) :=
    fun x y => Formula.protocol _ _ _ _ _ (accepts h) a x y (ok.1 x) (ok.2 y)
  have k := lower h _ e
  rw [(Formula.to_cost ..).1,(Formula.to_cost ..).2] at k
  exact k

def separator (h : U) : Formula Index :=
  Formula.fromTree encode (protocol h) (fun _ => True) (fun _ => True)

theorem separator_upper (h : U) :
    Separates h (separator h) ∧ (separator h).leaves = 512 ∧ (separator h).depth = 9 := by
  have e := Formula.separate encode (protocol h) (fun _ => True) (fun _ => True) pos (neg h)
    (fun x _ y _ => emits h x y _ (correct h x y))
  have a := Formula.from_cost encode (protocol h) (fun _ => True) (fun _ => True)
  exact ⟨⟨fun x => e.1 x trivial,fun y => e.2 y trivial⟩,
    a.1.trans (attained h).2.1,a.2.trans (depth h)⟩

theorem formula_minimum (h : U) :
    IsLeast {n | ∃ a : Formula Index, Separates h a ∧ a.leaves = n} 512 ∧
    IsLeast {n | ∃ a : Formula Index, Separates h a ∧ a.depth = n} 9 := by
  obtain ⟨ok,s,d⟩ := separator_upper h
  refine ⟨⟨⟨separator h,ok,s⟩,?_⟩,⟨⟨separator h,ok,d⟩,?_⟩⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (separator_lower h a ha).1
  · rintro _ ⟨a,ha,rfl⟩
    exact (separator_lower h a ha).2

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
