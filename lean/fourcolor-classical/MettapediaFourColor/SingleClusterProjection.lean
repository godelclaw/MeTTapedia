import MettapediaFourColor.SingleClusterQuotient

/-!
# An exact coordinate model for a literal single-cluster quotient

A surjective geometric projection describes the same quotient precisely
when its only nontrivial fibre is the stated cluster. The graph bridge
then follows from equality of actual projected edge relations.
-/

namespace FourColor.SingleClusterProjection

open SimpleGraph

noncomputable section

variable {V W : Type*} (K : Set V) (root : V) (root_in : root ∈ K)
  (p : V → W)
  (fibres : ∀ v w, p v = p w ↔ v = w ∨ v ∈ K ∧ w ∈ K)

def value : SingleClusterQuotient.Vertex K → W
  | none => p root
  | some v => p v.val

include root_in fibres in
theorem value_quotient (v : V) :
    value K root p (SingleClusterQuotient.quotient K v) = p v := by
  classical
  by_cases inside : v ∈ K
  · rw [SingleClusterQuotient.quotient_inside K inside]
    exact (fibres root v).mpr (Or.inr ⟨root_in,inside⟩)
  · rw [SingleClusterQuotient.quotient_outside K inside]
    rfl

include fibres root_in in
theorem value_injective : Function.Injective (value K root p) := by
  rintro (_ | v) (_ | w) same
  · rfl
  · rcases (fibres root w.val).mp same with equal | ⟨_,inside⟩
    · exact (w.property (equal ▸ root_in)).elim
    · exact (w.property inside).elim
  · rcases (fibres v.val root).mp same with equal | ⟨inside,_⟩
    · exact (v.property (equal.symm ▸ root_in)).elim
    · exact (v.property inside).elim
  · rcases (fibres v.val w.val).mp same with equal | ⟨inside,_⟩
    · exact congrArg Option.some (Subtype.ext equal)
    · exact (v.property inside).elim

def indexEquiv (surjective : Function.Surjective p) : SingleClusterQuotient.Vertex K ≃ W :=
  Equiv.ofBijective (value K root p) ⟨value_injective K root root_in p fibres,by
    intro w
    obtain ⟨v,rfl⟩ := surjective w
    exact ⟨SingleClusterQuotient.quotient K v,value_quotient K root root_in p fibres v⟩⟩

/-- Every edge and every retained exterior vertex is part of the exact
quotient model; the coordinate graph is not merely a colouring target. -/
def iso (surjective : Function.Surjective p) (G : SimpleGraph V) (H : SimpleGraph W)
    (edges : G.map p = H) : SingleClusterQuotient.source K G ≃g H where
  toEquiv := indexEquiv K root root_in p fibres surjective
  map_rel_iff' := by
    intro a b
    let e := indexEquiv K root root_in p fibres surjective
    have observed (v : V) : e (SingleClusterQuotient.quotient K v) = p v :=
      value_quotient K root root_in p fibres v
    constructor
    · intro edge
      change H.Adj (e a) (e b) at edge
      rw [← edges] at edge
      obtain ⟨different,x,y,edge,hx,hy⟩ := edge
      have first : SingleClusterQuotient.quotient K x = a := e.injective ((observed x).trans hx)
      have last : SingleClusterQuotient.quotient K y = b := e.injective ((observed y).trans hy)
      exact ⟨fun same => different (congrArg e same),x,y,edge,first,last⟩
    · rintro ⟨different,x,y,edge,hx,hy⟩
      change H.Adj (e a) (e b)
      rw [← edges]
      refine ⟨fun same => different (e.injective same),x,y,edge,?_,?_⟩
      · exact (observed x).symm.trans (congrArg e hx)
      · exact (observed y).symm.trans (congrArg e hy)

end
end FourColor.SingleClusterProjection
