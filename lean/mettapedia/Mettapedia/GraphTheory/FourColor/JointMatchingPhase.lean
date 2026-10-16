import Mettapedia.GraphTheory.FourColor.ColorAlgebra

/-! # Joint binary phases on paired regions

A fixed-point-free pairing cancels a constant binary reading on a finite
closed region. For two readings with different local pairings, an outside
pairing transports their sum. A region closed under the first pairing,
with its two boundary points removed closed under the second, forces both
readings to agree at the boundary pair. The statement has no size bound.
-/

namespace Mettapedia.GraphTheory.FourColor.JointMatchingPhase
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem closed_pair_sum (S : Finset V) (mate : V → V)
    (involution : Function.Involutive mate) (moved : ∀ x, mate x ≠ x)
    (closed : ∀ x ∈ S, mate x ∈ S) (u : V → F2)
    (constant : ∀ x, u (mate x) = u x) : ∑ x ∈ S, u x = 0 := by
  apply Finset.sum_involution (fun x _ => mate x)
  · intro x _
    rw [constant,zmod2_add_self]
  · intro x _ _
    exact moved x
  · exact closed
  · intro x _
    exact involution x

/-- One cancellation argument for arbitrarily large paired regions.
Both readings refer to the same outside pairing and the same region. -/
theorem two_boundary_transport (S : Finset V) (old new outside : V → V)
    (oldInv : Function.Involutive old) (newInv : Function.Involutive new)
    (outInv : Function.Involutive outside)
    (oldMoved : ∀ x, old x ≠ x) (newMoved : ∀ x, new x ≠ x)
    (outMoved : ∀ x, outside x ≠ x)
    (a b : V) (different : a ≠ b) (aMem : a ∈ S) (bMem : b ∈ S)
    (paired : outside a = b)
    (oldClosed : ∀ x ∈ S, old x ∈ S)
    (newClosed : ∀ x ∈ S \ {a,b}, new x ∈ S \ {a,b})
    (outClosed : ∀ x ∈ S, outside x ∈ S)
    (u v : V → F2) (oldSame : ∀ x, u (old x) = u x)
    (newSame : ∀ x, v (new x) = v x)
    (phaseSame : ∀ x, u (outside x) + v (outside x) = u x + v x) :
    u a = u b ∧ v a = v b := by
  have sumU := closed_pair_sum S old oldInv oldMoved oldClosed u oldSame
  have sumPhase := closed_pair_sum S outside outInv outMoved outClosed
    (fun x => u x + v x) phaseSame
  have sumV : ∑ x ∈ S, v x = 0 := by
    simpa only [Finset.sum_add_distrib,sumU,zero_add] using sumPhase
  have inside := closed_pair_sum (S \ {a,b}) new newInv newMoved newClosed v newSame
  have subset : ({a,b} : Finset V) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact aMem
    · exact bMem
  have split := Finset.sum_sdiff subset (f := v)
  have zero : v a + v b = 0 := by
    simpa only [inside,zero_add,Finset.sum_pair different,sumV] using split
  have sameV : v a = v b := by
    calc
      v a = v a + (v b + v b) := by rw [zmod2_add_self,add_zero]
      _ = (v a + v b) + v b := (add_assoc _ _ _).symm
      _ = v b := by rw [zero,zero_add]
  have samePhase := phaseSame a
  rw [paired,sameV] at samePhase
  exact ⟨(add_right_cancel samePhase).symm,sameV⟩

end Mettapedia.GraphTheory.FourColor.JointMatchingPhase
