import Mettapedia.Combinatorics.WitnessRigidity.BlockMobiusWeighted

/-!
# Observable blocks on an abstract finite Boolean algebra
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
open Finset
open scoped Classical

variable {I J R : Type*} [DecidableEq I] [DecidableEq J] [CommRing R]

noncomputable section

open OrderedBlocks

/-- The nonempty available blocks in every residual are exactly the
nonempty unions of its remaining atoms. -/
structure Realizes (s : Finset J) (A : Finset I → Prop) (E : Finset J → Finset I) : Prop where
  empty : E ∅ = ∅
  inj : ∀ u ⊆ s, ∀ v ⊆ s, E u = E v → u = v
  sub : ∀ u ⊆ s, ∀ v ⊆ u, E (u \ v) = E u \ E v
  choices : ∀ u ⊆ s, ∀ b, b ∈ blocks A (E u) ↔ ∃ v ⊆ u, v.Nonempty ∧ E v = b

variable {s : Finset J} {A : Finset I → Prop} {E : Finset J → Finset I}

theorem Realizes.sum (h : Realizes s A E) {u : Finset J} (a : u ⊆ s)
    (f : Finset I → Finset I → R) :
    (∑ b ∈ blocks A (E u), f b (E u \ b)) =
      ∑ v ∈ u.powerset.erase u, f (E (u \ v)) (E v) := by
  symm
  apply sum_bij (fun v _ => E (u \ v))
  · intro v hv
    obtain ⟨ne,r⟩ := mem_erase.mp hv
    refine (h.choices _ a _).mpr ⟨_,sdiff_subset,nonempty_iff_ne_empty.mpr ?_,rfl⟩
    exact fun e => ne (Subset.antisymm (mem_powerset.mp r) (sdiff_eq_empty_iff_subset.mp e))
  · intro v hv w hw e
    have d := h.inj _ (sdiff_subset.trans a) _ (sdiff_subset.trans a) e
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_erase.mp hv).2),
      Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_erase.mp hw).2)] using
        congrArg (fun t => u \ t) d
  · intro b hb
    obtain ⟨v,p,⟨i,x⟩,rfl⟩ := (h.choices _ a _).mp hb
    refine ⟨u \ v,mem_erase.mpr ⟨?_,mem_powerset.mpr sdiff_subset⟩,?_⟩
    · exact fun g => (mem_sdiff.mp (show i ∈ u \ v by rw [g]; exact p x)).2 x
    rw [Finset.sdiff_sdiff_eq_self p]
  intro v hv
  rw [← h.sub _ a _ sdiff_subset,Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_erase.mp hv).2)]

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
