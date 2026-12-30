import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderReturns

/-!
# The two return costs constrain every feasible multiplier
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Paths

variable {G : Paths} {H : ℕ}

theorem follows {q : G.Vertex → ℝ}
    (h : ∀ i j, i ≠ G.root → j.val = G.parent i.val → q i ≤ q j)
    (i : G.Vertex) : q i ≤ q G.root := by
  by_cases he : i = G.root
  · exact he ▸ le_rfl
  have hp := G.descends i.val ((G.off i).mp he)
  let j : G.Vertex := ⟨G.parent i.val,hp.trans i.isLt⟩
  exact (h i j he rfl).trans (follows h j)
termination_by i.val

theorem force {v w : Values G H} (h : Refines G.graph v.cost G.graph w.cost) :
    ∃ t : ℝ, 0 ≤ t ∧ (w.fst:ℝ) ≤ t*v.fst ∧ (w.snd:ℝ) ≤ t*v.snd := by
  obtain ⟨t,f,ht,he⟩ := (duality v.norm w.norm).mp h
  let q := fun i : G.Vertex => f i + w.potential i.val - t*v.potential i.val
  have hh (i : G.Vertex) : q i ≤ q G.root := by
    refine follows ?_ _
    intro i j hne hp
    have := he i j (.inr (.inr ⟨hne,hp⟩))
    simp only [adjust,Values.cost,Values.fee,hne,false_and,ite_false,zero_add,Int.cast_sub] at this
    unfold q
    linarith
  refine ⟨t,ht,?_,?_⟩
  · have := he G.root G.first (.inr (.inl ⟨rfl,.inl rfl⟩))
    simp [adjust,Values.cost,Values.fee,G.different] at this
    have hq := hh G.first
    unfold q at hq
    linarith
  have := he G.root G.second (.inr (.inl ⟨rfl,.inr rfl⟩))
  simp [adjust,Values.cost,Values.fee,G.different.symm] at this
  have hq := hh G.second
  unfold q at hq
  linarith

end Paths

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
