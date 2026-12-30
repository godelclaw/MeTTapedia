import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCirculation

/-!
# The support of a cycle with arbitrary additional isolated letters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable (C : Cycle R) {j : ↥C.nodes → Y}

def Cycle.track (j : ↥C.nodes → Y) (x y : Y) :=
  x = y ∨ ∃ i, j i = x ∧ j (C.step i) = y

theorem Cycle.only (hj : Function.Injective j) (D : Cycle (C.track j)) (p : Y → Y → ℝ) :
    D.weight p = ∑ i, p (j i) (j (C.step i)) := by
  have he (i : ↥D.nodes) : ∃ a, j a = i.val ∧ j (C.step a) = (D.step i).val :=
    (D.edge i).resolve_left (fun h => D.moves i (Subtype.ext h.symm))
  choose f ha hb using he
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext ((ha x).symm.trans ((congrArg j he).trans (ha y)))
  have hs : Function.Surjective f := by
    obtain ⟨z,hz⟩ := D.alive
    refine C.connected (fun i => ∃ a, f a = i) ⟨f ⟨z,hz⟩,_,rfl⟩ ?_
    rintro a ⟨b,rfl⟩
    exact ⟨D.step b,hj ((ha _).trans (hb _).symm)⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  rw [← Equiv.sum_comp e (fun i => p (j i) (j (C.step i)))]
  exact sum_congr rfl fun i _ => (congrArg₂ p (ha i) (hb i)).symm

theorem Cycle.transfer (hj : Function.Injective j) {T : Y → Y → Prop}
    (ht : ∀ i, T i i) (he : ∀ i, T (j i) (j (C.step i)))
    {p : Y → Y → ℝ} (hp : Normal p) (hn : ∑ i, p (j i) (j (C.step i)) ≤ 0) :
    Refines (C.track j) (fun _ _ => 0) T p := by
  intro n x y hb ha
  have hl (D : Cycle (C.track j)) : D.weight p ≤ 0 := (C.only hj D p).trans_le hn
  refine ⟨?_,hb.nonpositive hp hl ha.1⟩
  intro i
  rcases ha.1 i with h|⟨a,hu,hv⟩
  · rw [h]
    exact ht _
  rw [← hu,← hv]
  exact he _
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
