import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorBlock

/-!
# A complete diagram from a closed family of residual functions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}
variable {U V : Finset I}

variable [Fintype I] {A T : Finset (Node I)}

structure Diagram (T : Finset (Node I)) (f : Test I) : Prop where
  root : (f,univ) ∈ T
  step : ∀ a ∈ T, Ready T a

def volume (n q : ℕ) := n+1 + q*(2*n+1)

theorem assemble (hs : Closed S) (hf : f ∈ S) :
    ∃ T, Diagram T f ∧ T.card ≤ volume (Fintype.card I) (Fintype.card S) := by
  choose B hB using fun g : S => block hs g.property
  obtain ⟨A,hA⟩ := padding (subset_univ (scope f))
  let T := A ∪ univ.biUnion B
  have ha : A ⊆ T := subset_union_left
  have hb (g : S) : B g ⊆ T := fun _ h => mem_union_right _
    (mem_biUnion.mpr ⟨g,mem_univ _,h⟩)
  have he (a : Node I) (h : Ready T a ∨ (a.1 ∈ S ∧ a.2 = scope a.1)) : Ready T a := by
    rcases h with h|⟨hs,he⟩
    · exact h
    let g : S := ⟨a.1,hs⟩
    have hh := (hB g).start.enlarge (hb g)
    exact (show (g.val,scope g.val) = a by rw [← Prod.eta a];exact Prod.ext rfl he.symm) ▸ hh
  refine ⟨T,⟨ha hA.start,?_⟩,?_⟩
  · intro a h
    rcases mem_union.mp h with h|h
    · exact he _ (hA.exits hf ha h)
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp h
    have hh := (hB g).exits _ hg
    exact he _ (hh.imp_left fun h => h.enlarge (hb g))
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (by simpa using hA.size)
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := (univ : Finset S)) (fun g _ => (hB g).size)
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
