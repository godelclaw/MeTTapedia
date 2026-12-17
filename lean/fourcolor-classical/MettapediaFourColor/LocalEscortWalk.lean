import MettapediaFourColor.LocalEscortFill
import MettapediaFourColor.LocalHistory

/-!
# Strict completion with bounded edits from a sparse disagreement

The path goes to the prescribed matching. Signs at the last
state need only certify its legality. The edit count does not
bound either the number of reversed signs or their distances.
-/
namespace FourColor.Augment.Local.Escort
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N A B D H : SimpleGraph V} {p q : V → F2} {x y : V}

variable [Fintype V] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem leg (a : State G M p) (b : State G B q)
    (loss : size (M \ B) ≤ 14) (net : size B ≤ size M + 2) :
    Leg (Width 30) (now a) (now b) := by
  classical
  have x := divide M B
  have y := divide B M
  rw [inf_comm] at y
  refine ⟨(M \ B).edgeFinset ∪ (B \ M).edgeFinset,
    le_trans (Finset.card_union_le _ _) ?_,fun i j h => ?_⟩
  · rw [← weight,← weight]
    omega
  rcases h with l|l
  · exact Finset.mem_union.mpr (.inl (mem_edgeFinset.mpr l))
  exact Finset.mem_union.mpr (.inr (mem_edgeFinset.mpr l))

theorem improve (g : Geometry G) (a : State G M p) (t : State G N q) (n : Full G N)
    (budget : size M + size (M \ N) ≤ size N) (open' : size M < size N) :
    ∃ b : Actual G, Leg (Width 30) (now a) b ∧ value b < rank M ∧
      size b.val.1 + size (b.val.1 \ N) ≤ size N := by
  obtain ⟨_,_,u,o⟩ := prepare g a t n budget open'
  have m : PairingChange G M := ⟨a.sub,a.unique⟩
  obtain ⟨Y,v,k,l,r,w⟩ := keep m u budget o
  have room := o.room
  let d := max (size M + 1) (size Y)
  obtain ⟨B,e,sub,eq,hi⟩ := fill v n.toPairingChange (le_max_right (size M + 1) _)
    (by omega)
  have miss := (mono (A := M \ B) (B := M \ Y)
    (fun _ _ h => ⟨h.1,fun b => h.2 (sub b)⟩)).trans l
  have b : PairingChange G B := ⟨e.sub,e.unique⟩
  have cm := count m
  have cb := count b
  exact ⟨now e,leg a e miss (by omega),show rank B < _ by omega,
    show size B + size (B \ N) ≤ _ by omega⟩

theorem follow (g : Geometry G) {M : SimpleGraph V} {p : V → F2}
    (a : State G M p) (t : State G N q) (n : Full G N)
    (budget : size M + size (M \ N) ≤ size N) :
    ∃ b : Actual G, StrictPath (Width 30) (now a) b ∧ b.val.1 = N := by
  rcases lt_or_ge (size M) (size N) with h|h
  · obtain ⟨b,l,e,c⟩ := improve g a t n budget h
    obtain ⟨z,r,s⟩ := follow g b.property t n c
    exact ⟨z,.head ⟨l,e⟩ r,s⟩
  have z : size (M \ N) = 0 := by omega
  have sub : M ≤ N := by
    intro i j e
    by_contra f
    have d : 0 < size (M \ N) := by
      rw [weight]
      exact Finset.card_pos.mpr ⟨s(i,j),mem_edgeFinset.mpr ⟨e,f⟩⟩
    omega
  refine ⟨now a,.refl,?_⟩
  change M = N
  by_contra ne
  exact (size_strict (lt_of_le_of_ne sub ne)).not_ge h
termination_by rank M
decreasing_by exact e

end
end FourColor.Augment.Local.Escort
