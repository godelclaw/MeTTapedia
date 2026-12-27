import MettapediaFourColor.LocalPortShoreCount

/-!
# Matchings and mandatory pins on a directed shore
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

omit [DecidableRel G.Adj] [DecidableEq V] in
theorem matching (b : PairingChange G M) (S : Finset V) :
    incident M S + (S.filter (Free M)).card = S.card := by
  rw [incident,← tally,← Finset.sum_add_distrib]
  calc
    _ = ∑ _ ∈ S, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      split
      · rename_i h
        rw [Nat.add_eq_right,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
        exact fun _ e => h _ ((M.mem_neighborFinset _ _).mp e)
      rename_i n
      obtain ⟨j,e⟩ := not_forall_not.mp n
      rw [Nat.add_zero, Finset.card_eq_one]
      refine ⟨j,?_⟩
      ext k
      rw [mem_neighborFinset,Finset.mem_singleton]
      exact ⟨fun z => b.unique z e,fun z => z.symm ▸ e⟩
    _ = _ := by simp

omit [DecidableRel G.Adj] [DecidableEq V] in
theorem perfect (b : Full G B) (S : Finset V) : incident B S = S.card := by
  have t := matching b.toPairingChange S
  have z : S.filter (Free B) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨j,e⟩ := b.hit i
    exact (Finset.mem_filter.mp hi).2 j e
  simpa only [z,Finset.card_empty,Nat.add_zero] using t

omit [DecidableRel G.Adj] in
theorem compulsory (sub : H ≤ G) (f : req G p ≤ H) (a : F2) (S : Finset V) :
    touches H p a S = ((plus p a S).filter fun i => i ∉ loose G p).card := by
  have eq : req H p = req G p := le_antisymm (fun _ _ h => ⟨sub h.1,h.2⟩)
    (fun _ _ h => ⟨f h,h.2⟩)
  simp only [touches,eq,avail]

omit [DecidableRel G.Adj] in
theorem matching_count (w : Wall G p a R) (u : Sealed M R S) (s : State G M p) :
    (plus p a S).card + ((minus p a S).filter (Free M)).card =
      (minus p a S).card + ports M S +
      ((plus p a S).filter fun i => i ∉ loose G p).card +
      ((plus p a S).filter (Free M)).card := by
  have h := count w u s.sub (good s)
  rw [compulsory s.sub (forced s)] at h
  have t : PairingChange G M := ⟨s.sub,s.unique⟩
  have i := matching t (plus p a S)
  have j := matching t (minus p a S)
  omega

omit [DecidableRel G.Adj] in
theorem full_count (w : Wall G p a R) (b : Full G B) (h : Good G p) :
    (plus p a R).card = (minus p a R).card + ports B R + touches B p a R := by
  simpa only [perfect b] using count w (whole _ _) b.sub h

omit [DecidableRel G.Adj] in
theorem no_ports (H : SimpleGraph V) (R : Finset V) :
    ports H R = 0 ↔ ∀ ⦃i j⦄, H.Adj i j → i ∈ R → j ∈ R := by
  rw [ports,cost,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro l i j e u
    by_contra v
    exact l ⟨(i,j),e⟩ (mem_exits.mpr ⟨u,v⟩)
  intro k d e
  obtain ⟨u,v⟩ := mem_exits.mp e
  exact v (k d.adj u)

end Shore

end
end FourColor.Augment.Local.Port.Height
