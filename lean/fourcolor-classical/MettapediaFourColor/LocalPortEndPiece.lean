import MettapediaFourColor.LocalPortEndTight

/-!
# The boundary of an end piece

Minimize a nonempty piece attached to the rest only at one vertex.
No decomposition of the graph is given as input.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance (V : Type) : DecidableEq V := Classical.typeDecidableEq V
variable {V : Type} {G : SimpleGraph V} {S T U C : Finset V}
  {L : V → Finset Ink} {x y z b : V} {c : Ink}

structure Attached (G : SimpleGraph V) (S C : Finset V) (b : V) : Prop where
  inside : C ⊆ S
  anchor : b ∈ S
  outside : b ∉ C
  live : C.Nonempty
  boundary : ∀ ⦃v w⦄, v ∈ C → w ∈ S → G.Adj v w → w ∈ C ∨ w = b

structure Last (G : SimpleGraph V) (S C : Finset V) (b : V) : Prop
    extends Attached G S C b where
  least : ∀ ⦃T a⦄, Attached G S T a → T ⊆ C → C ⊆ T

theorem select (size : 1 < S.card) (G : SimpleGraph V) :
    ∃ C b, Last G S C b := by
  obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp size
  have start : Attached G S (S.erase j) j := by
    refine ⟨Finset.erase_subset _ _,hj,Finset.notMem_erase _ _,
      ⟨i,Finset.mem_erase.mpr ⟨d,hi⟩⟩,?_⟩
    intro v w _ hw _
    exact (eq_or_ne w j).symm.imp_left fun ne => Finset.mem_erase.mpr ⟨ne,hw⟩
  let choices := S.powerset.filter fun T => ∃ a, Attached G S T a
  have mem (T) : T ∈ choices ↔ ∃ a, Attached G S T a := by
    rw [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨And.right,fun h => ⟨h.choose_spec.inside,h⟩⟩
  obtain ⟨C,m,least⟩ := choices.exists_min_image Finset.card
    ⟨_,(mem _).mpr ⟨j,start⟩⟩
  obtain ⟨b,h⟩ := (mem C).mp m
  exact ⟨C,b,h,fun _ _ a sub => (Finset.eq_of_subset_of_card_le sub
    (least _ ((mem _).mpr ⟨_,a⟩))).symm.subset⟩

theorem no_separation (endpiece : Last G S C b) (P : V → Prop)
    (hx : x ∈ C) (hx' : ¬P x) (hb : ¬P b)
    (step : ∀ ⦃u v⦄, u ∈ C → v ∈ S → P u → G.Adj u v → v = x ∨ P v)
    (hy : y ∈ C) (good : P y) : False := by
  have part : Attached G S (C.filter P) x := by
    refine ⟨(Finset.filter_subset _ _).trans endpiece.inside,endpiece.inside hx,
      fun h => hx' (Finset.mem_filter.mp h).2,⟨y,Finset.mem_filter.mpr ⟨hy,good⟩⟩,?_⟩
    intro v w hv hw e
    obtain ⟨m,p⟩ := Finset.mem_filter.mp hv
    rcases step m hw p e with d|a
    · exact .inr d
    rcases endpiece.boundary m hw e with h|rfl
    · exact .inl (Finset.mem_filter.mpr ⟨h,a⟩)
    exact (hb a).elim
  exact part.outside (endpiece.least part (Finset.filter_subset _ _) hx)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
