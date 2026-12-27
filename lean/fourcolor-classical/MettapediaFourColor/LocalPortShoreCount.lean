import MettapediaFourColor.LocalPortSpreadSupply

/-!
# A signed incidence law for a piece of a directed shore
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

/-- Only the edges of H need to stay inside the piece until they leave R. -/
def Sealed (H : SimpleGraph V) (R S : Finset V) : Prop :=
  S ⊆ R ∧ ∀ ⦃i j⦄, H.Adj i j → i ∈ S → j ∈ R → j ∈ S

omit [Fintype V] [DecidableEq V] in
theorem whole (H : SimpleGraph V) (R : Finset V) : Sealed H R R :=
  ⟨Finset.Subset.refl _,fun _ _ _ _ j => j⟩

omit [Fintype V] [DecidableEq V] in
theorem restrict (u : Sealed H R S) (sub : M ≤ H) : Sealed M R S :=
  ⟨u.1,fun _ _ e => u.2 (sub e)⟩

def ports (H : SimpleGraph V) (S : Finset V) := cost H S

def touches (H : SimpleGraph V) (p : V → F2) (a : F2) (S : Finset V) :=
  ((plus p a S).filter fun i => ¬Free (req H p) i).card

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem inward (w : Wall G p a R) (u : Sealed H R S) (sub : H ≤ G)
    {i j : V} (h : i ∈ minus p a S) (e : H.Adj i j) : j ∈ plus p a S := by
  obtain ⟨v,k⟩ := Finset.mem_filter.mp h
  have b := Finset.mem_filter.mp (w.target (Finset.mem_filter.mpr ⟨u.1 v,k⟩) (sub e))
  exact Finset.mem_filter.mpr ⟨u.2 e v b.1,b.2⟩

def incident (H : SimpleGraph V) (S : Finset V) := ∑ i ∈ S, (H.neighborFinset i).card

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem entering (w : Wall G p a R) (u : Sealed H R S) (sub : H ≤ G) :
    (∑ i ∈ plus p a S, ∑ j ∈ minus p a S, if H.Adj i j then 1 else 0 : ℕ) =
    incident H (minus p a S) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [tally]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,mem_neighborFinset]
  exact ⟨fun h => h.2.symm,fun e => ⟨inward w u sub hj e,e.symm⟩⟩

omit [DecidableRel G.Adj] in
theorem row (w : Wall G p a R) (u : Sealed H R S) (sub : H ≤ G) (h : Good G p)
    {i : V} (hi : i ∈ plus p a S) :
    (H.neighborFinset i).card =
      (∑ j ∈ minus p a S, if H.Adj i j then 1 else 0 : ℕ) +
      (H.neighborFinset i \ S).card + if ¬Free (req H p) i then 1 else 0 := by
  obtain ⟨r,k⟩ := Finset.mem_filter.mp hi
  have fixed (j : V) (e : (req H p).Adj i j) : j ∈ S := by
    have ne : j ∉ loose G p := fun f => avail.mp f i ⟨(sub e.1).symm,e.2.symm⟩
    exact u.2 e.1 r ((w.fixed _ ne).mpr (e.2.symm.trans k))
  have one : ((H.neighborFinset i ∩ S).filter fun j => p j = a).card =
      if ¬Free (req H p) i then 1 else 0 := by
    split
    · rename_i n
      obtain ⟨j,e⟩ := not_forall_not.mp n
      apply Finset.card_eq_one.mpr
      refine ⟨j,?_⟩
      ext l
      rw [Finset.mem_filter,Finset.mem_inter,mem_neighborFinset,Finset.mem_singleton]
      exact ⟨fun b => h.unique (show (req G p).Adj i l from
        ⟨sub b.1.1,k.trans b.2.symm⟩) ⟨sub e.1,e.2⟩,
        fun z => z.symm ▸ ⟨⟨e.1,fixed j e⟩,e.2.symm.trans k⟩⟩
    rename_i n
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j b
    rw [Finset.mem_filter,Finset.mem_inter,mem_neighborFinset] at b
    exact n fun f => f j ⟨b.1.1,k.trans b.2.symm⟩
  have sides := Finset.card_filter_add_card_filter_not (s := H.neighborFinset i ∩ S)
    (fun j => p j = a)
  have cut := Finset.card_inter_add_card_sdiff (H.neighborFinset i) S
  have eq : ((H.neighborFinset i ∩ S).filter fun j => ¬p j = a) =
      (minus p a S).filter (H.Adj i) := by
    ext; simp [minus,and_assoc,and_comm,and_left_comm]
  rw [eq] at sides
  rw [tally,← one]
  omega

omit [DecidableRel G.Adj] in
theorem count (w : Wall G p a R) (u : Sealed H R S) (sub : H ≤ G) (h : Good G p) :
    incident H (plus p a S) =
      incident H (minus p a S) + ports H S + touches H p a S := by
  have crossing : ports H S = ∑ i ∈ plus p a S, (H.neighborFinset i \ S).card := by
    rw [ports,sum_exits]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi n
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j b
    rw [Finset.mem_sdiff,mem_neighborFinset] at b
    exact n (Finset.mem_filter.mpr
      ⟨hi,w.out _ _ (sub b.1) (u.1 hi) (fun k => b.2 (u.2 b.1 hi k))⟩)
  rw [← entering w u sub,crossing,touches,← tally,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ m => row w u sub h m

end Shore

end
end FourColor.Augment.Local.Port.Height
