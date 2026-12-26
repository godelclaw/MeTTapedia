import MettapediaFourColor.LocalPortBridgeChoice

/-!
# One alternating circuit introduces the required omission

At a changed vertex there is one disappearing edge and one arriving
edge. With cubicity, two incident edges cannot both disappear. Exchange
only the component through the middle edge, leaving every other
component of the change untouched.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation Barrier
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {K A B C L F H : SimpleGraph V} {w : Fin 6 ↪ V}
  {S T : V → Prop} {x y i j k : V}

def OneCircuit (A C : SimpleGraph V) (x y : V) :=
  (A \ C).Adj x y ∧
  ∀ ⦃i j⦄, (diff A C).Adj i j →
    (diff A C).Reachable x i ∧ (∃! k, (A \ C).Adj i k) ∧ (∃! k, (C \ A).Adj i k)

theorem stay {i : V} (p : (diff A B).Reachable x i) :
    (diff A (Cut.sew ((diff A B).Reachable x) B A)).Reachable x i := by
  rw [reachable_iff_reflTransGen] at p
  induction p with
  | refl => exact .refl _
  | @tail j k r e ih =>
    exact ih.trans (Adj.reachable ((component A B x).change.mpr
      ⟨by rwa [reachable_iff_reflTransGen],e⟩))

variable [Fintype V] [DecidableRel K.Adj] (g : Geometry K)

omit [DecidableRel K.Adj] in
theorem Cover.balance (a : Cover K A w) (b : Cover K B w) (v : V) :
    (A \ B).degree v = (B \ A).degree v := by
  classical
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
    neighborFinset_sdiff,neighborFinset_sdiff,Finset.card_sdiff,Finset.card_sdiff,
    Finset.inter_comm,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,a.deg,b.deg]

include g in
theorem Cover.one (a : Cover K A w) (b : Cover K B w) (e : (diff A B).Adj i j) :
    ∃! k, (A \ B).Adj i k := by
  classical
  have bal := a.balance b i
  have pos : 0 < (A \ B).degree i := by
    rcases e with f|f
    · exact (degree_pos_iff_exists_adj _ _).mpr ⟨j,f⟩
    rw [bal]
    exact (degree_pos_iff_exists_adj _ _).mpr ⟨j,f⟩
  have live : 0 < B.degree i := by
    rw [bal] at pos
    obtain ⟨k,h⟩ := (degree_pos_iff_exists_adj _ _).mp pos
    exact (degree_pos_iff_exists_adj _ _).mpr ⟨k,h.1⟩
  have two : B.degree i = 2 := by
    rw [b.deg] at live ⊢
    by_cases q : i = w 0 ∨ i = w 5 <;> simp only [q,↓reduceIte] at live ⊢
    exact absurd live (lt_irrefl _)
  have incl : B.neighborFinset i ⊆ K.neighborFinset i := by
    intro v h
    exact (mem_neighborFinset _ _ _).mpr (b.inside ((mem_neighborFinset _ _ _).mp h))
  have small : (A \ B).neighborFinset i ⊆ K.neighborFinset i \ B.neighborFinset i := by
    rw [neighborFinset_sdiff]
    apply Finset.sdiff_subset_sdiff
    · intro v h
      exact (mem_neighborFinset _ _ _).mpr (a.inside ((mem_neighborFinset _ _ _).mp h))
    exact Finset.Subset.refl _
  have bound := Finset.card_le_card small
  rw [Finset.card_sdiff_of_subset incl,Barrier.degree g,
    card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,two] at bound
  apply degree_eq_one_iff_existsUnique_adj.mp
  omega

include g in
theorem Cover.single (a : Cover K A w) (b : Cover K B w) (e : A.Adj x y) (f : ¬ B.Adj x y) :
    OneCircuit A (Cut.sew ((diff A B).Reachable x) B A) x y := by
  have t := component A B x
  have m := a.mix b t
  refine ⟨⟨e,?_⟩,?_⟩
  · rw [t.incidence,ite_eq_left (Reachable.refl _)]
    exact f
  intro i j h
  have rev : (diff (Cut.sew ((diff A B).Reachable x) B A) A).Adj i j :=
    Or.symm h
  exact ⟨stay (t.change.mp h).1,a.one g m h,m.one g a rev⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
