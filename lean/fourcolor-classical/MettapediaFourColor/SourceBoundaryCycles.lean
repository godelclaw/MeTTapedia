import MettapediaFourColor.SourceBoundaryBalance
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# A source frontier with unique exits is a union of actual cycles

The boundary graph retains the original vertices and edges. Balance and
unique incoming and outgoing exits give precisely two neighbours at each
nonisolated vertex. No global connectivity of the frontier is assumed.
-/
namespace FourColor.SourceBoundaryCycles

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (faces : Finset (OrbitFace rotation.toRotationSystem))

local notation "B" => SourceFaceFrontier.exits rotation faces

def graph : SimpleGraph V where
  Adj u v := ∃ d ∈ B, (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u)
  symm := ⟨by
    rintro u v ⟨d,member,edge⟩
    exact ⟨d,member,edge.symm⟩⟩
  loopless := ⟨by
    rintro v ⟨d,_,edge⟩
    rcases edge with ⟨first,last⟩ | ⟨last,first⟩
    · exact d.adj.ne (first.trans last.symm)
    · exact d.adj.ne (last.trans first.symm)⟩

theorem backing : graph rotation faces ≤ G := by
  rintro u v ⟨d,_,edge⟩
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact d.adj
  · exact d.adj.symm

theorem edge_mem (d : G.Dart) :
    (graph rotation faces).Adj d.fst d.snd ↔ d ∈ B ∨ d.symm ∈ B := by
  constructor
  · rintro ⟨e,member,edge⟩
    rcases edge with ⟨first,last⟩ | ⟨last,first⟩
    · have same : e = d := SimpleGraph.Dart.ext _ _ (Prod.ext first last)
      exact Or.inl (same ▸ member)
    · have same : e = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext last first)
      exact Or.inr (same ▸ member)
  · rintro (member | member)
    · exact ⟨d,member,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨d.symm,member,Or.inr ⟨rfl,rfl⟩⟩

theorem reverse_not_mem (d : G.Dart) (member : d ∈ B) : d.symm ∉ B := by
  intro other
  have selected := (Finset.mem_filter.mp member).2.1
  have unselected := (Finset.mem_filter.mp other).2.2
  exact unselected (by simpa only [SimpleGraph.Dart.symm_symm] using selected)

theorem isCycles
    (outUnique : Set.InjOn (fun d : G.Dart => d.fst) B)
    (inUnique : Set.InjOn (fun d : G.Dart => d.snd) B) :
    (graph rotation faces).IsCycles := by
  intro v incident
  obtain ⟨w,d,member,edge⟩ := incident
  have someOutgoing : (SourceBoundaryBalance.outgoing rotation faces v).Nonempty := by
    rcases edge with ⟨source,_⟩ | ⟨_,target⟩
    · exact ⟨d,Finset.mem_filter.mpr ⟨member,source⟩⟩
    · have incoming : (SourceBoundaryBalance.incoming rotation faces v).Nonempty :=
        ⟨d,Finset.mem_filter.mpr ⟨member,target⟩⟩
      apply Finset.card_pos.mp
      rw [SourceBoundaryBalance.balance]
      exact Finset.card_pos.mpr incoming
  obtain ⟨a,atA⟩ := someOutgoing
  obtain ⟨memberA,sourceA⟩ := Finset.mem_filter.mp atA
  have someIncoming : (SourceBoundaryBalance.incoming rotation faces v).Nonempty := by
    apply Finset.card_pos.mp
    rw [← SourceBoundaryBalance.balance]
    exact Finset.card_pos.mpr ⟨a,atA⟩
  obtain ⟨b,atB⟩ := someIncoming
  obtain ⟨memberB,targetB⟩ := Finset.mem_filter.mp atB
  have distinct : a.snd ≠ b.fst := by
    intro same
    have opposite : b = a.symm :=
      SimpleGraph.Dart.ext _ _ (Prod.ext same.symm (targetB.trans sourceA.symm))
    exact reverse_not_mem rotation faces a memberA (opposite ▸ memberB)
  have neighbours : (graph rotation faces).neighborSet v = {a.snd,b.fst} := by
    ext x
    constructor
    · rintro ⟨e,selected,edge⟩
      rcases edge with ⟨source,target⟩ | ⟨target,source⟩
      · have equal := outUnique selected memberA (source.trans sourceA.symm)
        exact Set.mem_insert_iff.mpr
          (Or.inl (target.symm.trans (congrArg (fun z : G.Dart => z.snd) equal)))
      · have equal := inUnique selected memberB (source.trans targetB.symm)
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr
          (target.symm.trans (congrArg (fun z : G.Dart => z.fst) equal))))
    · intro member
      rcases Set.mem_insert_iff.mp member with first | second
      · exact ⟨a,memberA,Or.inl ⟨sourceA,first.symm⟩⟩
      · exact ⟨b,memberB,Or.inr ⟨(Set.mem_singleton_iff.mp second).symm,targetB⟩⟩
  rw [neighbours]
  exact Set.ncard_pair distinct

theorem length {v : V} (p : G.Walk v v) (trail : p.IsTrail)
    (complete : ∀ d : G.Dart, d.edge ∈ p.edges ↔ d ∈ B ∨ d.symm ∈ B) :
    p.length = (SourceFaceFrontier.exits rotation faces).card := by
  have injective : Set.InjOn (fun d : G.Dart => d.edge) B := by
    intro a first b second same
    rcases (SimpleGraph.dart_edge_eq_iff a b).mp same with forward | reverse
    · exact forward
    · exact (reverse_not_mem rotation faces b second (reverse ▸ first)).elim
  have count : (B).card = p.edges.toFinset.card := by
    apply Finset.card_bij (fun d _ => d.edge)
    · intro d member
      exact List.mem_toFinset.mpr ((complete d).mpr (Or.inl member))
    · intro a first b second same
      exact injective first second same
    · intro edge member
      have onWalk := List.mem_toFinset.mp member
      rw [p.edges_eq_map_darts] at onWalk
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp onWalk
      rcases (complete d).mp (List.mem_toFinset.mp member) with forward | reverse
      · exact ⟨d,forward,rfl⟩
      · exact ⟨d.symm,reverse,SimpleGraph.Dart.edge_symm d⟩
  rw [List.toFinset_card_of_nodup trail.edges_nodup,SimpleGraph.Walk.length_edges] at count
  exact count.symm

end
end FourColor.SourceBoundaryCycles
