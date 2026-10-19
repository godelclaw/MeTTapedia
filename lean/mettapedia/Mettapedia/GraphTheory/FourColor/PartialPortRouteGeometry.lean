import Mettapedia.GraphTheory.FourColor.PartialOpenTanglePrimalFrame
import Mettapedia.GraphTheory.FourColor.ComplementaryShoreKempeNoncrossing

/-! # Actual routes across exposed ports and direct retained wires

All candidate port edges avoid the recorded skeleton. A crossing port
joins to an actual walk in the complementary shore; a returning port is
one direct edge. Both constructions retain their full ambient edge lists.
-/

namespace Mettapedia.GraphTheory.FourColor.PartialPortRouteGeometry

open SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24FaceDualConnectedness
open GoertzelV24CyclicBoundaryClosure
open PartialOpenTangleOccurrence PartialOpenTanglePrimalFrame

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V W I B : Type} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)
  (P : OpenTangleData W I B) (keep : V → Prop)
  (F : Frame P data.toRotationSystem keep)

abbrev Exposed {data : Data G} {P : OpenTangleData W I B} {keep : V → Prop}
    (F : Frame P data.toRotationSystem keep) := {p : B // ¬F.internalReturn p}
abbrev Outside := fun v => ¬keep v

def order : Exposed F ≃ BoundaryDart data.toRotationSystem (Outside keep) :=
  F.exposed.trans (ComplementaryShoreKempeNoncrossing.opposite data keep)

@[simp] theorem order_read (p : Exposed F) :
    (order data P keep F p).val.val=(F.raw (.inr p.val)).symm := rfl

def outsideVertex {data : Data G} {P : OpenTangleData W I B} {keep : V → Prop}
    (F : Frame P data.toRotationSystem keep) (p : Exposed F) : {v // Outside keep v} :=
  ⟨(F.raw (.inr p.val)).snd,p.property⟩

@[simp] theorem single_edges (d : G.Dart) : d.adj.toWalk.edges=[d.edge] := rfl

theorem port_edge_eq (p q : B) :
    (F.raw (.inr q)).edge=(F.raw (.inr p)).edge ↔
      q=p ∨ (F.internalReturn p ∧ q=F.wireMate p) := by
  constructor
  · intro same
    rcases (dart_edge_eq_iff _ _).mp same with eq|eq
    · exact Or.inl (Sum.inr.inj (F.raw_injective eq))
    · have internal : F.internalReturn p := by
        unfold Frame.internalReturn
        change keep (F.raw (.inr p)).symm.fst
        rw [← eq]
        exact (F.darts (.inr q)).property
      apply Or.inr
      refine ⟨internal,Sum.inr.inj (F.raw_injective ?_)⟩
      exact eq.trans (F.wireMate_eq p internal).symm
  · rintro (rfl|⟨internal,rfl⟩)
    · rfl
    · rw [F.wireMate_eq p internal]
      exact Dart.edge_symm _

theorem external_edge_eq (p : Exposed F) (q : B) :
    (F.raw (.inr q)).edge=(F.raw (.inr p.val)).edge ↔ q=p.val := by
  rw [port_edge_eq data P keep F]
  simp only [p.property,false_and,or_false]

theorem kept_edge_not_outside {a b : {v // Outside keep v}}
    (walk : (SideGraph G (Outside keep)).Walk a b) (d : G.Dart) (kept : keep d.fst) :
    d.edge∉(sideWalkToAmbient G (Outside keep) walk).edges := by
  intro member
  simp only [sideWalkToAmbient,Walk.edges_copy,Walk.edges_map] at member
  obtain ⟨edge,_,same⟩ := List.mem_map.mp member
  have vertex : d.fst∈edge.map (sideGraphHom G (Outside keep)) := by
    rw [same]
    exact Sym2.mem_mk_left _ _
  obtain ⟨v,_,eq⟩ := Sym2.mem_map.mp vertex
  apply v.property
  change v.val=d.fst at eq
  rw [eq]
  exact kept

def returnPath (p q : Exposed F)
    (walk : (SideGraph G (Outside keep)).Walk (outsideVertex F p) (outsideVertex F q)) :
    G.Walk (F.raw (.inr p.val)).fst (F.raw (.inr q.val)).fst :=
  (F.raw (.inr p.val)).adj.toWalk.append
    ((sideWalkToAmbient G (Outside keep) walk).append (F.raw (.inr q.val)).adj.toWalk.reverse)

theorem returnPath_ports (p q : Exposed F)
    (walk : (SideGraph G (Outside keep)).Walk (outsideVertex F p) (outsideVertex F q)) (r : B) :
    (F.raw (.inr r)).edge∈(returnPath data P keep F p q walk).edges ↔ r=p.val ∨ r=q.val := by
  simp only [returnPath,Walk.edges_append,Walk.edges_reverse,List.mem_append,
    single_edges,List.mem_singleton,List.reverse_singleton]
  have noMiddle := kept_edge_not_outside keep walk (F.raw (.inr r))
    (F.darts (.inr r)).property
  simp only [noMiddle,false_or,external_edge_eq data P keep F]

theorem returnPath_trail (p q : Exposed F) (ne : p≠q)
    (walk : (SideGraph G (Outside keep)).Walk (outsideVertex F p) (outsideVertex F q))
    (trail : walk.IsTrail) : (returnPath data P keep F p q walk).IsTrail := by
  have portFree (r : B) : (F.raw (.inr r)).edge∉(sideWalkToAmbient G (Outside keep) walk).edges :=
    kept_edge_not_outside keep walk _ (F.darts (.inr r)).property
  have edgeNe : (F.raw (.inr p.val)).edge≠(F.raw (.inr q.val)).edge := by
    intro eq
    exact ne (Subtype.ext ((external_edge_eq data P keep F q p.val).mp eq))
  rw [returnPath,Walk.isTrail_append,Walk.isTrail_append]
  refine ⟨(Walk.IsPath.of_adj _).isTrail,⟨sideWalkToAmbient_isTrail _ trail,
    (Walk.IsPath.of_adj _).reverse.isTrail,?_⟩,?_⟩
  · rw [List.disjoint_left]
    intro e he hb
    simp only [Walk.edges_reverse,single_edges,List.reverse_singleton,List.mem_singleton] at hb
    exact portFree q.val (hb ▸ he)
  · simp only [single_edges,Walk.edges_append,Walk.edges_reverse,
      List.reverse_singleton,List.singleton_disjoint,List.mem_append,List.mem_singleton]
    exact fun h => h.elim (portFree p.val) edgeNe

theorem returnPath_unrecorded (p q : Exposed F)
    (walk : (SideGraph G (Outside keep)).Walk (outsideVertex F p) (outsideVertex F q)) :
    ∀ e∈(returnPath data P keep F p q walk).edges, ¬recorded data P keep F e := by
  intro e member
  simp only [returnPath,Walk.edges_append,Walk.edges_reverse,List.mem_append,
    single_edges,List.mem_singleton,List.reverse_singleton] at member
  rcases member with rfl|member|rfl
  · exact port_not_recorded data P keep F p.val
  · rintro ⟨i,eq⟩
    exact kept_edge_not_outside keep walk (F.raw (.inl i))
      (F.darts (.inl i)).property (eq.symm ▸ member)
  · exact port_not_recorded data P keep F q.val

theorem wirePath_ports (p : B) (internal : F.internalReturn p) (q : B) :
    (F.raw (.inr q)).edge∈(F.raw (.inr p)).adj.toWalk.edges ↔ q=p ∨ q=F.wireMate p := by
  change (F.raw (.inr q)).edge∈[(F.raw (.inr p)).edge] ↔ _
  simp only [List.mem_singleton,port_edge_eq data P keep F,internal,true_and]

end
end Mettapedia.GraphTheory.FourColor.PartialPortRouteGeometry
