import Mettapedia.GraphTheory.FourColor.PartialOpenTangleOccurrence
import Mettapedia.GraphTheory.FourColor.GoertzelV24CompositeSeamMultigraph
import Mettapedia.GraphTheory.FourColor.PortRoutedMatching
import Mettapedia.GraphTheory.FourColor.OpenTangleIsomorphism

/-! # Recorded paths in a partial embedded patch

The internal edges of the displayed patch form its recorded skeleton.
Their actual images connect every pair of boundary bases while avoiding
all candidate port edges, including wires that return to the patch.
-/

namespace Mettapedia.GraphTheory.FourColor.PartialOpenTanglePrimalFrame

open SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24CompositeSeamMultigraph GoertzelV24BoundaryEssentialGluing
open GoertzelV24BoundaryEssentialGluing.Multigraph
open GoertzelV24CanonicalHubCyclicity
open GoertzelV24RotationCutDartDecomposition
open PartialOpenTangleOccurrence

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V W I B : Type} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)
  (P : OpenTangleData W I B) (keep : V → Prop)
  (F : Frame P data.toRotationSystem keep)

def recorded (e : Sym2 V) : Prop := ∃ i : I, (F.raw (.inl i)).edge=e

theorem port_not_recorded (p : B) : ¬recorded data P keep F (F.raw (.inr p)).edge := by
  rintro ⟨i,eq⟩
  rcases (dart_edge_eq_iff _ _).mp eq with same|same
  · cases F.raw_injective same
  · have reverse : F.raw (.inl (P.interiorAlpha i))=F.raw (.inr p) := by
      rw [F.raw_alpha]
      change (F.raw (.inl i)).symm=F.raw (.inr p)
      exact (congrArg Dart.symm same).trans (Dart.symm_symm _)
    cases F.raw_injective reverse

def graph : SimpleGraph W where
  Adj a b := ∃ i : I, P.interiorVert i=a ∧ P.interiorVert (P.interiorAlpha i)=b
  symm := ⟨by
    rintro a b ⟨i,eq,opposite⟩
    exact ⟨P.interiorAlpha i,opposite,by rw [P.interiorAlpha_involutive]; exact eq⟩⟩
  loopless := ⟨by
    rintro a ⟨i,eq,opposite⟩
    exact P.interior_no_self_loops i (eq.trans opposite.symm)⟩

def hom : graph P →g G where
  toFun w := (F.vertex w).val
  map_rel' := by
    rintro a b ⟨i,eq,opposite⟩
    have fst : (F.raw (.inl i)).fst=(F.vertex a).val := (F.vert _).symm.trans (congrArg (fun w => (F.vertex w).val) eq)
    have snd : (F.raw (.inl i)).snd=(F.vertex b).val := by
      have v := (F.vert (.inl (P.interiorAlpha i))).symm
      change (F.raw (.inl (P.interiorAlpha i))).fst=(F.vertex (P.interiorVert (P.interiorAlpha i))).val at v
      rw [F.raw_alpha] at v
      exact v.trans (congrArg (fun w => (F.vertex w).val) opposite)
    simpa only [fst,snd] using (F.raw (.inl i)).adj

theorem hom_injective : Function.Injective (hom data P keep F) :=
  Subtype.val_injective.comp F.vertex.injective

theorem edge_recorded {a b : W} (ab : (graph P).Adj a b) :
    recorded data P keep F (s((hom data P keep F) a,(hom data P keep F) b)) := by
  obtain ⟨i,eq,opposite⟩ := ab
  refine ⟨i,?_⟩
  change s((F.raw (.inl i)).fst,(F.raw (.inl i)).snd)=s((hom data P keep F) a,(hom data P keep F) b)
  apply congrArg₂ (fun a b : V => s(a,b))
  · exact (F.vert _).symm.trans (congrArg (fun w => (F.vertex w).val) eq)
  · have v := (F.vert (.inl (P.interiorAlpha i))).symm
    change (F.raw (.inl (P.interiorAlpha i))).fst=(F.vertex (P.interiorVert (P.interiorAlpha i))).val at v
    rw [F.raw_alpha] at v
    exact v.trans (congrArg (fun w => (F.vertex w).val) opposite)

theorem mapped_edges_recorded {a b : W} (path : (graph P).Walk a b) :
    ∀ e∈(path.map (hom data P keep F)).edges, recorded data P keep F e := by
  induction path with
  | nil => simp
  | @cons a b c ab path ih =>
    intro e he
    simp only [Walk.map_cons,Walk.edges_cons,List.mem_cons] at he
    rcases he with rfl|he
    · exact edge_recorded data P keep F ab
    · exact ih e he

theorem reachable (connected : (sideMultigraph P).Connected) (a b : W) :
    (graph P).Reachable a b := by
  have reach := connected a b
  induction reach with
  | refl => exact .refl _
  | @tail v w _ step ih =>
    obtain ⟨i,first,second⟩ := exists_interiorDart_of_sideStep P step
    exact ih.trans ((show (graph P).Adj v w from ⟨i,first,second⟩).reachable)

theorem inside_paths (connected : (sideMultigraph P).Connected) (p q : B) :
    ∃ path : G.Walk (F.raw (.inr p)).fst (F.raw (.inr q)).fst,
      path.IsTrail ∧ ∀ e∈path.edges, recorded data P keep F e := by
  obtain ⟨path,hp⟩ := (reachable P connected (P.boundaryVert p) (P.boundaryVert q)).exists_isPath
  refine ⟨(path.map (hom data P keep F)).copy (F.vert (.inr p)) (F.vert (.inr q)),?_,?_⟩
  · simpa only [Walk.isTrail_copy] using
      (Walk.map_isPath_of_injective (hom_injective data P keep F) hp).isTrail
  · simpa only [Walk.edges_copy] using mapped_edges_recorded data P keep F path

end
end Mettapedia.GraphTheory.FourColor.PartialOpenTanglePrimalFrame
