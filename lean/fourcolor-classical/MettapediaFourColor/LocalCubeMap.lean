import Mettapedia.GraphTheory.FourColor.TwoSidedBridge
import MettapediaFourColor.LocalCubeCut
import Mettapedia.GraphTheory.FourColor.CubicDualInternalSixCondition
import Mettapedia.GraphTheory.FourColor.CubicGirth
import Mettapedia.GraphTheory.FourColor.GoertzelV24MinimalGraphBackedPresentation

/-! # The short-cut estimates hold on the graph of the supplied spherical rotation. -/
namespace FourColor.Augment.Local.Dod
open SimpleGraph Mettapedia.GraphTheory.FourColor TwoCellCycleObstruction
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24MinimalGraphBackedPresentation
open GoertzelV24OrbitFaceTwoSided GoertzelV24TwoEdgeCutMinimality GoertzelV24CubicSmallBoundaryCycle
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

theorem inj : Function.Injective source.endpoints := by
  intro i j e
  obtain ⟨a,p⟩ := source.dartsOn_nonempty i
  obtain ⟨b,q⟩ := source.dartsOn_nonempty j
  rw [source.endpoints_eq_pair_of_mem p,source.endpoints_eq_pair_of_mem q] at e
  have x : source.vertOf a ∈ ({source.vertOf b,source.vertOf (source.alpha b)} : Finset V) :=
    e ▸ (by simp : source.vertOf a ∈ ({source.vertOf a,source.vertOf (source.alpha a)} : Finset V))
  have y : source.vertOf (source.alpha a) ∈
      ({source.vertOf b,source.vertOf (source.alpha b)} : Finset V) :=
    e ▸ (by simp : source.vertOf (source.alpha a) ∈
      ({source.vertOf a,source.vertOf (source.alpha a)} : Finset V))
  simp only [Finset.mem_insert,Finset.mem_singleton] at x y
  rw [← source.mem_dartsOn.mp p,← source.mem_dartsOn.mp q]
  rcases x with x|x <;> rcases y with y|y
  · exact (source.no_self_loops a (x.trans y.symm)).elim
  · exact congrArg source.edgeOf (source_dart_unique a b x y)
  · have u := source_dart_unique a (source.alpha b) x (by rw [source.alpha_involutive]; exact y)
    exact (congrArg source.edgeOf u).trans (source.edge_alpha b)
  exact (source.no_self_loops a (x.trans y.symm)).elim

open GoertzelV24OrbitFaceCyclicOrder

theorem both : OrbitFacesTwoSided source := by
  have t : ∀ (d : source.D) (i : Fin 5), (source.phi ^ i.val) d ≠ source.alpha d := by
    decide +kernel
  intro d e
  have h : source.alpha d ∈ source.faceOrbit d := by
    rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,mem_orbitFaceDarts_iff]
    exact e.symm
  obtain ⟨i,u⟩ := faceOrbitDartAt_surjective source d ⟨_,h⟩
  exact t d ⟨i.val,by rw [← source_face_length d]; exact i.isLt⟩ (congrArg Subtype.val u)

abbrev data := graphData source inj

theorem embedded : BridgelessSphericalCubicMapData data.toRotationSystem := by
  let goal := fun t : DecidableRel graph.Adj =>
    letI : DecidableRel graph.Adj := t
    BridgelessSphericalCubicMapData data.toRotationSystem
  have e : (inferInstance : DecidableRel graph.Adj) = Classical.decRel _ := Subsingleton.elim _ _
  refine (congrArg goal e).mpr ?_
  exact graphData_bridgelessSphericalCubicMapData source inj
    ⟨source_spherical,source_connected,source_rotationCyclic,
      DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided _ both⟩

attribute [local instance] Classical.propDecidable

def flag (P : V → Prop) (i : V) : F2 := if P i then 1 else 0

theorem vertex_count (P : V → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = pop (flag P) + total (weight (flag P)) := by
  let l := corners ++ tiles.flatMap (fun u => [u.x,u.y])
  have a : l.Nodup := by decide +kernel
  have b : l.toFinset = Finset.univ := by decide +kernel
  have m (i : V) : bit (flag P i) = if P i then 1 else 0 := by
    by_cases h : P i <;> simp [h,bit,flag]
  rw [Finset.card_filter,← b,List.sum_toFinset _ a]
  simp only [l,corners,total,tiles,pop,weight,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,Nat.add_assoc,m]

theorem tiny (P : V → Prop) (E : Finset graph.edgeSet)
    (boundary : ∀ e, e ∈ E ↔ EdgeCrossesVertexSide graph P e) (l : E.card ≤ 5) :
    let small := fun A : Finset V => A.card ≤ 5 ∧ (E.card ≤ 4 → A.card ≤ 2)
    small (Finset.univ.filter P) ∨ small (Finset.univ.filter (fun i => ¬P i)) := by
  let C := E.image Subtype.val
  have z : C.card ≤ E.card := Finset.card_image_le
  have add {x y : V} (t : graph.Adj x y) (a : P x) (b : ¬P y) : s(x, y) ∈ C :=
    Finset.mem_image.mpr ⟨⟨s(x, y),t⟩,(boundary _).mpr ⟨x,y,by simp,by simp,a,b⟩,rfl⟩
  have use (Q : V → Prop) [DecidablePred Q] (u : ∀ x y, graph.Adj x y → Q x → ¬Q y → s(x, y) ∈ C)
      (k : pop (flag Q) ≤ 4) :
      (Finset.univ.filter Q).card ≤ 5 ∧ (E.card ≤ 4 → (Finset.univ.filter Q).card ≤ 2) := by
    rw [vertex_count]
    have r := shore (flag Q) C (by
      intro i j a b
      by_cases x : Q i <;> by_cases y : Q j
      · simp [flag,x,y] at b
      · exact u i j a x y
      · rw [Sym2.eq_swap]; exact u j i a.symm y x
      · simp [flag,x,y] at b) k (z.trans l)
    exact ⟨r.1,fun v => r.2 (z.trans v)⟩
  by_cases k : pop (flag P) ≤ 4
  · exact .inl (use P (fun _ _ => add) k)
  apply Or.inr
  refine use (fun i => ¬P i) ?_ ?_
  · intro i j t a b
    rw [Sym2.eq_swap]
    exact add t.symm (Classical.byContradiction b) a
  have e : pop (flag P) + pop (flag (fun i => ¬ P i)) = 8 := by
    unfold pop
    rw [← List.sum_map_add]
    have e (i : V) : bit (flag P i) + bit (flag (fun j => ¬ P j) i) = 1 := by
      by_cases h : P i <;> simp [h,flag,bit]
    simp [e,corners]
  omega

theorem three (P : V → Prop) (h : HasCycleOnSide graph P) :
    3 ≤ (Finset.univ.filter P).card := by
  obtain ⟨x,_,p,c,q⟩ := h
  have inj : Function.Injective (fun i : Fin p.length => p.getVert i.val) := by
    intro i j e
    exact Fin.ext (c.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt)
      (Nat.le_sub_one_of_lt j.isLt) e)
  have a := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.univ.filter P)
    (fun i : Fin p.length => p.getVert i.val)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,q _ (p.getVert_mem_support _)⟩)
    inj.injOn
  simp only [Finset.card_univ,Fintype.card_fin] at a
  exact c.three_le_length.trans a

theorem six : CubicDualInternallySixConnected graph := by
  constructor
  · apply cyclicallyFiveEdgeConnected_iff_noCyclicEdgeCutOfSizeAtMostFour.mpr
    rintro ⟨cut,l⟩
    rcases tiny _ _ cut.hcut_eq (l.trans (by decide)) with a|a
    · exact (three _ cut.hinside_cycle).not_gt (Nat.lt_succ_iff.mpr (a.2 l))
    have e : Finset.univ.filter (fun v => ¬ cut.side v) = Finset.univ.filter cut.compl.side := by
      ext; simp [SmallCyclicEdgeCut.compl]
    have y := a.2 l
    rw [e] at y
    exact (three _ cut.compl.hinside_cycle).not_gt (Nat.lt_succ_iff.mpr y)
  intro cut
  rcases tiny _ _ cut.hcut_eq cut.hcard_eq.le with a|a
  · exact .inl a.1
  have e : Finset.univ.filter (fun v => ¬ cut.side v) = exactCutVertexSide cut.compl := by
    ext; simp [ExactSizedCyclicEdgeCut.compl]
  exact .inr (e ▸ a.1)

theorem geometry : Geometry graph := by
  have reg := data.toRotationSystem_isCubic_iff.mp embedded.spherical.cubic
  have deg : graph.IsRegularOfDegree 3 :=
    fun i => (degree_instance_independent i _ _).trans (reg i)
  obtain ⟨tri,sq⟩ := PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive
    data deg six.1 (by decide)
  exact ⟨fun i => (degree_instance_independent i _ _).trans (reg i),
    fun {a b d} => tri a b d,
    fun {a b d e} ab bd de ea ne => Classical.byContradiction (sq a b d e ab bd de ea ne),
    source_connected,by decide⟩

end
end FourColor.Augment.Local.Dod
