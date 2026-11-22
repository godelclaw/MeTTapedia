import MettapediaFourColor.TwoTipIndependentCoreDegree
import MettapediaFourColor.TwoTipIndependentAnchorDegree
import MettapediaFourColor.NativeLowDegreeOddBudget
import MettapediaFourColor.NativeQuotientSimpleCore
import MettapediaFourColor.NativeNormalizedLabels

/-!
# The independent-hat quotient supplies the native degree budget

The connected cluster and complement give a faithful spherical carrier.
Its normal form has at most eighteen core darts and six distinct low
neighbours. Euler bounds the odd noncore resource by twelve. Exterior
degree changes occur only next to the core, and all off-core edges retain
their original dart identities.
-/
namespace FourColor.TwoTipIndependentNormalForm

open SimpleGraph Equiv Hypermap Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness EulerianSphere
open ReferenceRotationRealization
open TwoTipHatChordSupply (rim NoFour)
open TwoTipOuterIncidence (circuit extraAt tip incidentAfter)
open TwoTipIndependentCluster (cluster Independent anchor evenIndex)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G) (noFour : NoFour N)
  (distinct : extraAt N 0 ≠ extraAt N (tip N)) (independent : Independent N)

local notation "R" => N.rotation
local notation "T" => TwoTipFourRecognition.triangular N
local notation "U" => cluster N
local notation "hub" => N.d.fst
local notation "P" => circuit N
local notation "Q" => SingleClusterQuotient.quotient U
abbrev graph := SingleClusterQuotient.source U G
abbrev Form := SingleClusterFacialNormalization.Form R T U

include noFour distinct independent in
theorem supplied : Nonempty ((graph N).Coloring Color) ∨ Nonempty (Form N) :=
  SingleClusterFacialNormalization.supplied R T N.sphere U
    (TwoTipIndependentCluster.inside_connected N)
    (TwoTipIndependentCluster.outside_connected N noFour distinct independent)
    (TwoTipIndependentCluster.crosses N noFour distinct)

include noFour distinct independent in
theorem faithful : ∀ a b : SingleClusterFacialNormalization.Dart (G := G) U,
    (SingleClusterFacialNormalization.carrier R T U).CNode a b ↔ Q a.val.fst = Q b.val.fst :=
  (SingleClusterCarrier.planar_and_faithful R T N.sphere U
  (TwoTipIndependentCluster.inside_connected N)
  (TwoTipIndependentCluster.outside_connected N noFour distinct independent)
  (TwoTipIndependentCluster.crosses N noFour distinct)).2

variable (F : Form N)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

abbrev map (outer : F.Dart) := NativeTriangularRealization.rotation F.toForm outer
abbrev labels := NativeNormalizedLabels.vertices F.toForm (faithful N noFour distinct independent)
abbrev core := (labels N noFour distinct independent F).symm none
abbrev port (v : ↥(Uᶜ)) := (labels N noFour distinct independent F).symm (some v)

local notation "L" => labels N noFour distinct independent F
local notation "c" => core N noFour distinct independent F
local notation "W" => port N noFour distinct independent F

theorem geometry (outer : F.Dart) : Geometry (map N F outer) :=
  NativeTriangularRealization.geometry F.toForm outer

private theorem at_core : L c = none := (L).apply_symm_apply _

private theorem at_port (v : ↥(Uᶜ)) : L (W v) = Q v.val :=
  ((L).apply_symm_apply _).trans (SingleClusterQuotient.quotient_outside U v.property).symm

private theorem corner_label (outer : F.Dart) (d : F.Dart) :
    L ((map N F outer).vertOf d) = Q (F.projection d).val.fst := rfl

theorem degree_balance (outer : F.Dart) (v : ↥(Uᶜ)) :
    degree (map N F outer) (W v) +
      (SingleClusterFacialNormalization.digons R T U v.val).card = G.degree v.val := by
  obtain ⟨point,atPoint⟩ := Quotient.exists_rep (W v)
  change (map N F outer).vertOf point = W v at atPoint
  have read : Q (F.projection point).val.fst = Q v.val :=
    (corner_label N noFour distinct independent F outer point).symm.trans
      ((congrArg L atPoint).trans (at_port N noFour distinct independent F v))
  have count := SingleClusterFacialNormalization.degree_balance R T N.sphere U F
    (TwoTipIndependentCluster.inside_connected N)
    (TwoTipIndependentCluster.outside_connected N noFour distinct independent)
    (TwoTipIndependentCluster.crosses N noFour distinct) outer point v.val v.property read
  rw [atPoint] at count
  exact count

theorem core_bound (outer : F.Dart) : degree (map N F outer) c ≤ 18 := by
  obtain ⟨point,atPoint⟩ := F.onto none
  change SingleClusterFacialNormalization.label U (F.projection point) = none at atPoint
  have same : (map N F outer).vertOf point = c :=
    (L).injective ((corner_label N noFour distinct independent F outer point).trans
      (atPoint.trans (at_core N noFour distinct independent F).symm))
  have count := NativeFacialDegree.degree_count F (faithful N noFour distinct independent)
    outer point
  rw [same,atPoint] at count
  exact count.trans_le (TwoTipIndependentCoreDegree.triangle_budget N noFour distinct)

private theorem source_profile (v : ↥(Uᶜ)) : G.degree v.val = 5 ∨ G.degree v.val = 6 := by
  have away : v.val ≠ hub := fun same =>
    v.property (same.symm ▸ TwoTipIndependentCluster.hub_inside N)
  rw [G.degree_instance_independent v.val _ _]
  exact N.profile _ away

private theorem noncore (v : Orbit F.map.node) (different : v ≠ c) : ∃ w : ↥(Uᶜ), W w = v := by
  cases id : L v with
  | none => exact (different ((L).injective
      (id.trans (at_core N noFour distinct independent F).symm))).elim
  | some w => exact ⟨w,(L).injective (((L).apply_symm_apply _).trans id.symm)⟩

theorem upper (outer : F.Dart) (v : Orbit F.map.node) (different : v ≠ c) :
    degree (map N F outer) v ≤ 6 := by
  obtain ⟨w,rfl⟩ := noncore N noFour distinct independent F v different
  have account := degree_balance N noFour distinct independent F outer w
  rcases source_profile N w with five | six <;> omega

private theorem close (outer : F.Dart) (u : V) (inside : u ∈ U) (v : ↥(Uᶜ))
    (adj : G.Adj u v.val) : (rotationPrimalGraph (map N F outer)).Adj c (W v) := by
  have atU : Q u = none := SingleClusterQuotient.quotient_inside U inside
  have outside : Q v.val ≠ none := fun same =>
    v.property ((SingleClusterQuotient.quotient_none U _).mp same)
  apply (NativeNormalizedLabels.adjacency F.toForm (faithful N noFour distinct independent)
    outer _ _).mpr
  rw [at_core N noFour distinct independent F,at_port N noFour distinct independent F]
  exact atU ▸ SimpleGraph.map_adj_apply' adj (fun same => outside (same.symm.trans atU))

theorem remote (outer : F.Dart) (v : Orbit F.map.node) (different : v ≠ c)
    (far : ¬ (rotationPrimalGraph (map N F outer)).Adj c v) : 5 ≤ degree (map N F outer) v := by
  obtain ⟨w,rfl⟩ := noncore N noFour distinct independent F v different
  have noDigon : SingleClusterFacialNormalization.digons R T U w.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x member
    obtain ⟨shape,label⟩ := (Finset.mem_filter.mp member).2
    have live : Q w.val ≠ none := fun same => w.property
      ((SingleClusterQuotient.quotient_none U _).mp same)
    have same := SingleClusterQuotient.single U live label.symm
    have middle := SingleClusterFacialNormalization.digon_middle R T U x
      (by rw [← same]; exact w.property) shape
    have edge : G.Adj x.val.snd w.val := by rw [same]; exact x.val.adj.symm
    apply far (close N noFour distinct independent F outer x.val.snd ?_ w edge)
    exact (QuotientDigonDeletion.original_face_source R x.val) ▸ middle.1
  have account := degree_balance N noFour distinct independent F outer w
  rw [noDigon,Finset.card_empty,Nat.add_zero] at account
  rcases source_profile N w with five | six <;> omega

theorem away (outer : F.Dart) : NativeSimpleCore.Away (map N F outer) c := by
  have hubLabel : Q hub = none := SingleClusterQuotient.quotient_inside U
    (TwoTipIndependentCluster.hub_inside N)
  have single : CoreRemoteQuotient.SingleCore Q hub := by
    intro u v same
    rcases (SingleClusterQuotient.quotient_eq U).mp same with equal | both
    · exact Or.inl equal
    · exact Or.inr ((SingleClusterQuotient.quotient_inside U both.1).trans hubLabel.symm)
  apply NativeQuotientSimpleCore.supplied (map N F outer) G Q hub L c single (L).injective
    ((at_core N noFour distinct independent F).trans hubLabel.symm)
    (fun point => (F.projection point).val)
  · intro a b same
    exact F.injective (Subtype.ext same)
  · exact corner_label N noFour distinct independent F outer
  · intro point
    change Q (F.projection (F.map.edge point)).val.fst = Q (F.projection point).val.snd
    rw [F.edge_preserved]
    rfl

theorem anchor_low (outer : F.Dart) (i : Fin 6) :
    degree (map N F outer) (W (anchor N noFour distinct i)) ≤ 4 := by
  let v := anchor N noFour distinct i
  change degree (map N F outer) (W v) ≤ 4
  have count := degree_balance N noFour distinct independent F outer v
  have loss := TwoTipIndependentAnchorDegree.two_digons N noFour distinct (evenIndex i)
    (by simp [evenIndex])
  change 2 ≤ (SingleClusterFacialNormalization.digons R T U v.val).card at loss
  rcases source_profile N v with five | six <;> omega

theorem low (outer : F.Dart) : ∃ v, (rotationPrimalGraph (map N F outer)).Adj c v ∧
    degree (map N F outer) v ≤ 4 :=
  ⟨W (anchor N noFour distinct 0),close N noFour distinct independent F outer _
    (TwoTipIndependentCluster.rim_inside N (incidentAfter N 0)) _
    (TwoTipOuterIncidence.corner N 0).1,anchor_low N noFour distinct independent F outer 0⟩

theorem odd_budget (outer : F.Dart) :
    (NativeCoreParity.oddOutside (map N F outer) c).card ≤ 12 := by
  let points := fun i : Fin 6 => W (anchor N noFour distinct i)
  have injective : Function.Injective points := by
    intro i j same
    have values : anchor N noFour distinct i = anchor N noFour distinct j :=
      Option.some.inj ((L).symm.injective same)
    have index := TwoTipOuterIncidence.circuit_injective N noFour distinct
      (congrArg Subtype.val values)
    have numeric := congrArg Fin.val index
    apply Fin.ext
    change 2 * i.val = 2 * j.val at numeric
    omega
  let s := Finset.univ.image points
  have count : s.card = 6 := by
    rw [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]
  have distinctCore : c ∉ s := by
    rintro mem
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp mem
    have labelsEq := (L).symm.injective same
    contradiction
  have resource := NativeLowDegreeOddBudget.budget (map N F outer) (geometry N F outer) c
    (upper N noFour distinct independent F outer) s distinctCore (by
      intro u member
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
      exact anchor_low N noFour distinct independent F outer i)
  rw [count] at resource
  have bound := core_bound N noFour distinct independent F outer
  omega

theorem strict : Nat.card F.Dart < Nat.card G.Dart := by
  apply F.size_le.trans_lt (QuotientDartGeometry.strict_darts Q N.d ?_)
  exact (SingleClusterQuotient.quotient_inside U (TwoTipIndependentCluster.hub_inside N)).trans
    (SingleClusterQuotient.quotient_inside U (TwoTipIndependentCluster.rim_inside N 0)).symm

include noFour distinct independent in
theorem quotient_colour (outer : F.Dart)
    (colour : (rotationPrimalGraph (map N F outer)).Coloring Color) :
    Nonempty ((graph N).Coloring Color) := by
  have field := NativeTriangularRealization.graph_colouring F.toForm outer colour
  obtain ⟨whole,_⟩ := NativeDigonNormalization.reconstruct (graph N)
    (SingleClusterFacialNormalization.carrier R T U) (SingleClusterFacialNormalization.label U)
    F.toForm (fun a b same => (faithful N noFour distinct independent a b).mpr same) _ field
  exact ⟨whole⟩

end
end FourColor.TwoTipIndependentNormalForm
