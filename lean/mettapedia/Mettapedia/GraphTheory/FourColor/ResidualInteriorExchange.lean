import Mettapedia.GraphTheory.FourColor.FourPortInteriorReplacement
import Mettapedia.GraphTheory.FourColor.StoppedResidualRingOccurrence
import Mettapedia.GraphTheory.FourColor.StoppedRowResidualGeometry

/-! # An actual four-port change inside the residual cap

The complete stars at original vertices nine and ten realize the two-vertex
patch. Its alternative exchanges two original exterior attachments. The
complement remains connected by a decreasing rank on original incidences;
the replacement therefore preserves the spherical bridgeless cubic class.
The existing source colouring transports with all exterior values fixed.
The changed patch has equal size. A stopping-family consumer is separate.
-/

namespace Mettapedia.GraphTheory.FourColor.ResidualInteriorExchange

open CubicRotationByteCertificate StoppedRowCommandConsumers.Residual228
open GoertzelV24OpenTangleComposition OpenTangleData
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24DeletedRegionRotationSplice GoertzelV24VertexSideOpenTangle
open GoertzelV24ComplementaryShoreBoundaryOrder GoertzelV24FaceDualConnectedness
open GoertzelV24VertexSideReassembly
open GoertzelV24CompositeSeamMultigraph GoertzelV24BoundaryEssentialGluing
open GoertzelV24TwoEdgeCutMinimality FourPortCountRewire

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def deleted : Finset (Fin 228) := {9,10}
abbrev insideKeep := deletedSideKeep deleted
abbrev outsideKeep := deletedRegionKeep deleted

instance : DecidablePred insideKeep := fun v =>
  inferInstanceAs (Decidable (¬ v ∉ deleted))

instance : DecidablePred outsideKeep := fun v =>
  inferInstanceAs (Decidable (v ∉ deleted))

theorem inside_iff (v : Fin 228) : insideKeep v ↔ v = 9 ∨ v = 10 := by
  simp [insideKeep, deletedSideKeep, deletedRegionKeep, deleted]
  tauto

theorem outside_iff (v : Fin 228) : outsideKeep v ↔ v ≠ 9 ∧ v ≠ 10 := by
  simp [outsideKeep, deletedRegionKeep, deleted]

abbrev piece := FourPortInteriorReplacement.patch false

def rawVertex : Bool → Fin 228
  | false => 9
  | true => 10

def rawDart : FourPortInteriorReplacement.Dart → RS.D
  | .inl false => (9,2)
  | .inl true => (10,0)
  | .inr p => if p = 0 then (9,0) else if p = 1 then (9,1)
      else if p = 2 then (10,1) else (10,2)

def inverseVertex (v : Fin 228) : Bool := v = 10

def inverseDart (d : RS.D) : FourPortInteriorReplacement.Dart :=
  if d.1 = 9 then
    if d.2 = 0 then .inr 0 else if d.2 = 1 then .inr 1 else .inl false
  else if d.2 = 0 then .inl true else if d.2 = 1 then .inr 2 else .inr 3

theorem vertex_left : Function.LeftInverse inverseVertex rawVertex := by decide +kernel

theorem vertex_right : ∀ v : Fin 228, insideKeep v → rawVertex (inverseVertex v) = v := by
  decide +kernel

theorem vertex_inside : ∀ v, insideKeep (rawVertex v) := by decide +kernel

theorem dart_left : Function.LeftInverse inverseDart rawDart := by decide +kernel

theorem dart_right : ∀ d : RS.D, insideKeep (RS.vertOf d) → rawDart (inverseDart d) = d := by
  decide +kernel

theorem dart_inside : ∀ d, insideKeep (RS.vertOf (rawDart d)) := by decide +kernel

theorem incidence_checked :
    (∀ i, insideKeep (RS.vertOf (RS.alpha (rawDart (.inl i))))) ∧
      (∀ p : Fin 4, ¬ insideKeep (RS.vertOf (RS.alpha (rawDart (.inr p))))) ∧
      (∀ i, rawDart (.inl (piece.interiorAlpha i)) = RS.alpha (rawDart (.inl i))) ∧
      (∀ d, rawVertex (piece.vertOf d) = RS.vertOf (rawDart d)) ∧
      (∀ d, rawDart (piece.rho d) = RS.rho (rawDart d)) := by
  decide +kernel

def root : RetainedDart RS insideKeep := ⟨rawDart (.inr 0), dart_inside _⟩

/-- Only ranks affected by removing the two stars change. -/
def outsideRank (v : Fin 228) : Nat :=
  match v.val with
  | 110 => 6 | 114 => 8 | 115 => 7 | 190 => 15 | 192 => 14 | 197 => 13
  | 198 => 12 | 199 => 12 | 200 => 10 | 201 => 9 | 202 => 11 | 203 => 10
  | 204 => 11 | 205 => 7 | 206 => 8 | 207 => 9
  | _ => StoppedRowResidualGeometry.Source.rank v

def outsideSlot (v : Fin 228) : Fin 3 :=
  match v.val with
  | 79 => 2 | 110 => 1 | 112 => 2 | 194 => 2 | 199 => 1
  | 205 => 2 | 208 => 2 | 210 => 2 | 225 => 2
  | _ => StoppedRowResidualGeometry.Source.parentSlot v

theorem outside_parent_checked : ∀ v : Fin 228, outsideKeep v → v ≠ 0 →
    outsideKeep (RS.vertOf (RS.alpha (v,outsideSlot v))) ∧
      outsideRank (RS.vertOf (RS.alpha (v,outsideSlot v))) < outsideRank v := by
  decide +kernel

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false

def vertices : Bool ≃ {v : Fin 228 // insideKeep v} :=
  Equiv.ofBijective (fun v => ⟨rawVertex v,vertex_inside v⟩) ⟨by
    intro v w h
    exact vertex_left.injective (congrArg Subtype.val h), by
    intro v
    exact ⟨inverseVertex v.val,Subtype.ext (vertex_right v.val v.property)⟩⟩

def darts : FourPortInteriorReplacement.Dart ≃ RetainedDart RS insideKeep :=
  Equiv.ofBijective (fun d => ⟨rawDart d,dart_inside d⟩) ⟨by
    intro d e h
    exact dart_left.injective (congrArg Subtype.val h), by
    intro d
    exact ⟨inverseDart d.val,Subtype.ext (dart_right d.val d.property)⟩⟩

def occurrence : OpenTangleIsomorphism.Iso piece (ofVertexSide RS insideKeep root) :=
  OpenTangleIsomorphism.ofRetainedDarts piece RS insideKeep root vertices darts
    incidence_checked.1 incidence_checked.2.1 incidence_checked.2.2.1
    (fun d => Subtype.ext (incidence_checked.2.2.2.1 d))
    (fun d => Subtype.ext (incidence_checked.2.2.2.2 d))

abbrev matching := OpenTangleVertexOccurrence.ports RS deleted root piece occurrence
abbrev outside := OpenTangleVertexOccurrence.outside RS deleted root piece occurrence 0
abbrev old := OpenTangleVertexOccurrence.assembled RS deleted root piece occurrence 0
abbrev changed := outside.composeRotationSystem (FourPortInteriorReplacement.patch true)
  matching.symm
abbrev assemblyDarts := OpenTangleVertexOccurrence.darts RS deleted root piece occurrence 0

theorem old_class : BridgelessSphericalCubicMapData old :=
  OpenTangleVertexOccurrence.assembled_class RS deleted root piece occurrence 0
    StoppedRowResidualGeometry.Source.map_class

/-- A rank check gives actual paths through retained original edges. -/
theorem outside_connected : (sideMultigraph outside).Connected := by
  let r : {v : Fin 228 // outsideKeep v} :=
    ⟨0,by rw [outside_iff]; simp only [ne_eq,Fin.ext_iff]; norm_num⟩
  let parent := fun v : {v : Fin 228 // outsideKeep v} =>
    if h : v.val = 0 then r else
      ⟨RS.vertOf (RS.alpha (v.val,outsideSlot v.val)),
        (outside_parent_checked v.val v.property h).1⟩
  have adjacent (v : {v : Fin 228 // outsideKeep v}) (hv : v ≠ r) :
      (sideMultigraph outside).Step v (parent v) := by
    have hn : v.val ≠ 0 := fun h => hv (Subtype.ext h)
    apply sideStep_of_induce_adj RS outsideKeep _
    change (rotationPrimalGraph RS).Adj v.val (parent v).val
    refine ⟨(v.val,outsideSlot v.val),rfl,?_⟩
    simp [parent,hn]
  have reach : ∀ n : Nat, ∀ v : {v : Fin 228 // outsideKeep v},
      outsideRank v.val = n → (sideMultigraph outside).Reach r v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hn
      by_cases hv : v = r
      · subst v; exact .refl
      · have hz : v.val ≠ 0 := fun h => hv (Subtype.ext h)
        have hd : outsideRank (parent v).val < n := by
          simpa only [parent,dite_eq_right hz,hn] using
            (outside_parent_checked v.val v.property hz).2
        exact (ih _ hd (parent v) rfl).trans
          (Multigraph.reach_symm (Relation.ReflTransGen.single (adjacent v hv)))
  intro v w
  exact (Multigraph.reach_symm (reach _ v rfl)).trans (reach _ w rfl)

theorem changed_class : BridgelessSphericalCubicMapData changed :=
  FourPortInteriorReplacement.class_preserved outside matching.symm outside_connected old_class

/-- Every exterior dart retains its original literal reading. -/
def outsideReading (d : InternalDart RS outsideKeep ⊕ BoundaryDart RS outsideKeep) : RS.D :=
  assemblyDarts (composeDartEquiv (.inl d))

theorem port_reading (p : Fin 4) : outsideReading (.inr (matching p)) =
    RS.alpha (rawDart (.inr p)) := by
  change ((complementBoundaryAlphaEquiv RS deleted).symm
    (occurrence.boundary p)).1.1 = _
  rw [complementBoundaryAlphaEquiv_symm_val]
  rfl

/-- Any proper source input with this joint equality transports; no fresh
colouring or independent port choices are supplied. -/
theorem source_colour_transport (c : RS.EdgeColoring Color) (hc : RS.IsTaitEdgeColoring c)
    (same : c (RS.edgeOf (rawDart (.inr 1))) = c (RS.edgeOf (rawDart (.inr 3)))) :
    ∃ next : changed.EdgeColoring Color, changed.IsTaitEdgeColoring next ∧
      ∀ d, next (changed.edgeOf (composeDartEquiv (.inl d))) =
        c (RS.edgeOf (outsideReading d)) := by
  let v := OpenTangleVertexOccurrence.vertices RS deleted root piece occurrence
  have ha : ∀ d, assemblyDarts.symm (RS.alpha d) = old.alpha (assemblyDarts.symm d) := by
    intro d
    apply assemblyDarts.injective
    rw [Equiv.apply_symm_apply,
      OpenTangleVertexOccurrence.darts_alpha RS deleted root piece occurrence 0,
      Equiv.apply_symm_apply]
  have hv : ∀ d, v.symm (RS.vertOf d) = old.vertOf (assemblyDarts.symm d) := by
    intro d
    apply v.injective
    rw [Equiv.apply_symm_apply,
      OpenTangleVertexOccurrence.darts_vertex RS deleted root piece occurrence 0,
      Equiv.apply_symm_apply]
  obtain ⟨initial,hinitial,hread⟩ := exists_taitColoring_of_dartEquiv RS old
    assemblyDarts.symm v.symm ha hv c hc
  have readback (d : old.D) : initial (old.edgeOf d) = c (RS.edgeOf (assemblyDarts d)) := by
    simpa only [Equiv.symm_apply_apply] using hread (assemblyDarts d)
  obtain ⟨l,r,hl,hr,hm,hleft⟩ := OpenTangleClosedWitness.restrictOpen outside piece
    matching.symm initial hinitial
  let w := fun p : Fin 4 => l (.inr (matching p))
  let z := r (.inl false)
  have right : FourPortInteriorReplacement.field w z = r := by
    funext d
    rcases d with b | p
    · cases b
      · rfl
      · exact (hr.1 false).symm
    · exact (hm (matching p)).trans
        (congrArg (fun q => r (.inr q)) (matching.symm_apply_apply p))
  have oldExtension : IsExtension false w z := by
    apply (FourPortInteriorReplacement.field_proper_iff false w z).mp
    rw [right]
    exact hr
  have port (p : Fin 4) : l (.inr (matching p)) = c (RS.edgeOf (rawDart (.inr p))) := by
    rw [hleft,readback]
    change c (RS.edgeOf (outsideReading (.inr (matching p)))) = _
    rw [port_reading,RS.edge_alpha]
  have joint : l (.inr (matching 1)) = l (.inr (matching 3)) := by
    rw [port,port]
    exact same
  obtain ⟨next,hnext,hfixed⟩ := FourPortInteriorReplacement.carry_witness outside
    matching.symm l hl z oldExtension joint
  exact ⟨next,hnext,fun d => (hfixed d).trans ((hleft d).trans (readback _))⟩

end

/-- The existing source word already has the required joint leg equality. -/
theorem native_leg_equality :
    StoppedRowCommandCheck.field reconstructedWord (RS.edgeOf (rawDart (.inr 1))) =
      StoppedRowCommandCheck.field reconstructedWord (RS.edgeOf (rawDart (.inr 3))) := by
  decide +kernel

noncomputable section

/-- A native witness for the actual changed source, using the old word once. -/
theorem changed_colorable : RotationSystemTaitColorable changed := by
  obtain ⟨c,hc,_⟩ := source_colour_transport reconstructed reconstructed_tait
    native_leg_equality
  exact ⟨c,hc⟩

end
end Mettapedia.GraphTheory.FourColor.ResidualInteriorExchange
