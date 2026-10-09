import Mettapedia.GraphTheory.FourColor.StoppedCapDualJoin

/-! # Structural repair for arbitrary inputs of the actual stopping deletion

The spherical replacement supplies one face potential for its complete Tait
colouring. Exact cap readings transport it into the joint face graph. Its
low-degree elimination order connects that witness to the restriction of
any genuine source colouring. Face histories induce physical shared edge
commands and retain the final exterior throughout reconstruction.

The fixed consumer reuses one previously checked source colouring as a
terminal target. It assumes no successful history for the induction input
and introduces no new colour-state table. Wider occurrence and further
descent are separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedCapUniversalRepair

open CubicRotationByteCertificate StoppedCapDuals StoppedRowResidualGeometry
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open RotationConservedFacePotential RotationPatchCommands RotationPatchKempe StoppedRowColourTransport
open StoppedRowCommandCheck
open StoppedRowCommandConsumers.Residual228

set_option maxRecDepth 4096
set_option maxHeartbeats 300000

noncomputable section

def atVertex (v : Fin 228) (i : Fin 3) : Fin 116 :=
  StoppedCapDualJoin.indexOf (Source.faceLabel (v, i))

theorem next_face (d : Source.RS.D) :
    Source.faceLabel (Source.RS.alpha d) = Source.faceLabel (Source.RS.rho d) :=
  congrArg Source.reading.faces (dartOrbitFace_alpha_eq_dartOrbitFace_rho Source.RS d)

theorem consecutive (v : Fin 228) (hv : keep v) (i : Fin 3) :
    StoppedCapDualJoin.graph.Adj (atVertex v i) (atVertex v (i+1)) := by
  have cap (s : Fin 2) (hs : inside s v) :
      StoppedCapDualJoin.graph.Adj (atVertex v i) (atVertex v (i+1)) := by
    obtain ⟨h0, h1, edge⟩ := edges_checked s (v, i) hs
    have h := StoppedCapDualJoin.edge_pack s edge
    rw [← StoppedCapDualJoin.inverse_checked.2.2 s _ h0,
      ← StoppedCapDualJoin.inverse_checked.2.2 s _ h1] at h
    rw [next_face (v, i)] at h
    exact h
  rcases (partition_checked v).mp hv with h | h
  · exact cap 0 h
  · exact cap 1 h

theorem triangle (v : Fin 228) (hv : keep v) (i j : Fin 3) (hij : i ≠ j) :
    StoppedCapDualJoin.graph.Adj (atVertex v i) (atVertex v j) := by
  have alternatives : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide +kernel
  rcases alternatives i j hij with h | h
  · rw [h]
    exact consecutive v hv i
  · rw [h]
    exact (consecutive v hv j).symm

def gradient (values : Fin 116 → Color) (e : Fin 342) : Color :=
  values (StoppedCapDualJoin.indexOf (Source.faceLabel (source.representative e))) +
    values (StoppedCapDualJoin.indexOf (Source.faceLabel (Source.RS.alpha (source.representative e))))

theorem gradient_dart (values : Fin 116 → Color) (d : Source.RS.D) :
    gradient values (source.edge d) = values (StoppedCapDualJoin.indexOf (Source.faceLabel d)) +
      values (StoppedCapDualJoin.indexOf (Source.faceLabel (Source.RS.alpha d))) := by
  unfold gradient
  rcases source_valid.2.2.2.2.2.1 d with h | h
  · rw [← h]
  · have ha : Source.RS.alpha d = source.representative (source.edge d) := by
      change source.mate d = _
      calc
        source.mate d = source.mate (source.mate (source.representative (source.edge d))) :=
          congrArg source.mate h
        _ = _ := source_valid.2.1 _
    change d = Source.RS.alpha (source.representative (source.edge d)) at h
    rw [← ha, Source.RS.alpha_involutive]
    exact add_comm _ _

def observed (e : Fin 342) : Prop := ∃ d : Source.RS.D, keep d.1 ∧ source.edge d = e

instance (e : Fin 342) : Decidable (observed e) := by
  unfold observed
  infer_instance

/-- Unobserved deleted edges retain their initial value throughout the history. -/
def edgeField (default : Fin 342 → Color) (C : StoppedCapDualJoin.graph.Coloring Color)
    (e : Fin 342) : Color := if observed e then gradient C e else default e

theorem edgeField_differences (default : Fin 342 → Color) (C : StoppedCapDualJoin.graph.Coloring Color)
    (v : Fin 228) (hv : keep v) (i : Fin 3) :
    edgeField default C (source.edge (v, i)) = C (atVertex v i) + C (atVertex v (i+1)) := by
  rw [edgeField, ite_eq_left ⟨(v, i), hv, rfl⟩, gradient_dart, next_face (v, i)]
  rfl

theorem physical_history (default : Fin 342 → Color) (C D : StoppedCapDualJoin.graph.Coloring Color) :
    Reach Source.RS keep (edgeField default C) (edgeField default D) :=
  FaceGraphCommands.history_reach source source_valid keep atVertex (edgeField default)
    triangle (edgeField_differences default) C D (StoppedCapDualJoin.connected C D)

theorem edge_witness (u v : Fin 116) (h : StoppedCapDualJoin.graph.Adj u v) :
    ∃ d : Source.RS.D, keep d.1 ∧
      ((StoppedCapDualJoin.face u = Source.faceLabel d ∧ StoppedCapDualJoin.face v = Source.faceLabel (Source.RS.alpha d)) ∨
       (StoppedCapDualJoin.face v = Source.faceLabel d ∧ StoppedCapDualJoin.face u = Source.faceLabel (Source.RS.alpha d))) := by
  obtain ⟨hs, edge⟩ := (StoppedCapDualJoin.edge_split u v).mp h
  obtain ⟨d, hd, obs⟩ := (edge_reading (StoppedCapDualJoin.side u) (StoppedCapDualJoin.localIndex u) (StoppedCapDualJoin.localIndex v)).mp edge
  have kept_cap (s : Fin 2) (h : inside s d.1) : keep d.1 := by
    apply (partition_checked _).mpr
    fin_cases s
    · exact Or.inl h
    · exact Or.inr h
  have kept := kept_cap _ hd
  refine ⟨d, kept, ?_⟩
  change ((face (StoppedCapDualJoin.side u) (StoppedCapDualJoin.localIndex u) = Source.faceLabel d ∧
    face (StoppedCapDualJoin.side v) (StoppedCapDualJoin.localIndex v) = Source.faceLabel (Source.RS.alpha d)) ∨
    (face (StoppedCapDualJoin.side v) (StoppedCapDualJoin.localIndex v) = Source.faceLabel d ∧
    face (StoppedCapDualJoin.side u) (StoppedCapDualJoin.localIndex u) = Source.faceLabel (Source.RS.alpha d)))
  rw [← hs]
  rcases obs with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a.symm, b.symm⟩
  · exact Or.inr ⟨a.symm, b.symm⟩

def mapped (u : Fin 116) : Fin 98 := mappedFace (StoppedCapDualJoin.side u) (StoppedCapDualJoin.localIndex u)

theorem mapped_dart (d : Source.RS.D) (hd : keep d.1) :
    mapped (StoppedCapDualJoin.indexOf (Source.faceLabel d)) = Smaller.faceLabel (smallerDart d) ∧
    mapped (StoppedCapDualJoin.indexOf (Source.faceLabel (Source.RS.alpha d))) =
      Smaller.faceLabel (Smaller.RS.alpha (smallerDart d)) := by
  have cap (s : Fin 2) (hs : inside s d.1) :
      mapped (StoppedCapDualJoin.indexOf (Source.faceLabel d)) = Smaller.faceLabel (smallerDart d) ∧
      mapped (StoppedCapDualJoin.indexOf (Source.faceLabel (Source.RS.alpha d))) =
        Smaller.faceLabel (Smaller.RS.alpha (smallerDart d)) := by
    obtain ⟨h0, h1, _⟩ := edges_checked s d hs
    rw [StoppedCapDualJoin.inverse_checked.2.2 s _ h0,
      StoppedCapDualJoin.inverse_checked.2.2 s _ h1]
    simpa only [mapped, StoppedCapDualJoin.side_pack, StoppedCapDualJoin.local_pack]
      using mapped_faces_checked s d hs
  rcases (partition_checked _).mp hd with h | h
  · exact cap 0 h
  · exact cap 1 h

def inputValues (p : OrbitFace Smaller.RS → Color) (u : Fin 116) : Color :=
  p (Smaller.reading.faces.symm (mapped u))

def targetValues (p : OrbitFace Source.RS → Color) (u : Fin 116) : Color :=
  p (Source.reading.faces.symm (StoppedCapDualJoin.face u))

theorem source_reading_inverse (d : Source.RS.D) :
    Source.reading.faces.symm (Source.faceLabel d) = dartOrbitFace Source.RS d :=
  Source.reading.faces.symm_apply_apply (dartOrbitFace Source.RS d)

theorem smaller_reading_inverse (d : Smaller.RS.D) :
    Smaller.reading.faces.symm (Smaller.faceLabel d) = dartOrbitFace Smaller.RS d :=
  Smaller.reading.faces.symm_apply_apply (dartOrbitFace Smaller.RS d)

theorem input_gradient (c : Smaller.RS.EdgeColoring Color)
    (p : OrbitFace Smaller.RS → Color) (hp : IsFacePotential Smaller.RS c p)
    (d : Source.RS.D) (hd : keep d.1) :
    gradient (inputValues p) (source.edge d) = pullback edgeMap c (source.edge d) := by
  rw [gradient_dart]
  unfold inputValues
  rw [(mapped_dart d hd).1, (mapped_dart d hd).2,
    smaller_reading_inverse, smaller_reading_inverse, hp]
  change c (small.edge (smallerDart d)) = c (Fin.ofNat 288 (edgeMap.read (source.edge d).val))
  exact congrArg c (incidence d.1 hd d.2).symm

theorem target_gradient (c : Source.RS.EdgeColoring Color)
    (p : OrbitFace Source.RS → Color) (hp : IsFacePotential Source.RS c p)
    (d : Source.RS.D) : gradient (targetValues p) (source.edge d) = c (source.edge d) := by
  rw [gradient_dart]
  unfold targetValues
  rw [StoppedCapDualJoin.inverse_checked.2.1, StoppedCapDualJoin.inverse_checked.2.1,
    source_reading_inverse, source_reading_inverse]
  exact hp d

/-- Nonzero edge differences establish properness on the exact joint graph. -/
theorem proper_of_gradient (values : Fin 116 → Color)
    (nonzero : ∀ d : Source.RS.D, keep d.1 → gradient values (source.edge d) ≠ 0) :
    ∀ u v, StoppedCapDualJoin.graph.Adj u v → values u ≠ values v := by
  intro u v edge he
  obtain ⟨d, hd, obs⟩ := edge_witness u v edge
  have nz := nonzero d hd
  rw [gradient_dart] at nz
  rcases obs with ⟨a, b⟩ | ⟨a, b⟩
  · rw [← a, ← b, StoppedCapDualJoin.inverse_checked.1,
      StoppedCapDualJoin.inverse_checked.1, he, color_add_self] at nz
    exact nz rfl
  · rw [← a, ← b, StoppedCapDualJoin.inverse_checked.1,
      StoppedCapDualJoin.inverse_checked.1, he, color_add_self] at nz
    exact nz rfl

theorem smaller_potential (c : Smaller.RS.EdgeColoring Color) (hc : Smaller.RS.IsTaitEdgeColoring c) :
    ∃ p, IsFacePotential Smaller.RS c p :=
  exists_facePotential Smaller.RS Smaller.reading.twoSided
    (orbitFaceInteriorDual_connected Smaller.RS Smaller.map_class.spherical.cubic
      Smaller.map_class.primalConnected Smaller.map_class.vertexRotationCyclic)
    Smaller.map_class.primalConnected Smaller.euler c
    (conserved_of_tait Smaller.RS Smaller.map_class.spherical.cubic c hc)

theorem source_potential (c : Source.RS.EdgeColoring Color) (hc : Source.RS.IsTaitEdgeColoring c) :
    ∃ p, IsFacePotential Source.RS c p :=
  exists_facePotential Source.RS Source.reading.twoSided
    (orbitFaceInteriorDual_connected Source.RS Source.map_class.spherical.cubic
      Source.map_class.primalConnected Source.map_class.vertexRotationCyclic)
    Source.map_class.primalConnected Source.euler c
    (conserved_of_tait Source.RS Source.map_class.spherical.cubic c hc)

/-- Every induction input has a finite shared repair to any supplied genuine
source witness. The history and its intermediate fields are derived. -/
theorem repair_to (c : Smaller.RS.EdgeColoring Color) (hc : Smaller.RS.IsTaitEdgeColoring c)
    (full : Source.RS.EdgeColoring Color) (hfull : Source.RS.IsTaitEdgeColoring full) :
    ∃ after : Fin 342 → Color, Reach Source.RS keep (pullback edgeMap c) after ∧
      LocalProper Source.RS keep after ∧ Retains source keep after full := by
  obtain ⟨p, hp⟩ := smaller_potential c hc
  obtain ⟨q, hq⟩ := source_potential full hfull
  let C : StoppedCapDualJoin.graph.Coloring Color := .mk (inputValues p) (fun {_ _} edge =>
    proper_of_gradient _ (by
      intro d hd
      rw [input_gradient c p hp d hd]
      exact hc _) _ _ edge)
  let D : StoppedCapDualJoin.graph.Coloring Color := .mk (targetValues q) (fun {_ _} edge =>
    proper_of_gradient _ (by
      intro d _
      rw [target_gradient full q hq d]
      exact hfull _) _ _ edge)
  have initial : edgeField (pullback edgeMap c) C = pullback edgeMap c := by
    funext e
    unfold edgeField
    split
    · rename_i obs
      obtain ⟨d, hd, rfl⟩ := obs
      exact input_gradient c p hp d hd
    · rfl
  have history := physical_history (pullback edgeMap c) C D
  rw [initial] at history
  refine ⟨edgeField (pullback edgeMap c) D, history, ?_, ?_⟩
  · exact reach_proper Source.RS keep history
      (pullback_proper source source_valid small keep chart edgeMap c incidence
        (starProper_of_tait small small_valid c hc))
  · intro v hv i
    rw [edgeField, ite_eq_left ⟨(v, i), hv, rfl⟩]
    exact (target_gradient full q hq (v, i)).symm

/-- Universal input repair uses one existing checked terminal target, rather
than a table or preselected repair for each smaller colouring. -/
theorem every_smaller_colouring
    (c : Smaller.RS.EdgeColoring Color) (hc : Smaller.RS.IsTaitEdgeColoring c) :
    ∃ after : Fin 342 → Color, ∃ full : Source.RS.EdgeColoring Color,
      Reach Source.RS keep (pullback edgeMap c) after ∧
      LocalProper Source.RS keep after ∧ Retains source keep after full ∧
      Source.RS.IsTaitEdgeColoring full := by
  obtain ⟨after, h1, h2, h3⟩ := repair_to c hc reconstructed reconstructed_tait
  exact ⟨after, reconstructed, h1, h2, h3, reconstructed_tait⟩

/-- The literal operation keeps its proved induction class and strict
decrease, now with a reconstruction consumer for every smaller colouring. -/
theorem literal_reduction :
    LiteralDeletion source small keep 18 chart embedding row ports ∧
    GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData Source.RS ∧
    GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData Smaller.RS ∧
    GoertzelV24OrbitFaceCurvatureBulk.OrbitFaceFullerene Source.RS ∧
    GoertzelV24OrbitFaceCurvatureBulk.OrbitFaceFullerene Smaller.RS ∧
    Fintype.card (Fin 192) < Fintype.card (Fin 228) ∧
    (∀ c : Smaller.RS.EdgeColoring Color, Smaller.RS.IsTaitEdgeColoring c →
      ∃ after : Fin 342 → Color, ∃ full : Source.RS.EdgeColoring Color,
        Reach Source.RS keep (pullback edgeMap c) after ∧
        LocalProper Source.RS keep after ∧ Retains source keep after full ∧
        Source.RS.IsTaitEdgeColoring full) :=
  ⟨literal_deletion, Source.map_class, Smaller.map_class, Source.fullerene,
    Smaller.fullerene, strict_decrease, every_smaller_colouring⟩

end
end Mettapedia.GraphTheory.FourColor.StoppedCapUniversalRepair
