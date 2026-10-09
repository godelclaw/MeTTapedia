import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry
import Mettapedia.GraphTheory.FourColor.OpenTangleInternalReplacement

/-!
# Triangle contraction with exact colouring reconstruction

A cubic triangle is replaced by one cubic vertex, retaining all three
ordered ports and every exterior edge. The operation preserves connected
bridgeless spherical cubic maps in an arbitrary fixed exterior. Every
specified smaller-map colouring lifts, with all exterior colours unchanged.

This is the usual triangle reduction, stated on literal open rotations so
that it can follow a different patch reduction. It removes two vertices;
parallel edges in the smaller map retain their distinct edge identities.
Recognition of a triangle in a given constructor is a separate obligation.
-/

namespace Mettapedia.GraphTheory.FourColor.FacialTriangleContraction

open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24CompositeSeamCubic GoertzelV24CompositeSeamMultigraph
open GoertzelV24TwoEdgeCutMinimality OpenTangleVertexReflection
open OpenTanglePortReplacement OpenTangleReplacementEuler OpenTangleRewireFaces
open SerialTangleSmallCutTransfer SmallCutConnectedBridgeless
open OpenTangleMarkedFace GoertzelV24BoundaryEssentialGluing
open SerialTangleFaceCode SerialTangleFaceTransfer BoundarySmallCutProfile OpenTangleCutDartSum
open GoertzelV24PortTangleGluing
open PermutationFirstReturnRestriction GoertzelV24OrderedCutFaceReturnProfile
open Fin.NatCast

abbrev Interior := Fin 3 × Bool
abbrev Dart := Interior ⊕ Fin 3

def vertex : Dart → Fin 3
  | .inl (e,b) => if b then e+1 else e
  | .inr p => p

def star (v : Fin 3) (s : Fin 3) : Dart :=
  ![.inl (v-1,true), .inl (v,false), .inr v] s

def slot : Dart → Fin 3 × Fin 3
  | .inl (e,false) => (e,1)
  | .inl (e,true) => (e+1,0)
  | .inr p => (p,2)

def coords : Dart ≃ Fin 3 × Fin 3 where
  toFun := slot
  invFun := fun s => star s.1 s.2
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def triangleRotation : Equiv.Perm Dart :=
  (coords.trans (FullereneL0Geometry.nextSlot (Fin 3))).trans coords.symm

def triangle : OpenTangleData (Fin 3) Interior (Fin 3) where
  interiorVert d := vertex (.inl d)
  boundaryVert := id
  interiorAlpha := FullereneL0Geometry.internalFlip 3
  interiorAlpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  interiorAlpha_fixfree := by
    rintro ⟨e,b⟩; cases b <;>
      simp [FullereneL0Geometry.internalFlip, FullereneL0ColourContract.flip]
  rho := triangleRotation
  vert_rho := by decide +kernel
  interior_no_self_loops := by decide +kernel
  outer := .inr 0

def pointRotation : Equiv.Perm (Empty ⊕ Fin 3) where
  toFun := Sum.map id (fun p => p-1)
  invFun := Sum.map id (fun p => p+1)
  left_inv := by rintro (d | p); cases d; simp
  right_inv := by rintro (d | p); cases d; simp

def point : OpenTangleData Unit Empty (Fin 3) where
  interiorVert := Empty.elim
  boundaryVert := fun _ => ()
  interiorAlpha := Equiv.refl _
  interiorAlpha_involutive := by intro d; cases d
  interiorAlpha_fixfree := by intro d; cases d
  rho := pointRotation
  vert_rho := by rintro (d | p); cases d; rfl
  interior_no_self_loops := by intro d; cases d
  outer := .inr 0

theorem triangle_cubic : OpenIsCubic triangle := by
  unfold OpenIsCubic openDartsAt
  decide +kernel

theorem point_cubic : OpenIsCubic point := by
  unfold OpenIsCubic openDartsAt
  decide +kernel

theorem triangle_cyclic : OpenRotationCyclic triangle := by
  have finite : ∀ d e : Dart, triangle.vertOf d = triangle.vertOf e →
      ∃ n : Fin 3, (triangle.rho ^ n.val) d = e := by decide +kernel
  intro d e hv
  obtain ⟨n, hn⟩ := finite d e hv
  exact ⟨(n.val : Int), by rw [zpow_natCast]; exact hn⟩

theorem point_cyclic : OpenRotationCyclic point := by
  have finite : ∀ d e : Empty ⊕ Fin 3, point.vertOf d = point.vertOf e →
      ∃ n : Fin 3, (point.rho ^ n.val) d = e := by decide +kernel
  intro d e hv
  obtain ⟨n, hn⟩ := finite d e hv
  exact ⟨(n.val : Int), by rw [zpow_natCast]; exact hn⟩

private instance boundaryDecidable {I : Type} (d : I ⊕ Fin 3) :
    Decidable (Boundary d) := by
  cases d with
  | inl _ => exact isFalse id
  | inr _ => exact isTrue trivial

private theorem return_of_arc {V I : Type} [Fintype I] [DecidableEq I]
    (T : OpenTangleData V I (Fin 3)) (p : Fin 3)
    (h : ∃ n : Fin 4, 0 < n.val ∧
      ((openPhi T)^n.val) (.inr p) = .inr (p-1) ∧
      ∀ i : Fin 4, 0 < i.val → i.val < n.val →
        ¬ Boundary (((openPhi T)^i.val) (.inr p))) : returnCode T p = p-1 := by
  obtain ⟨n, hpos, hend, hbefore⟩ := h
  have arc : ReturnArc (openPhi T) Boundary (.inr p) (.inr (p-1)) n.val := by
    refine ⟨hpos, hend, ?_⟩
    intro i hi hin
    exact hbefore ⟨i, by omega⟩ hi hin
  have hr := nextHit_eq_of_returnArc (openPhi T) Boundary
    ⟨.inr p, trivial⟩ ⟨.inr (p-1), trivial⟩ arc
  change boundaryCoordinate I (Fin 3)
    (nextHitPerm (openPhi T) Boundary ⟨.inr p, trivial⟩) = p-1
  rw [hr]
  rfl

theorem triangle_return (p : Fin 3) : returnCode triangle p = p-1 := by
  have finite : ∀ p : Fin 3, ∃ n : Fin 4, 0 < n.val ∧
      ((openPhi triangle)^n.val) (.inr p) = .inr (p-1) ∧
      ∀ i : Fin 4, 0 < i.val → i.val < n.val →
        ¬ Boundary (((openPhi triangle)^i.val) (.inr p)) := by decide +kernel
  exact return_of_arc triangle p (finite p)

theorem point_return (p : Fin 3) : returnCode point p = p-1 := by
  have finite : ∀ p : Fin 3, ∃ n : Fin 4, 0 < n.val ∧
      ((openPhi point)^n.val) (.inr p) = .inr (p-1) ∧
      ∀ i : Fin 4, 0 < i.val → i.val < n.val →
        ¬ Boundary (((openPhi point)^i.val) (.inr p)) := by decide +kernel
  exact return_of_arc point p (finite p)

theorem same_return : returnCode triangle = returnCode point := by
  ext p
  rw [triangle_return, point_return]

theorem triangle_faces : (openPhi triangle).partition.parts.card = 2 := by decide +kernel
theorem point_faces : (openPhi point).partition.parts.card = 1 := by decide +kernel

theorem same_mass : eulerMass triangle = eulerMass point := by
  simp only [eulerMass, triangle_faces, point_faces]
  decide +kernel

noncomputable section

theorem triangle_connected_bridgeless :
    (sideMultigraph triangle).Connected ∧ (sideMultigraph triangle).Bridgeless := by
  apply (no_small_cut_iff _).mp
  have finite : ∀ s : Fin 3 → Bool,
      (∃ v, s v = true) → (∃ v, s v = false) →
      4 ≤ ∑ d : Interior, bit (s (triangle.interiorVert d))
        (s (triangle.interiorVert (triangle.interiorAlpha d))) := by decide +kernel
  rintro ⟨s, ht, hf, hs⟩
  have hsum := twice_cutSize triangle s
  have hfour := finite s ht hf
  omega

theorem point_connected_bridgeless :
    (sideMultigraph point).Connected ∧ (sideMultigraph point).Bridgeless := by
  apply (no_small_cut_iff _).mp
  rintro ⟨s, ⟨u, hu⟩, ⟨v, hv⟩, _⟩
  have h : u = v := Subsingleton.elim _ _
  subst v
  rw [hu] at hv
  cases hv

def triangleColour (w : Fin 3 → Color) : Dart → Color
  | .inl (e,_) => w (e-1)
  | .inr p => w p

/-- The three ports are one proper triple from the actual smaller vertex.
The opposite port supplies each triangle edge; no independent choices occur. -/
theorem triangleColour_proper (w : Fin 3 → Color)
    (hw : ProperColorTriple (w 0) (w 1) (w 2)) :
    OpenTangleClosedWitness.IsColor triangle (triangleColour w) := by
  let field : GoertzelV24PortTangleGluing.PortTangle.Coloring (ofOpenTangleData triangle) := {
    color := triangleColour w
    invariant := by rintro ⟨e,b⟩; rfl }
  have vert : ∀ d : Dart, (ofOpenTangleData triangle).vert d = (coords d).1 :=
    by decide +kernel
  have proper : GoertzelV24PortTangleGluing.PortTangle.IsProper field := by
    rw [FullereneL0ColourContract.proper_iff_vertex_triples _ coords vert]
    intro v
    obtain ⟨h0, h1, h2, h01, h02, h12⟩ := hw
    fin_cases v
    · change ProperColorTriple (w 1) (w 2) (w 0)
      exact ⟨h1, h2, h0, h12, Ne.symm h01, Ne.symm h02⟩
    · change ProperColorTriple (w 2) (w 0) (w 1)
      exact ⟨h2, h0, h1, Ne.symm h02, Ne.symm h12, h01⟩
    · change ProperColorTriple (w 0) (w 1) (w 2)
      exact ⟨h0, h1, h2, h01, h02, h12⟩
  exact ⟨field.invariant, fun {d e} hv hne => proper.2 d e hv hne, proper.1⟩

theorem point_word_proper (r : Empty ⊕ Fin 3 → Color)
    (hr : OpenTangleClosedWitness.IsColor point r) :
    ProperColorTriple (r (.inr 0)) (r (.inr 1)) (r (.inr 2)) := by
  refine ⟨hr.2.2 _, hr.2.2 _, hr.2.2 _, ?_, ?_, ?_⟩
  all_goals exact hr.2.1 rfl (by decide)

set_option backward.isDefEq.respectTransparency false

variable {V I B : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B]
  (outside : OpenTangleData V I B) (seam : B ≃ Fin 3)

abbrev original := outside.composeRotationSystem triangle seam
abbrev smaller := outside.composeRotationSystem point seam

/-- No connected-exterior assumption is needed. The two interiors have
the same complete small-cut core and the same ordered Euler contribution. -/
theorem smaller_class
    (h : BridgelessSphericalCubicMapData (original outside seam)) :
    BridgelessSphericalCubicMapData (smaller outside seam) := by
  have structural := OpenTangleInternalReplacement.replacement_structural
    outside triangle point seam seam triangle_connected_bridgeless point_connected_bridgeless
  have heuler : compositeEuler outside triangle seam = compositeEuler outside point seam :=
    (euler_eq_iff_mass triangle point same_return outside seam).mpr same_mass
  exact {
    spherical := {
      cubic := isCubic_composeRotationSystem outside point seam
        (exterior_isCubic outside triangle seam h.spherical.cubic) point_cubic
      euler := by
        change compositeEuler outside point seam = 2
        rw [← heuler]
        exact h.spherical.euler }
    primalConnected := (structural.mp ⟨h.primalConnected, h.edgeBridgeFree⟩).1
    vertexRotationCyclic := vertexRotationCyclic_composeRotationSystem outside point seam
      (exterior_rotationCyclic outside triangle seam h.vertexRotationCyclic) point_cyclic
    edgeBridgeFree := (structural.mp ⟨h.primalConnected, h.edgeBridgeFree⟩).2 }

omit [DecidableEq V] in
theorem vertex_loss : Fintype.card (V ⊕ Unit) + 2 = Fintype.card (V ⊕ Fin 3) := by
  simp [Fintype.card_sum]

omit [DecidableEq V] in
theorem strictly_smaller : Fintype.card (V ⊕ Unit) < Fintype.card (V ⊕ Fin 3) := by
  simp [Fintype.card_sum]

/-- Every supplied smaller colouring determines its one shared seam triple
and reconstructs the original physical map without recolouring the exterior. -/
theorem every_smaller_input
    (c : (smaller outside seam).EdgeColoring Color)
    (hc : (smaller outside seam).IsTaitEdgeColoring c) :
    ∃ full : (original outside seam).EdgeColoring Color,
      (original outside seam).IsTaitEdgeColoring full ∧
      ∀ d, full ((original outside seam).edgeOf (composeDartEquiv (.inl d))) =
        c ((smaller outside seam).edgeOf (composeDartEquiv (.inl d))) := by
  obtain ⟨l, r, hl, hr, hm, readback⟩ :=
    OpenTangleClosedWitness.restrictOpen outside point seam c hc
  let w := fun p : Fin 3 => r (.inr p)
  have hw : ProperColorTriple (w 0) (w 1) (w 2) := point_word_proper r hr
  obtain ⟨full, hfull, retained⟩ := OpenTangleClosedWitness.glueOpen
    outside triangle seam l (triangleColour w) hl (triangleColour_proper w hw) hm
  exact ⟨full, hfull, fun d => (retained d).trans (readback d)⟩

end
end Mettapedia.GraphTheory.FourColor.FacialTriangleContraction
