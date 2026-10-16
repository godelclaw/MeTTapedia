import Mettapedia.GraphTheory.FourColor.FullereneNonsingularStrands
import Mettapedia.GraphTheory.FourColor.L0MinimumMarkedRegion
import Mettapedia.GraphTheory.FourColor.L0NativeEndFaces
import Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided

/-! # Actual nonsingular strands at a supplied native class minimum

The same reached source witness supplies every strand. Its three-colour
encoding has an exact decoder, and the two end pentagons are independently
supplied by native admission. No endpoint is chosen for a recolouring
effect. The strand theorem does not yet choose a useful joint exchange.
-/

namespace Mettapedia.GraphTheory.FourColor.L0NonsingularStrandSupply

open Color
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceTwoSided PhysicalForkCodeFaces
open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24PhysicalKempeNoncrossingClosure
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open L0SewnCircuitCount (source outside)
open L0ShoreBoundary FullereneL0Geometry
open OpenTangleInteriorFaces OpenTangleMarkedFace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def index (c : Color) : Fin 3 := if c = red then 0 else if c = blue then 1 else 2
def palette : Fin 3 → Color := ![red,blue,purple]

theorem decode : ∀ c : Color, c ≠ 0 → palette (index c) = c := by
  decide +kernel

theorem index_injective {c d : Color} (hc : c ≠ 0) (hd : d ≠ 0)
    (same : index c = index d) : c = d := by
  rw [← decode c hc,← decode d hd,same]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def threeColouring (RS : RotationSystem V E) (C : RS.EdgeColoring Color)
    (proper : RS.IsTaitEdgeColoring C) : RS.EdgeColoring (Fin 3) :=
  .mk (fun e => index (C e)) (by
    intro e f adj same
    exact C.valid adj (index_injective (proper e) (proper f) same))

theorem threeColouring_read (RS : RotationSystem V E) (C : RS.EdgeColoring Color)
    (proper : RS.IsTaitEdgeColoring C) (e : E) :
    palette (threeColouring RS C proper e) = C e := decode _ (proper e)

variable {I : Type} [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

def endFace (p : Fin 6) : OrbitFace (source O) :=
  dartOrbitFace (source O) (composeDartEquiv (.inl (.inr p)))

theorem root_opposite_face (code : shoreReturn O (Equiv.refl (Fin 6)) = cycle⁻¹) :
    dartOrbitFace (source O) ((source O).alpha (composeDartEquiv (.inl (.inr 0)))) =
      endFace O 5 := by
  have finite : (chart tree cycle⁻¹).SameCycle (.inl 5) (.inr (.inr 0)) := by decide +kernel
  have same := (right_sameCycle O tree (Equiv.refl (Fin 6)) 5 (.inr 0)).mpr (by
    change (chart tree (shoreReturn O (Equiv.refl (Fin 6)))).SameCycle _ _
    rw [code]
    exact finite)
  exact (Quotient.sound same).symm

variable (initial : Coloring (outside O)) (base : OrbitFace (source O))
  (w : L0MinimumMarkedRegion.Witness O initial base)

def field := threeColouring (source O) w.full w.tait

theorem passive_colour
    (d : FullereneNonsingularStrands.Dart (source O) (field O initial base w) 2) :
    w.full ((source O).edgeOf d) = purple := by
  have read := threeColouring_read (source O) w.full w.tait ((source O).edgeOf d)
  have observed : field O initial base w ((source O).edgeOf d) = 2 := d.property.1
  change palette (field O initial base w ((source O).edgeOf d)) = _ at read
  rw [observed] at read
  exact read.symm

theorem passive_dart_same_shore
    (d : FullereneNonsingularStrands.Dart (source O) (field O initial base w) 2) :
      dartOrbitFace (source O) d.val ∈ w.faces ↔
        dartOrbitFace (source O) ((source O).alpha d.val) ∈ w.faces := by
    have absent : (source O).edgeOf d.val ∉ w.full.kempeComponentSet red blue w.component := by
      intro h
      have active := w.full.mem_bicoloredSet_of_mem_kempeComponentSet h
      rw [passive_colour O initial base w d] at active
      exact (by decide +kernel : ¬ (purple = red ∨ purple = blue)) active
    have noSplit := fun h => absent ((w.boundary d.val).mpr h)
    change ¬ NestedKempeRegionExchange.Separates (source O) w.faces d.val at noSplit
    unfold NestedKempeRegionExchange.Separates at noSplit
    tauto

/-- A passive-colour strand cannot cross the actual red/blue boundary.
This concerns the complete fixed field, not a component recomputed after
a recolouring. -/
theorem passive_strand_same_shore (cubic : Cubic3 (source O))
    (x y : FullereneNonsingularStrands.Dart (source O) (field O initial base w) 2)
    (reached : (FullereneNonsingularStrands.graph (source O)
      (field O initial base w) 2 cubic).Reachable x y) :
    FullereneNonsingularStrands.face (source O) (field O initial base w) 2 x ∈ w.faces ↔
      FullereneNonsingularStrands.face (source O) (field O initial base w) 2 y ∈ w.faces := by
  have step (d e : FullereneNonsingularStrands.Dart (source O) (field O initial base w) 2)
      (h : (FullereneNonsingularStrands.graph (source O)
        (field O initial base w) 2 cubic).Adj d e) :
      FullereneNonsingularStrands.face (source O) (field O initial base w) 2 d ∈ w.faces ↔
        FullereneNonsingularStrands.face (source O) (field O initial base w) 2 e ∈ w.faces := by
    rcases h with ⟨_,rfl | same⟩
    · exact passive_dart_same_shore O initial base w d
    · rw [same]
  obtain ⟨walk⟩ := reached
  induction walk with
  | nil => rfl
  | cons adjacent _ ih => exact (step _ _ adjacent).trans ih

omit base in
theorem marked_end_inside (w : L0MinimumMarkedRegion.Witness O initial (endFace O 0))
    (code : shoreReturn O (Equiv.refl (Fin 6)) = cycle⁻¹) : endFace O 5 ∈ w.faces := by
  have split := (w.boundary (composeDartEquiv (.inl (.inr 0)))).mp w.rootIn
  change NestedKempeRegionExchange.Separates (source O) w.faces
    (composeDartEquiv (.inl (.inr 0))) at split
  unfold NestedKempeRegionExchange.Separates at split
  change (endFace O 0 ∈ w.faces ∧ _ ∉ w.faces) ∨ (endFace O 0 ∉ w.faces ∧ _ ∈ w.faces) at split
  rw [root_opposite_face O code] at split
  exact (split.resolve_left (fun h => w.baseOutside h.1)).2

omit initial base w in
private theorem path_zero_base_face
    (code : shoreReturn O (Equiv.refl (Fin 6)) = cycle⁻¹) (b : Bool) :
    endFace O 0 = dartOrbitFace (source O) (composeDartEquiv (.inr (.inl (0,b)))) ∨
      endFace O 0 = dartOrbitFace (source O) (composeDartEquiv (.inr (.inl (0,!b)))) := by
  have finite : ∀ b : Bool,
      (chart tree cycle⁻¹).SameCycle (.inl 0) (.inr (.inl (0,b))) ∨
      (chart tree cycle⁻¹).SameCycle (.inl 0) (.inr (.inl (0,!b))) := by decide +kernel
  have transfer (j : Bool)
      (h : (chart tree cycle⁻¹).SameCycle (.inl 0) (.inr (.inl (0,j)))) :
      endFace O 0 = dartOrbitFace (source O) (composeDartEquiv (.inr (.inl (0,j)))) := by
    apply Quotient.sound
    apply (right_sameCycle O tree (Equiv.refl (Fin 6)) 0 (.inl (0,j))).mpr
    change (chart tree (shoreReturn O (Equiv.refl (Fin 6)))).SameCycle _ _
    rw [code]
    exact h
  exact (finite b).imp (transfer b) (transfer (!b))

omit base w in
/-- A passive strand inside the root-anchored shore uses only retained
source edges. The sole purple edge of the removed path borders the
fixed outside base face; the other two path edges have different colours. -/
theorem passive_inside_retained
    (w : L0MinimumMarkedRegion.Witness O initial (endFace O 0))
    (code : shoreReturn O (Equiv.refl (Fin 6)) = cycle⁻¹)
    (d : FullereneNonsingularStrands.Dart (source O) (field O initial (endFace O 0) w) 2)
    (inside : dartOrbitFace (source O) d.val ∈ w.faces) :
    ∃ x : I ⊕ Fin 6, (source O).edgeOf d.val = (source O).edgeOf (composeDartEquiv (.inl x)) := by
  obtain ⟨x,hx⟩ := composeDartEquiv.surjective d.val
  rcases x with x | (⟨e,b⟩ | p)
  · exact ⟨x,congrArg (source O).edgeOf hx.symm⟩
  · have read := w.read (.inr (.inl (e,b)))
    change w.full ((source O).edgeOf (composeDartEquiv (.inr (.inl (e,b))))) =
      L0SewnCircuitCount.pathColors e at read
    have edgeColour : L0SewnCircuitCount.pathColors e = purple := by
      rw [← read,hx]
      exact passive_colour O initial (endFace O 0) w d
    have zero : e = 0 := by
      have finite : ∀ e : Fin 3, L0SewnCircuitCount.pathColors e = purple → e = 0 := by decide +kernel
      exact finite e edgeColour
    subst e
    have sameShore := passive_dart_same_shore O initial (endFace O 0) w d
    rcases path_zero_base_face O code b with same | same
    · have faceEq : endFace O 0 = dartOrbitFace (source O) d.val :=
        same.trans (congrArg (dartOrbitFace (source O)) hx)
      exact False.elim (w.baseOutside
        (Eq.mpr (congrArg (fun f : OrbitFace (source O) => f ∈ w.faces) faceEq) inside))
    · have flip : (source O).alpha (composeDartEquiv (.inr (.inl (0,b)))) =
          composeDartEquiv (.inr (.inl (0,!b))) := rfl
      have faceEq : endFace O 0 = dartOrbitFace (source O) ((source O).alpha d.val) :=
        same.trans (congrArg (dartOrbitFace (source O))
          (flip.symm.trans (congrArg (source O).alpha hx)))
      exact False.elim (w.baseOutside
        (Eq.mpr (congrArg (fun f : OrbitFace (source O) => f ∈ w.faces) faceEq)
          (sameShore.mp inside)))
  · refine ⟨.inr p,?_⟩
    rw [← hx]
    exact ((source O).edge_alpha (composeDartEquiv (.inl (.inr p))))

omit initial base w in

/-- A class minimum supplies all three strand systems in the same full
colouring, and each prescribed native end pentagon has a genuine other
pentagon reached through hexagonal intermediate faces. The path lengths
and their mutual intersections remain unrestricted. -/
theorem trapped_class_supplies_strands
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (newFaces : ∀ d,
      ((O.composeRotationSystem pentagons (Equiv.refl (Fin 6))).faceOrbit d).card ≤ 6)
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (base : OrbitFace (source O))
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ w : L0MinimumMarkedRegion.Witness O initial base,
      (∀ v : L0MinimumMarkedRegion.Witness O initial base, w.faces.card ≤ v.faces.card) ∧
      let C := threeColouring (source O) w.full w.tait
      (∀ e, palette (C e) = w.full e) ∧
      ∀ a : Fin 3,
        Nat.card (FullereneNonsingularStrands.Endpoint (source O) C a) = 12 ∧
        ∀ p : Fin 6, p = 2 ∨ p = 5 →
          ∃ s t : FullereneNonsingularStrands.Endpoint (source O) C a,
            FullereneNonsingularStrands.face (source O) C a s.val = endFace O p ∧
            FullereneNonsingularStrands.face (source O) C a t.val ≠ endFace O p ∧
            (orbitFaceDarts (source O)
              (FullereneNonsingularStrands.face (source O) C a t.val)).card = 5 ∧
            ∃ path : (FullereneNonsingularStrands.graph (source O) C a
                (cubic3_of _ sphere.spherical.cubic sphere.vertexRotationCyclic)).Walk s.val t.val,
              path.IsPath ∧ ∀ d ∈ path.support, d ≠ s.val → d ≠ t.val →
                (orbitFaceDarts (source O)
                  (FullereneNonsingularStrands.face (source O) C a d)).card = 6 := by
  have two := GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided
    (source O) sphere
  obtain ⟨w,minimum⟩ := L0MinimumMarkedRegion.trapped_class_supplies_minimum O initial base
    injective sphere two proper noncrossing trapped
  have cubic := cubic3_of (source O) sphere.spherical.cubic sphere.vertexRotationCyclic
  have small (f : OrbitFace (source O)) :
      (orbitFaceDarts (source O) f).card = 5 ∨ (orbitFaceDarts (source O) f).card = 6 := by
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (source O) f
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact oldFaces d
  have lower (d : (source O).D) : 5 ≤ ((source O).faceOrbit d).card := by
    rcases oldFaces d with h | h <;> omega
  have ends := (L0NativeEndFaces.native_end_faces O (Equiv.refl (Fin 6))
    three sphere lower newFaces).1
  refine ⟨w,minimum,threeColouring_read _ _ _,?_⟩
  intro a
  refine ⟨FullereneNonsingularStrands.endpoint_card_twelve (source O)
    (threeColouring _ w.full w.tait) a cubic small sphere.spherical two,?_⟩
  intro p ending
  have five : (orbitFaceDarts (source O) (endFace O p)).card = 5 := by
    rw [endFace,orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact (ends p ending).1
  exact FullereneNonsingularStrands.pentagon_supplies_strand (source O)
    (threeColouring _ w.full w.tait) a cubic small two (endFace O p) five

omit initial base w in
/-- Native admission supplies two pentagons joined by a purple nonsingular
strand wholly inside the independently supplied minimum. The anchoring
face is fixed at the root edge before minimizing. This is geometric
supply, not a statement that exchanging the strand makes progress. -/
theorem trapped_class_supplies_internal_strand
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (newFaces : ∀ d,
      ((O.composeRotationSystem pentagons (Equiv.refl (Fin 6))).faceOrbit d).card ≤ 6)
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ w : L0MinimumMarkedRegion.Witness O initial (endFace O 0),
      (∀ v : L0MinimumMarkedRegion.Witness O initial (endFace O 0), w.faces.card ≤ v.faces.card) ∧
      endFace O 5 ∈ w.faces ∧
      ∃ s t : FullereneNonsingularStrands.Endpoint (source O) (field O initial (endFace O 0) w) 2,
        FullereneNonsingularStrands.face (source O) (field O initial (endFace O 0) w) 2 s.val = endFace O 5 ∧
        FullereneNonsingularStrands.face (source O) (field O initial (endFace O 0) w) 2 t.val ≠ endFace O 5 ∧
        (orbitFaceDarts (source O) (FullereneNonsingularStrands.face (source O)
          (field O initial (endFace O 0) w) 2 t.val)).card = 5 ∧
        ∃ path : (FullereneNonsingularStrands.graph (source O) (field O initial (endFace O 0) w) 2
            (cubic3_of _ sphere.spherical.cubic sphere.vertexRotationCyclic)).Walk s.val t.val,
          path.IsPath ∧
          (∀ d ∈ path.support, FullereneNonsingularStrands.face (source O)
            (field O initial (endFace O 0) w) 2 d ∈ w.faces) ∧
          (∀ d ∈ path.support, ∃ x : I ⊕ Fin 6,
            (source O).edgeOf d.val = (source O).edgeOf (composeDartEquiv (.inl x))) ∧
          (∀ d ∈ path.support, d ≠ s.val → d ≠ t.val →
            (orbitFaceDarts (source O) (FullereneNonsingularStrands.face (source O)
              (field O initial (endFace O 0) w) 2 d)).card = 6) := by
  obtain ⟨w,minimum,_,strands⟩ := trapped_class_supplies_strands O injective sphere three
    oldFaces newFaces initial proper (endFace O 0) noncrossing trapped
  obtain ⟨s,t,hs,ht,otherPentagon,path,isPath,hexagons⟩ := (strands 2).2 5 (Or.inr rfl)
  have lower (d : (source O).D) : 5 ≤ ((source O).faceOrbit d).card := by
    rcases oldFaces d with h | h <;> omega
  have code := (L0NativeShoreGeometry.connected_and_cyclic O (Equiv.refl (Fin 6))
    three sphere lower newFaces).2
  have inside := marked_end_inside O initial w code
  have rootInside : FullereneNonsingularStrands.face (source O)
      (field O initial (endFace O 0) w) 2 s.val ∈ w.faces := hs.symm ▸ inside
  have contained d (hd : d ∈ path.support) : FullereneNonsingularStrands.face (source O)
      (field O initial (endFace O 0) w) 2 d ∈ w.faces :=
    (passive_strand_same_shore O initial (endFace O 0) w _ s.val d
      (path.takeUntil d hd).reachable).mp rootInside
  exact ⟨w,minimum,inside,s,t,hs,ht,otherPentagon,path,isPath,contained,
    fun d hd => passive_inside_retained O initial w code d (contained d hd),hexagons⟩

end
end Mettapedia.GraphTheory.FourColor.L0NonsingularStrandSupply
