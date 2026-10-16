import Mettapedia.GraphTheory.FourColor.L0ClosedComponentSupply
import Mettapedia.GraphTheory.FourColor.FourPortHiddenCircuitGluing

/-! # The exterior parity change forced by the canonical source exchange

Hidden components are included in every count. Sewing the original path
merges one pair of exterior components in the canonical field and none in
the forced marked branch. Spherical source parity therefore forces the
total exterior component count to change parity.
-/

namespace Mettapedia.GraphTheory.FourColor.L0HiddenCircuitParity

open FullereneL0ColourContract L0PathCircuitCount L0PhysicalCircuitCount
open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24KauffmanParity GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open BoundarySmallCutViability
open L0SewnCircuitCount (source outside pathColors)

noncomputable section

private theorem index_count : ∀ after pair,
    (if outsideIndex after pair = pathIndex after pair then 2 else 1) =
      expectedCount after pair := by decide +kernel

private theorem expected_sum : ∀ after,
    expectedCount after 0 + expectedCount after 1 + expectedCount after 2 =
      if after then 6 else 5 := by decide +kernel

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def exteriorCount (T : PortTangle V I (Fin 6)) (c : Coloring T) (pair : TaitColorPair) : Nat :=
  Nat.card (Quotient (componentSetoid (PortTangleCircuitMultigraph.circuit T c pair)))

def exteriorTotal (T : PortTangle V I (Fin 6)) (c : Coloring T) : Nat :=
  exteriorCount T c .redBlue + exteriorCount T c .redPurple + exteriorCount T c .bluePurple

variable (O : OpenTangleData V I (Fin 6))

theorem source_pair_count (cubic : (source O).IsCubic)
    (c : Coloring (outside O)) (proper : IsProper c) (after : Bool)
    (shape : word c = fieldWord after)
    (mates : ∀ pair, physicalMate (outside O)
      (isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
        FullereneL0Geometry.tree (Equiv.refl _) cubic)) c proper pair = fieldMate after pair)
    (C : (source O).EdgeColoring Color) (cp : (source O).IsTaitEdgeColoring C)
    (read : ∀ x, C ((source O).edgeOf (composeDartEquiv x)) =
      Sum.elim c.color (oldField (fieldWord after) pathColors).color x) (pair : Fin 3) :
    bicoloredComponentCount C (pairOf pair).colors.1 (pairOf pair).colors.2 + 2 =
      exteriorCount (outside O) c (pairOf pair) + expectedCount after pair := by
  let oc := isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
    FullereneL0Geometry.tree (Equiv.refl _) cubic)
  have count := FourPortHiddenCircuitGluing.component_count (outsideGraph (outside O) c pair)
    (pathPair pair) (outsidePort (outside O) after pair) (pathPort after pair)
    (outsideIndex after pair) (pathIndex after pair) (path_visible after pair)
    (physical_port_profile (outside O) oc c proper after shape mates pair)
    (path_port_profile after pair)
  rw [index_count] at count
  rw [L0SewnCircuitCount.source_count O c after C read cubic cp shape pair]
  exact count

theorem source_total_count (cubic : (source O).IsCubic)
    (c : Coloring (outside O)) (proper : IsProper c) (after : Bool)
    (shape : word c = fieldWord after)
    (mates : ∀ pair, physicalMate (outside O)
      (isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
        FullereneL0Geometry.tree (Equiv.refl _) cubic)) c proper pair = fieldMate after pair)
    (C : (source O).EdgeColoring Color) (cp : (source O).IsTaitEdgeColoring C)
    (read : ∀ x, C ((source O).edgeOf (composeDartEquiv x)) =
      Sum.elim c.color (oldField (fieldWord after) pathColors).color x) :
    formationCurveCount C red blue purple + 6 =
      exteriorTotal (outside O) c + (if after then 6 else 5) := by
  have h0 := source_pair_count O cubic c proper after shape mates C cp read 0
  have h1 := source_pair_count O cubic c proper after shape mates C cp read 1
  have h2 := source_pair_count O cubic c proper after shape mates C cp read 2
  change bicoloredComponentCount C red blue + 2 =
    exteriorCount (outside O) c .redBlue + expectedCount after 0 at h0
  change bicoloredComponentCount C red purple + 2 =
    exteriorCount (outside O) c .redPurple + expectedCount after 1 at h1
  change bicoloredComponentCount C blue purple + 2 =
    exteriorCount (outside O) c .bluePurple + expectedCount after 2 at h2
  have total := expected_sum after
  unfold formationCurveCount exteriorTotal
  omega

private theorem rb_valid : ValidColorPair red blue := by
  unfold ValidColorPair
  decide +kernel

/-- This is a parity change of the complete exterior component count,
not merely a change of boundary-visible paths. -/
theorem exterior_parity_changes
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (twoSided : OrbitFacesTwoSided (source O))
    (c d : Coloring (outside O)) (cp : IsProper c) (dp : IsProper d)
    (wordC : word c = fieldWord false) (wordD : word d = fieldWord true)
    (matesC : ∀ pair, physicalMate (outside O)
      (isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
        FullereneL0Geometry.tree (Equiv.refl _) sphere.spherical.cubic)) c cp pair = fieldMate false pair)
    (matesD : ∀ pair, physicalMate (outside O)
      (isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
        FullereneL0Geometry.tree (Equiv.refl _) sphere.spherical.cubic)) d dp pair = fieldMate true pair)
    (partialSwap : ∀ x, d.color x = c.color x ∨ d.color x = Equiv.swap red blue (c.color x)) :
    exteriorTotal (outside O) d % 2 ≠ exteriorTotal (outside O) c % 2 := by
  obtain ⟨C,hC,readC⟩ := L0ClosedComponentSupply.complete O c cp false wordC
  obtain ⟨D,hD,readD⟩ := L0ClosedComponentSupply.complete O d dp true wordD
  have before := source_total_count O sphere.spherical.cubic c cp false wordC matesC C hC readC
  have after := source_total_count O sphere.spherical.cubic d dp true wordD matesD D hD readD
  have parity := RotationPartialSwapParity.pointwise (source O) injective sphere twoSided
    rb_valid C D hC (L0ClosedComponentSupply.completed_partial_swap O c d partialSwap C D readC readD)
  change formationCurveCount D red blue purple % 2 = formationCurveCount C red blue purple % 2 at parity
  simp only [Bool.false_eq_true,ite_false,ite_true] at before after
  omega

end
end Mettapedia.GraphTheory.FourColor.L0HiddenCircuitParity
