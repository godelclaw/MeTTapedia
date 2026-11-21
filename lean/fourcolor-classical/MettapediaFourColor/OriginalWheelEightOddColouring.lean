import MettapediaFourColor.NativeEightOddColouring
import MettapediaFourColor.OriginalWheelNativeDomain
import MettapediaFourColor.OriginalLowOddTransport
import MettapediaFourColor.SourceExceptionalOddCount

/-!
# Four absorbed original pentagons close an actual wheel entry

The contracted geometric cluster contains the hub, the matched petals and
their rigid hats. Every absorbed degree-five vertex pays one of the twelve
original pentagons. Exact original labels show that the remaining native
odd vertices are distinct unabsorbed pentagons. Four absorbed pentagons
therefore put the actual quotient in the closed eight-odd domain.
The complete native colouring reconstructs the original sphere, preserving
every retained observation outside the petals. No recursive colouring
hypothesis or independent choice of boundary colours is used.
-/
namespace FourColor.OriginalWheelEightOddColouring
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness OriginalWheelFacialEntry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (source : Data G)
  (sphere : SphericalSixStarSupply.Sphere G source)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (entry : Entry source)

local instance : Finite entry.normal.Dart := entry.normal.finite
local instance : Fintype entry.normal.Dart := Fintype.ofFinite _
local instance : DecidableEq entry.normal.Dart := entry.normal.decEq
local instance : Finite (plain source entry).normal.Dart := entry.normal.finite
local instance : Fintype (plain source entry).normal.Dart := Fintype.ofFinite _
local instance : DecidableEq (plain source entry).normal.Dart := entry.normal.decEq

local notation "P" => CoreWheelEntry.occurrence source entry.geometry entry.point entry.six
  entry.profile (by decide : Even (1+5))
local notation "R" => rotation source entry
local notation "L" => NativeWheelCurvature.labels source entry.geometry entry.point entry.six
  entry.profile (by decide) entry.normal.toForm sphere
local notation "c" => Equiv.symm L
  (CoreWheelRemote.quotient P (MatchedWheelOccurrence.Data.hub P))
local notation "outer" => OriginalWheelNativeSphere.point source (plain source entry)

/-- Actual original pentagons in the geometric wheel cluster. -/
def absorbed : Finset V := Finset.univ.filter (fun v => v ∈ (P).cluster ∧ G.degree v = 5)

include sphere degrees in
theorem joint_count : (absorbed source entry).card +
    (NativeCoreParity.oddOutside R c).card ≤ 12 := by
  let Q := OriginalWheelSourceImage.quotient source entry.geometry entry.point entry.six
    entry.profile (by decide) entry.normal.toForm sphere
  let A := OriginalWheelOddAncestry.data source entry.geometry entry.point entry.six
    entry.profile (by decide) entry.normal sphere degrees outer c ((L).apply_symm_apply _)
  have readback : ∀ v, v ≠ c → Q (A.vertex v) = v := by
    intro v _
    exact OriginalWheelLowOddSource.readback source entry.geometry entry.point entry.six
      entry.profile (by decide) entry.normal sphere degrees outer c
      ((L).apply_symm_apply _) v
  have count := SourceExceptionalOddCount.count source sphere degrees R c Q A.vertex
    A.injective readback ∅ (fun v away odd => Or.inl ((A.parity v away).mp odd))
  have exactSet : SourceCollapsedRegionAccount.pentagons (G := G) Q c =
      absorbed source entry := by
    ext v
    simp only [SourceCollapsedRegionAccount.pentagons,absorbed,Finset.mem_filter,
      Finset.mem_univ,true_and]
    rw [OriginalWheelSourceImage.core_fibre source entry.geometry entry.point entry.six
      entry.profile (by decide) entry.normal.toForm sphere c ((L).apply_symm_apply _) v]
  rw [exactSet] at count
  exact count

include sphere degrees in
theorem native_colour (four : 4 ≤ (absorbed source entry).card) :
    (rotationPrimalGraph R).Colorable 4 := by
  have frame := NativeWheelCurvature.frame source entry.geometry entry.point entry.six
    entry.profile (by decide) entry.normal.toForm outer sphere degrees c
    ((L).apply_symm_apply _)
  have count := joint_count source sphere degrees entry
  exact NativeEightOdd.colourable R c
    (OriginalWheelNativeSphere.geometry source (plain source entry))
    frame.1 frame.2.1 (by omega)

include sphere degrees in
theorem reconstruct (four : 4 ≤ (absorbed source entry).card) :
    ∃ full : G.Coloring (Fin 4), ∀ e,
      (∀ j, (entry.normal.projection e).val.fst ≠ (P).petal j) →
        full (entry.normal.projection e).val.fst =
          (native_colour source sphere degrees entry four).some ((R).vertOf e) := by
  exact OriginalWheelNativeDomain.reconstruct source sphere entry _

include sphere degrees in
theorem supplied (four : 4 ≤ (absorbed source entry).card) : G.Colorable 4 := by
  obtain ⟨whole,_⟩ := reconstruct source sphere degrees entry four
  exact ⟨whole⟩

end
end FourColor.OriginalWheelEightOddColouring
