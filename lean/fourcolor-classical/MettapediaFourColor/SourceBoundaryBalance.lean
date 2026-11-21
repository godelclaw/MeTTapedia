import MettapediaFourColor.SourceFaceFrontier
import MettapediaFourColor.SignedFaceBoundary

/-!
# The actual oriented source frontier has zero divergence

At each original vertex, the numbers of incoming and outgoing selected
face exits agree. The proof specializes the signed facial-boundary
identity to the indicator of the selected faces. It does not assume a
simple boundary or that the selected faces form a connected region.
-/
namespace FourColor.SourceBoundaryBalance

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (faces : Finset (OrbitFace rotation.toRotationSystem))

def outgoing (v : V) : Finset G.Dart :=
  (SourceFaceFrontier.exits rotation faces).filter (fun d => d.fst = v)

def incoming (v : V) : Finset G.Dart :=
  (SourceFaceFrontier.exits rotation faces).filter (fun d => d.snd = v)

local notation "R" => rotation.toRotationSystem

theorem balance (v : V) : (outgoing rotation faces v).card = (incoming rotation faces v).card := by
  let exits := SourceFaceFrontier.exits rotation faces
  let values (f : OrbitFace R) : ℤ := if f ∈ faces then 1 else 0
  have pointwise (d : G.Dart) : SignedFaceBoundary.coefficient R values d =
      (if d ∈ exits then (1 : ℤ) else 0) - (if d.symm ∈ exits then (1 : ℤ) else 0) := by
    have member (e : G.Dart) : e ∈ exits ↔
        dartOrbitFace R e ∈ faces ∧ dartOrbitFace R e.symm ∉ faces := by
      simp only [exits,SourceFaceFrontier.exits,Finset.mem_filter,Finset.mem_univ,true_and]
    change (if dartOrbitFace R d ∈ faces then (1 : ℤ) else 0) -
      (if dartOrbitFace R d.symm ∈ faces then (1 : ℤ) else 0) = _
    simp only [member,SimpleGraph.Dart.symm_symm]
    by_cases first : dartOrbitFace R d ∈ faces <;>
      by_cases second : dartOrbitFace R d.symm ∈ faces <;> simp [first,second]
  have positive : (∑ d ∈ (R).dartsAt v, if d ∈ exits then (1 : ℤ) else 0) =
      ((outgoing rotation faces v).card : ℤ) := by
    rw [Finset.sum_boole]
    congr 1
    apply congrArg Finset.card
    ext d
    simp only [outgoing,RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_comm
  have negative : (∑ d ∈ (R).dartsAt v, if d.symm ∈ exits then (1 : ℤ) else 0) =
      ((incoming rotation faces v).card : ℤ) := by
    rw [Finset.sum_boole]
    congr 1
    apply Finset.card_bij (fun d _ => d.symm)
    · intro d member
      obtain ⟨atVertex,selected⟩ := Finset.mem_filter.mp member
      have source : d.fst = v := (Finset.mem_filter.mp atVertex).2
      exact Finset.mem_filter.mpr ⟨selected,source⟩
    · intro a _ b _ same
      simpa only [SimpleGraph.Dart.symm_symm] using congrArg SimpleGraph.Dart.symm same
    · intro d member
      obtain ⟨selected,target⟩ := Finset.mem_filter.mp member
      refine ⟨d.symm,Finset.mem_filter.mpr ⟨?_,?_⟩,SimpleGraph.Dart.symm_symm d⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,target⟩
      · simpa only [SimpleGraph.Dart.symm_symm] using selected
  have zero := SignedFaceBoundary.divergence R values v
  simp_rw [pointwise] at zero
  rw [Finset.sum_sub_distrib,positive,negative] at zero
  omega

end
end FourColor.SourceBoundaryBalance
