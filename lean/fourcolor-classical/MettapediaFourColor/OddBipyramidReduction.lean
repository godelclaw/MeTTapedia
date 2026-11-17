import MettapediaFourColor.ParityPairReduction
import MettapediaFourColor.FiniteBipyramid

/-!
# Odd bipyramids supply the parity-pair reduction

Any rim vertex has degree four, with the two nonadjacent poles opposite
in the actual rotation. Folding these poles together cancels both parity
defects. Thus the supplied operation applies to indecomposable odd-degree
spheres, beyond the Eulerian-piece and tetrahedral-assembly domain.
-/

namespace FourColor.OddBipyramidReduction

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar BipyramidDarts

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

def hubDart (i : I) : (system c root noFixed).D := (1,i)

theorem first_pole (i : I) : neighbour (system c root noFixed) (hubDart c root noFixed i) 0 =
    Sum.inr false := rfl

theorem second_pole (i : I) : neighbour (system c root noFixed) (hubDart c root noFixed i) 2 =
    Sum.inr true := rfl

theorem legal (i : I) : LegalPair (system c root noFixed) (hubDart c root noFixed i) := by
  exact ⟨by rw [first_pole,second_pole]; simp,
    by rw [first_pole,second_pole]; exact poles_not_adj c root noFixed false true⟩

theorem minimum (size : 4 ≤ Fintype.card I) : ∀ v, 4 ≤ degree (system c root noFixed) v := by
  rintro (i | pole)
  · rw [degree_rim]
  · cases pole
    · rwa [degree_north]
    · rwa [degree_south]

theorem paired (i : I) :
    Even (degree (system c root noFixed) (neighbour (system c root noFixed) (hubDart c root noFixed i) 0) +
      degree (system c root noFixed) (neighbour (system c root noFixed) (hubDart c root noFixed i) 2)) := by
  rw [first_pole,second_pole,degree_north,degree_south]
  exact ⟨Fintype.card I,rfl⟩

theorem away (i : I) : ∀ v,
    v ≠ neighbour (system c root noFixed) (hubDart c root noFixed i) 0 →
    v ≠ neighbour (system c root noFixed) (hubDart c root noFixed i) 2 →
      Even (degree (system c root noFixed) v) := by
  intro v hn hs
  rw [first_pole] at hn
  rw [second_pole] at hs
  rcases v with j | pole
  · rw [degree_rim]
    decide
  · cases pole
    · exact False.elim (hn rfl)
    · exact False.elim (hs rfl)

theorem four_colourable (rim : ∀ i j, c.SameCycle i j) (size : 4 ≤ Fintype.card I) :
    (rotationPrimalGraph (system c root noFixed)).Colorable 4 :=
  ParityPairReduction.four_colourable _ (hubDart c root noFixed root)
    (BipyramidDarts.geometry c root noFixed rim) (degree_rim c root noFixed root)
    (fun v => le_trans (by decide) (minimum c root noFixed size v)) (legal c root noFixed root)
    (paired c root noFixed root) (away c root noFixed root)

/-- An unbounded family of explicit odd-degree indecomposable consumers. -/
theorem odd_family (k : ℕ) :
    (FiniteBipyramid.graph (2*k+2)).Colorable 4 ∧
    IntrinsicCliqueAtoms.IsAtom (FiniteBipyramid.graph (2*k+2)) Finset.univ ∧
    ¬ EvenDegrees (FiniteBipyramid.system (2*k+2)) := by
  let c := FiniteBipyramid.cycle (2*k+2)
  have size : 4 ≤ Fintype.card (Fin ((2*k+2)+3)) := by simp
  refine ⟨four_colourable c 0 (FiniteBipyramid.no_fixed _) (FiniteBipyramid.cyclic _) size,
    BipyramidDarts.atomic c 0 (FiniteBipyramid.no_fixed _) size,?_⟩
  intro even
  have north := even (Sum.inr false)
  change Even (degree (system c 0 (FiniteBipyramid.no_fixed _)) (Sum.inr false)) at north
  rw [degree_north,Fintype.card_fin] at north
  obtain ⟨n,hn⟩ := north
  omega

theorem outside_even_assemblies (k : ℕ) :
    ¬ IntrinsicEulerianPieces.RecognizedPieces (FiniteBipyramid.graph (2*k+2)) Finset.univ := by
  intro recognized
  have atomic := (odd_family k).2.1
  have base := recognized Finset.univ
    ⟨Finset.Subset.rfl,atomic,fun t st ts _ => Finset.Subset.antisymm ts st⟩
  rcases base with small | ⟨_,_,even⟩
  · simp only [Finset.card_univ,FiniteBipyramid.vertices] at small
    omega
  · have parity := SphericalGraphIsomorphism.even
      (SphericalGraphIsomorphism.toUniv (G := FiniteBipyramid.graph (2*k+2))).symm even
    apply (odd_family k).2.2
    intro v
    change Even (degree (system (FiniteBipyramid.cycle (2*k+2)) 0
      (FiniteBipyramid.no_fixed (2*k+2))) v)
    rw [SimpleSphericalBacking.degree _ (BipyramidDarts.simple
      (FiniteBipyramid.cycle (2*k+2)) 0 (FiniteBipyramid.no_fixed _) (FiniteBipyramid.no_two _))]
    exact parity v

end
end FourColor.OddBipyramidReduction
