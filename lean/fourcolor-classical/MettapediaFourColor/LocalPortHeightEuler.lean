import MettapediaFourColor.LocalPortHeightFaces

/-!
# Euler counts the marks without listing the faces
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Fence
open Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided GoertzelV24FaceDualConnectedness
open GoertzelV24RotationTaitPotential
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {x y i j : V} {n d : ℕ} {a : Ink} {f q : Sym2 V → Ink}

open GoertzelV24OrbitFaceTwoSided

theorem twice (pair : PairingChange G C) : (marked G C).card = 2 * size C := by
  let T := Finset.univ.filter fun i => ¬Free C i
  have one : (marked G C).card = T.card := by
    refine Finset.card_bij (fun t _ => t.fst) ?_ ?_ ?_
    · intro t h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z => z t.snd
        (Finset.mem_filter.mp h).2⟩
    · rintro ⟨⟨u,v⟩,e⟩ h ⟨⟨i,j⟩,f⟩ k z
      change u = i at z
      subst i
      have l : v = j := pair.unique (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp k).2
      subst j
      rfl
    intro i h
    obtain ⟨j,t⟩ := not_forall_not.mp (Finset.mem_filter.mp h).2
    exact ⟨⟨(i,j),pair.sub t⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩,rfl⟩
  have a := Local.count pair
  have b := Finset.card_filter_add_card_filter_not (s := Finset.univ) (Free C)
  rw [Finset.card_univ] at b
  unfold rank at a
  unfold T at one
  omega

include sphere in
theorem Paired.six (h : Paired D C) (pair : PairingChange G C) : size C = 6 := by
  let R := D.toRotationSystem
  have simple := orbitFaceBoundarySimple_of_twoSided R
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere)
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun f _ => h f)
  have sizes : ∑ f, (orbitFaceBoundary R f).card = Fintype.card R.D :=
    (Finset.sum_congr rfl fun f _ => simple f).trans (sum_card_orbitFaceDarts_eq_card_darts R)
  rw [Finset.sum_add_distrib,sizes,total sphere,twice pair,
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at s
  have v := R.card_darts_eq_three_times_card_vertices sphere.spherical.cubic
  have e := R.card_darts_eq_twice_card_edges
  have a := sphere.spherical.euler
  unfold R at v e s
  omega

end Fence

end
end FourColor.Augment.Local.Port.Height
