import Mettapedia.GraphTheory.FourColor.L0NativeEndFaces
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCurvatureBulk
import Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided
import Mettapedia.GraphTheory.FourColor.PhysicalForkCodeFaces
import Mettapedia.GraphTheory.FourColor.RotationFaceDual

/-! # Interior pentagons retained by the native L₀ exterior

The six ordered boundary sectors account for every face meeting the
removed path. At least six of the sphere's twelve pentagons therefore
remain wholly in the exterior. The dual retains each such pentagon's
odd wheel, so it has no proper three-colouring. This excludes a
three-colourable-dual mixing hypothesis; it asserts no repair history.
-/

namespace Mettapedia.GraphTheory.FourColor.L0InteriorPentagons

open Equiv Equiv.Perm
open GoertzelV24OpenTangleComposition GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceTwoSided
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24TwoEdgeCutMinimality
open OpenTangleMarkedFace OpenTangleInteriorFaces FullereneL0Geometry
open PhysicalForkCodeFaces L0ShoreBoundary GoertzelV24HexPathExtraction

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

abbrev source := O.composeRotationSystem tree (Equiv.refl (Fin 6))

def boundaryFaces : Finset (OrbitFace (source O)) :=
  Finset.univ.image fun p : Fin 6 =>
    dartOrbitFace (source O) (composeDartEquiv (.inl (.inr p)))

theorem boundaryFaces_card : (boundaryFaces O).card ≤ 6 := by
  exact (Finset.card_image_le).trans (by simp)

private theorem tree_sector_cover : ∀ d : FullereneL0ColourContract.OldD,
    ∃ p : Fin 6, (chart tree cycle⁻¹).SameCycle (.inl p) (.inr d) := by
  decide +kernel

theorem piece_face_mem_boundary
    (code : shoreReturn O (Equiv.refl (Fin 6)) = cycle⁻¹)
    (d : FullereneL0ColourContract.OldD) :
    dartOrbitFace (source O) (composeDartEquiv (.inr d)) ∈ boundaryFaces O := by
  obtain ⟨p,hp⟩ := tree_sector_cover d
  have same := (right_sameCycle O tree (Equiv.refl (Fin 6)) p d).mpr (by
    change (chart tree (shoreReturn O (Equiv.refl (Fin 6)))).SameCycle _ _
    rw [code]
    exact hp)
  apply Finset.mem_image.mpr
  refine ⟨p,Finset.mem_univ _,?_⟩
  exact Quotient.sound same

theorem interior_dart
    (code : shoreReturn O (Equiv.refl (Fin 6)) = cycle⁻¹)
    (f : OrbitFace (source O)) (away : f ∉ boundaryFaces O)
    (d : (source O).D) (onFace : dartOrbitFace (source O) d = f) :
    ∃ i : I, d = composeDartEquiv (.inl (.inl i)) := by
  obtain ⟨x,rfl⟩ := composeDartEquiv.surjective d
  rcases x with (i | p) | d
  · exact ⟨i,rfl⟩
  · apply False.elim
    apply away
    rw [← onFace]
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
  · exact (away (onFace ▸ piece_face_mem_boundary O code d)).elim

/-- The actual dual edges retained after deleting the three internal
path edges. Seam edges retain their original source-face endpoints. -/
def exteriorDual : _root_.SimpleGraph (OrbitFace (source O)) where
  Adj f g := f ≠ g ∧ ∃ x : I ⊕ Fin 6,
    let d : (source O).D := composeDartEquiv (.inl x)
    (dartOrbitFace (source O) d = f ∧ dartOrbitFace (source O) ((source O).alpha d) = g) ∨
    (dartOrbitFace (source O) d = g ∧ dartOrbitFace (source O) ((source O).alpha d) = f)
  symm := ⟨by
    rintro f g ⟨ne,x,h | h⟩
    · exact ⟨ne.symm,x,Or.inr h⟩
    · exact ⟨ne.symm,x,Or.inl h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem outside_adj (two : OrbitFacesTwoSided (source O)) (x : I ⊕ Fin 6) :
    (exteriorDual O).Adj
      (dartOrbitFace (source O) (composeDartEquiv (.inl x)))
      (dartOrbitFace (source O) ((source O).alpha (composeDartEquiv (.inl x)))) :=
  ⟨two _,x,Or.inl ⟨rfl,rfl⟩⟩

theorem retained_source_edges (two : OrbitFacesTwoSided (source O)) :
    exteriorDual O ≤ RotationFaceDual.graph (source O) := by
  rintro f g ⟨_,x,h | h⟩
  · rcases h with ⟨rfl,rfl⟩
    exact RotationFaceDual.alpha_adj (source O) two _
  · rcases h with ⟨rfl,rfl⟩
    exact (RotationFaceDual.alpha_adj (source O) two _).symm

private theorem outside_rho (x : I ⊕ Fin 6) :
    (source O).rho (composeDartEquiv (.inl x)) = composeDartEquiv (.inl (O.rho x)) := by
  change composeDartEquiv ((Equiv.sumCongr O.rho tree.rho)
    (composeDartEquiv.symm (composeDartEquiv (.inl x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def pentagonFaces : Finset (OrbitFace (source O)) :=
  Finset.univ.filter fun f => (orbitFaceDarts (source O) f).card = 5

/-- Curvature supplies pentagons independently of every colouring. -/
theorem pentagonFaces_card (sphere : BridgelessSphericalCubicMapData (source O))
    (faces : ∀ d, ((source O).faceOrbit d).card = 5 ∨
      ((source O).faceOrbit d).card = 6) :
    (pentagonFaces O).card = 12 := by
  have two := GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided
    (source O) sphere
  have simple := orbitFaceBoundarySimple_of_twoSided (source O) two
  have full : OrbitFaceFullerene (source O) := by
    intro f
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (source O) f
    rw [simple,orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact faces d
  have eq : pentagonFaces O = faceDefectSet (orbitFaceBoundary (source O)) Finset.univ := by
    ext f
    simp only [pentagonFaces,Finset.mem_filter,Finset.mem_univ,true_and,
      mem_faceDefectSet_iff]
    rw [simple]
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (source O) f
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    rcases faces d with h | h <;> simp [h]
  rw [eq]
  exact orbitFaceDefectSet_card_eq_twelve_of_fullerene (source O)
    sphere.spherical simple full

/-- At most six pentagons can meet the path's ordered sectors. -/
theorem at_least_six_interior_pentagons
    (sphere : BridgelessSphericalCubicMapData (source O))
    (faces : ∀ d, ((source O).faceOrbit d).card = 5 ∨
      ((source O).faceOrbit d).card = 6) :
    6 ≤ (pentagonFaces O \ boundaryFaces O).card := by
  have bound := boundaryFaces_card O
  have total := pentagonFaces_card O sphere faces
  have remaining := Finset.card_le_card_sdiff_add_card
    (s := pentagonFaces O) (t := boundaryFaces O)
  omega

private theorem pentagon_colour_obstruction : ∀ (p : Fin 3) (c : Fin 5 → Fin 3),
    (∀ i, p ≠ c i) → (∀ i, c i ≠ c (i + 1)) → False := by
  decide +kernel

/-- A retained pentagon carries its actual surrounding odd wheel. In
particular, no three-colouring of the retained dual can exist. -/
theorem interior_pentagon_obstructs_three_colouring
    (code : shoreReturn O (Equiv.refl (Fin 6)) = cycle⁻¹)
    (two : OrbitFacesTwoSided (source O)) (cubic : Cubic3 (source O))
    (f : OrbitFace (source O)) (away : f ∉ boundaryFaces O)
    (pentagon : (orbitFaceDarts (source O) f).card = 5) :
    ¬ (exteriorDual O).Colorable 3 := by
  obtain ⟨d,hd⟩ := exists_dartOrbitFace_eq (source O) f
  have five : ((source O).faceOrbit d).card = 5 := by
    rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,hd]
    exact pentagon
  have period := (GoertzelV24HexFaceRungType.faceOrbit_isCycleOn (source O) d).pow_card_apply
    ((source O).mem_faceOrbit_self d)
  rw [five] at period
  simp only [pow_succ,pow_zero,one_mul,Equiv.Perm.mul_apply] at period
  let ds : Fin 5 → (source O).D := ![d,
    (source O).phi d,
    (source O).phi ((source O).phi d),
    (source O).phi ((source O).phi ((source O).phi d)),
    (source O).phi ((source O).phi ((source O).phi ((source O).phi d)))]
  have step (i : Fin 5) : (source O).phi (ds i) = ds (i + 1) := by
    fin_cases i <;> first | rfl | exact period
  have onFace (i : Fin 5) : dartOrbitFace (source O) (ds i) = f := by
    fin_cases i <;>
      simp [ds,dartOrbitFace_phi_eq,hd,-RotationSystem.phi_apply]
  let neighbours : Fin 5 → OrbitFace (source O) :=
    fun i => dartOrbitFace (source O) ((source O).alpha (ds i))
  have centre (i : Fin 5) : (exteriorDual O).Adj f (neighbours i) := by
    obtain ⟨e,he⟩ := interior_dart O code f away (ds i) (onFace i)
    have adj := outside_adj O two (.inl e)
    rw [← he,onFace i] at adj
    exact adj
  have around (i : Fin 5) : (exteriorDual O).Adj (neighbours i) (neighbours (i + 1)) := by
    obtain ⟨e,he⟩ := interior_dart O code f away (ds i) (onFace i)
    let k := (source O).rho ((source O).phi (ds i))
    let x : I ⊕ Fin 6 := O.rho (O.rho (.inl (O.interiorAlpha e)))
    have kept : composeDartEquiv (.inl x) = k := by
      dsimp [k,x]
      rw [he]
      change composeDartEquiv (.inl (O.rho (O.rho (.inl (O.interiorAlpha e))))) =
        (source O).rho ((source O).rho (composeDartEquiv (.inl (.inl (O.interiorAlpha e)))))
      rw [outside_rho,outside_rho]
    have front : dartOrbitFace (source O) k = neighbours (i + 1) := by
      change dartOrbitFace (source O) ((source O).rho ((source O).phi (ds i))) = _
      rw [step]
      exact (by simpa only [RotationSystem.phi_apply,(source O).alpha_involutive] using
        dartOrbitFace_phi_eq (source O) ((source O).alpha (ds (i + 1))))
    have back : dartOrbitFace (source O) ((source O).alpha k) = neighbours i := by
      calc
        _ = dartOrbitFace (source O) ((source O).phi ((source O).alpha k)) :=
          (dartOrbitFace_phi_eq (source O) _).symm
        _ = neighbours i := by
          rw [RotationSystem.phi_apply,(source O).alpha_involutive]
          change dartOrbitFace (source O)
            ((source O).rho ((source O).rho ((source O).rho ((source O).alpha (ds i))))) = _
          rw [cubic.cube]
    have adj := outside_adj O two x
    rw [kept,front,back] at adj
    exact adj.symm
  rintro ⟨colouring⟩
  exact pentagon_colour_obstruction (colouring f) (fun i => colouring (neighbours i))
    (fun i => colouring.valid (centre i)) (fun i => colouring.valid (around i))

/-- A native exterior's obstruction to three-colourability is supplied
by sphere curvature and its actual ordered sewing, without a colouring
or a selected pentagon as an input. -/
theorem native_not_three_colourable
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card = 5 ∨
      ((source O).faceOrbit d).card = 6)
    (newFaces : ∀ d,
      ((O.composeRotationSystem pentagons (Equiv.refl (Fin 6))).faceOrbit d).card ≤ 6) :
    ¬ (exteriorDual O).Colorable 3 := by
  have lower (d : (source O).D) : 5 ≤ ((source O).faceOrbit d).card := by
    rcases oldFaces d with h | h <;> omega
  have code := (L0NativeShoreGeometry.connected_and_cyclic O (Equiv.refl (Fin 6))
    three sphere lower newFaces).2
  have six := at_least_six_interior_pentagons O sphere oldFaces
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (pentagonFaces O \ boundaryFaces O).card by omega)
  have member := Finset.mem_sdiff.mp hf
  have five := (Finset.mem_filter.mp member.1).2
  exact interior_pentagon_obstructs_three_colouring O code
    (GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere)
    (cubic3_of _ sphere.spherical.cubic sphere.vertexRotationCyclic) f member.2 five

end
end Mettapedia.GraphTheory.FourColor.L0InteriorPentagons
