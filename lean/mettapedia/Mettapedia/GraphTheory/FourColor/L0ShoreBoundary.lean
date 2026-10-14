import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry
import Mettapedia.GraphTheory.FourColor.OpenTangleBoundaryCycles
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexSeparation

/-! # Exterior components at the literal L₀ occurrence

Vertex connectivity forces at most two exterior components. Actual
first returns preserve those components, and the spherical sewing
formula constrains their joint boundary permutation.
-/

namespace Mettapedia.GraphTheory.FourColor.L0ShoreBoundary

open Equiv Equiv.Perm
open FullereneL0ColourContract FullereneL0Geometry
open GoertzelV24OpenTangleComposition GoertzelV24CompositeSeamMultigraph
open GoertzelV24CompositeSeamCubic GoertzelV24CanonicalHubCyclicity
open GoertzelV24BoundaryEssentialGluing GoertzelV24BoundaryEssentialGluing.Multigraph
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationMultigraphAdapter GoertzelV24MultigraphTransport
open GoertzelV24PermutationOrbitSurgery GoertzelV24MapEulerBound
open OpenTangleMarkedFace OpenTanglePortReplacement OpenTangleReplacementEuler
open OpenTangleEulerPresentation OpenTangleRewireFaces OpenTangleVertexReflection
open OpenTangleVertexSeparation SerialTangleFaceTransfer SerialTangleFaceCode
open GoertzelV24OrderedCutFaceReturnProfile GoertzelV24SeamFaceArc
open GoertzelV24CompositeSphericity GoertzelV24RetainedSpliceFaceCount

noncomputable section
attribute [local instance] Classical.propDecidable

def cycle : Perm (Fin 6) where
  toFun p := p + 1
  invFun p := p - 1
  left_inv p := by simp
  right_inv p := by simp

theorem cycle_all (p q : Fin 6) : cycle.SameCycle p q := by
  have finite : ∀ p q : Fin 6, ∃ n : Fin 6, (cycle ^ n.val) p = q := by decide +kernel
  obtain ⟨n, hn⟩ := finite p q
  exact ⟨(n.val : Int), by rw [zpow_natCast]; exact hn⟩

theorem cycle_count : orbitCount cycle = 1 :=
  BoundaryAlternatingCycles.orbit_count_one cycle cycle_all

theorem tree_code : returnCode tree = cycle := Equiv.ext tree_return

def disconnectedReturn : Perm (Fin 6) where
  toFun p := ![2, 0, 1, 5, 3, 4] p
  invFun p := ![1, 2, 0, 4, 5, 3] p
  left_inv := by decide +kernel
  right_inv := by decide +kernel

variable {V I L : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  (outside : OpenTangleData V I L) (seam : L ≃ Fin 6)

abbrev ShoreComponents := Components (sideMultigraph outside)

def shoreLabel (p : Fin 6) : ShoreComponents outside :=
  portComponent (sideMultigraph outside) outside.boundaryVert (seam.symm p)

def shoreReturn : Perm (Fin 6) := seam.permCongr (returnCode outside)

def ThreeConnectedSource : Prop :=
  ∀ removed : Finset (V ⊕ Fin 4), removed.card ≤ 2 →
    ((rotationPrimalGraph (outside.composeRotationSystem tree seam)).induce
      {v | v ∉ removed}).Connected

theorem source_vertex_paths (h : ThreeConnectedSource outside seam) :
    ConnectedAfterTwo (seamGlue outside tree seam) :=
  connectedAfterTwo_of_iso (compositeIso outside tree seam) (fun _ => rfl)
    (connectedAfterTwo_of_primal _ h)

theorem component_bound (h : ThreeConnectedSource outside seam) :
    Nat.card (ShoreComponents outside) ≤ 2 := by
  have bound := component_count_bound (sideMultigraph outside) (sideMultigraph tree)
    outside.boundaryVert (fun p => tree.boundaryVert (seam p))
    (source_vertex_paths outside seam h) (by decide)
  change 3 * Nat.card (ShoreComponents outside) ≤ Fintype.card L at bound
  have ports := Fintype.card_congr seam
  simp only [Fintype.card_fin] at ports
  omega

theorem distinct_owner_attachments (h : ThreeConnectedSource outside seam)
    (c : ShoreComponents outside) :
    3 ≤ ((Finset.univ.filter fun p => shoreLabel outside seam p = c).image
      tree.boundaryVert).card := by
  have three := three_attachment_vertices (sideMultigraph outside) (sideMultigraph tree)
    outside.boundaryVert (fun p => tree.boundaryVert (seam p))
    (source_vertex_paths outside seam h) (by decide) c
  have same : attachmentVertices (sideMultigraph outside) outside.boundaryVert
      (fun p => tree.boundaryVert (seam p)) c =
        (Finset.univ.filter fun p => shoreLabel outside seam p = c).image
          tree.boundaryVert := by
    ext v
    simp only [attachmentVertices, componentPorts, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, hv⟩
      exact ⟨seam p, by simpa [shoreLabel] using hp, hv⟩
    · rintro ⟨p, hp, hv⟩
      exact ⟨seam.symm p, hp, by simpa using hv⟩
  rwa [same] at three

theorem shoreLabel_surjective (h : ThreeConnectedSource outside seam) :
    Function.Surjective (shoreLabel outside seam) := by
  have visible := portComponent_surjective (sideMultigraph outside) (sideMultigraph tree)
    outside.boundaryVert (fun p => tree.boundaryVert (seam p))
    (source_vertex_paths outside seam h) (by decide)
  intro c
  obtain ⟨p, hp⟩ := visible c
  exact ⟨seam p, by simpa [shoreLabel] using hp⟩

private theorem phi_component (d : I ⊕ L) :
    component outside (openPhi outside d) = component outside d := by
  change component outside (outside.rho (alpha outside d)) = _
  exact (congrArg (Quotient.mk _) (outside.vert_rho (alpha outside d))).trans
    (component_alpha outside d)

theorem return_preserves_component (p : Fin 6) :
    shoreLabel outside seam (shoreReturn outside seam p) = shoreLabel outside seam p := by
  let d : {d : I ⊕ L // Boundary d} := ⟨.inr (seam.symm p), trivial⟩
  have invariant : ∀ n : Nat,
      component outside ((openPhi outside ^ n) d.val) = component outside d.val := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, phi_component, ih]
  have next : component outside (nextHitPerm (openPhi outside) Boundary d).val =
      component outside d.val := invariant _
  simp only [shoreLabel, shoreReturn, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, returnCode, Equiv.apply_symm_apply]
  change component outside (.inr
    ((boundaryCoordinate I L) (nextHitPerm (openPhi outside) Boundary d))) =
      component outside d.val
  have recover : Sum.inr ((boundaryCoordinate I L)
      (nextHitPerm (openPhi outside) Boundary d)) =
        (nextHitPerm (openPhi outside) Boundary d).val :=
    congrArg Subtype.val ((boundaryCoordinate I L).symm_apply_apply _)
  rwa [recover]

/-- Exact spherical mass, allowing a disconnected exterior and several
boundary cycles. -/
theorem spherical_mass
    (hs : compositeEuler outside tree seam = 2) :
    eulerMass outside = 14 + 2 * (orbitCount (shoreReturn outside seam) : Int) -
      2 * orbitCount (cycle * shoreReturn outside seam) := by
  have faces := OpenTangleBoundaryCycles.face_count outside tree seam
  rw [tree_faces, tree_code, cycle_count] at faces
  have sameCount := card_permCongr_partition_parts seam (returnCode outside)
  rw [← OpenTangleEulerPresentation.orbitCount_eq_parts] at sameCount
  rw [← OpenTangleEulerPresentation.orbitCount_eq_parts] at sameCount
  change orbitCount (shoreReturn outside seam) = orbitCount (returnCode outside) at sameCount
  have edges := two_mul_card_edge (outside.composeRotationSystem tree seam)
  change 2 * Fintype.card (compositeDarts outside tree seam).Edge =
    Fintype.card (GoertzelV24RotationSpliceConstructor.MatchedSeam.Dart
      (I ⊕ OldI) L (Fin 6)) at edges
  simp only [GoertzelV24RotationSpliceConstructor.MatchedSeam.Dart,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at edges
  have ports := Fintype.card_congr seam
  simp only [Fintype.card_fin] at ports
  change (Fintype.card (V ⊕ Fin 4) : Int) -
    Fintype.card (compositeDarts outside tree seam).Edge +
    Fintype.card (GoertzelV24FaceOrbitIncidence.OrbitFace
      (outside.composeRotationSystem tree seam)) = 2 at hs
  simp only [Fintype.card_sum, Fintype.card_fin] at hs
  unfold eulerMass
  change _ + orbitCount (returnCode outside) + 1 = _ + 1 +
    orbitCount (cycle * shoreReturn outside seam) at faces
  omega

theorem return_orbits_ge_components (h : ThreeConnectedSource outside seam) :
    Nat.card (ShoreComponents outside) ≤ orbitCount (shoreReturn outside seam) := by
  letI : Fintype (ShoreComponents outside) := Fintype.ofFinite _
  have same : ∀ {x y}, (shoreReturn outside seam).SameCycle x y →
      shoreLabel outside seam x = shoreLabel outside seam y := by
    intro x y same
    obtain ⟨n, rfl⟩ := same.exists_nat_pow_eq
    clear same
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, return_preserves_component, ih]
  let f : Quotient (SameCycle.setoid (shoreReturn outside seam)) →
      ShoreComponents outside := Quotient.lift (shoreLabel outside seam) (fun _ _ => same)
  have surj : Function.Surjective f := by
    intro c
    obtain ⟨p, hp⟩ := shoreLabel_surjective outside seam h c
    exact ⟨Quotient.mk _ p, hp⟩
  simpa only [Nat.card_eq_fintype_card, orbitCount] using
    Fintype.card_le_of_surjective f surj

/-- The two possible component counts force specific sewn cycle counts. -/
theorem component_cycle_counts (hthree : ThreeConnectedSource outside seam)
    (hmap : BridgelessSphericalCubicMapData (outside.composeRotationSystem tree seam)) :
    (Nat.card (ShoreComponents outside) = 1 ∧
      orbitCount (cycle * shoreReturn outside seam) = 6) ∨
    (Nat.card (ShoreComponents outside) = 2 ∧
      orbitCount (cycle * shoreReturn outside seam) = 5) := by
  have cBound := component_bound outside seam hthree
  have rBound := return_orbits_ge_components outside seam hthree
  have sumBound := BoundaryAlternatingCycles.cycle_sum_bound
    (shoreReturn outside seam) cycle cycle_all
  have hc := exterior_rotationCyclic outside tree seam hmap.vertexRotationCyclic
  have hs := vertOf_surjective_of_openIsCubic outside
    (exterior_isCubic outside tree seam hmap.spherical.cubic)
  have massBound := OpenTangleEulerPresentation.defect_nonneg outside hc hs
  change 0 ≤ 4 * (Nat.card (ShoreComponents outside) : Int) - eulerMass outside at massBound
  rw [spherical_mass outside seam hmap.spherical.euler] at massBound
  have positive : 0 < Nat.card (ShoreComponents outside) := by
    letI : Fintype (ShoreComponents outside) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr
      ⟨Quotient.mk _ (outside.boundaryVert (seam.symm 0))⟩
  simp only [Fintype.card_fin] at sumBound
  omega

private theorem permutation_of_full_orbits (p : Perm (Fin 6))
    (hc : orbitCount p = 6) : p = 1 := by
  obtain ⟨edges, _, _, hp, hlen⟩ :=
    Mettapedia.GraphTheory.PermSwapDecomposition.exists_swapProduct_eq p
  have empty : edges = [] := List.length_eq_zero_iff.mp (by simp_all)
  simpa [empty, swapProduct] using hp.symm

theorem connected_return (hc : Nat.card (ShoreComponents outside) = 1)
    (hthree : ThreeConnectedSource outside seam)
    (hmap : BridgelessSphericalCubicMapData (outside.composeRotationSystem tree seam)) :
    shoreReturn outside seam = cycle⁻¹ := by
  have cases := component_cycle_counts outside seam hthree hmap
  have full : orbitCount (cycle * shoreReturn outside seam) = 6 := by
    rcases cases with ⟨_, full⟩ | ⟨bad, _⟩
    · exact full
    · omega
  exact eq_inv_of_mul_eq_one_right (permutation_of_full_orbits _ full)

private theorem disconnected_label_law :
    ∀ (i j : Fin 6) (label : Fin 6 → Bool),
      (∀ b, 3 ≤ ((Finset.univ.filter fun p => label p = b).image
        tree.boundaryVert).card) →
      (∀ p, label ((cycle⁻¹ * swap i j) p) = label p) →
      cycle⁻¹ * swap i j = disconnectedReturn := by
  decide +kernel

/-- There is exactly one disconnected return compatible with the actual
attachments and spherical sewing. This is a six-port geometry check,
not a colouring certificate. -/
theorem disconnected_return (hc : Nat.card (ShoreComponents outside) = 2)
    (hthree : ThreeConnectedSource outside seam)
    (hmap : BridgelessSphericalCubicMapData (outside.composeRotationSystem tree seam)) :
    shoreReturn outside seam = disconnectedReturn := by
  have cases := component_cycle_counts outside seam hthree hmap
  have five : orbitCount (cycle * shoreReturn outside seam) = 5 := by
    rcases cases with ⟨bad, _⟩ | ⟨_, five⟩
    · omega
    · exact five
  obtain ⟨edges, _, _, hp, hlen⟩ :=
    Mettapedia.GraphTheory.PermSwapDecomposition.exists_swapProduct_eq
      (cycle * shoreReturn outside seam)
  have length : edges.length = 1 := by simp only [Fintype.card_fin] at hlen; omega
  obtain ⟨⟨i, j⟩, rfl⟩ := List.length_eq_one_iff.mp length
  have swapped : cycle * shoreReturn outside seam = swap i j := by
    simpa [swapProduct] using hp.symm
  have code : shoreReturn outside seam = cycle⁻¹ * swap i j := by
    rw [← swapped, ← mul_assoc, inv_mul_cancel, one_mul]
  letI : Fintype (ShoreComponents outside) := Fintype.ofFinite _
  let equiv : ShoreComponents outside ≃ Bool :=
    (Fintype.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using hc)).trans
      finTwoEquiv
  let label : Fin 6 → Bool := fun p => equiv (shoreLabel outside seam p)
  have attached (b : Bool) : 3 ≤ ((Finset.univ.filter fun p => label p = b).image
      tree.boundaryVert).card := by
    have bound := distinct_owner_attachments outside seam hthree (equiv.symm b)
    have filters : (Finset.univ.filter fun p => label p = b) =
        Finset.univ.filter fun p => shoreLabel outside seam p = equiv.symm b := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact equiv.eq_symm_apply.symm
    rwa [filters]
  rw [code]
  apply disconnected_label_law i j label attached
  intro p
  change equiv (shoreLabel outside seam ((cycle⁻¹ * swap i j) p)) = _
  rw [← code, return_preserves_component]

theorem shore_connected_of_one (hc : Nat.card (ShoreComponents outside) = 1) :
    (sideMultigraph outside).Connected := by
  letI : Fintype (ShoreComponents outside) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff] at hc
  obtain ⟨root, hroot⟩ := hc
  intro u v
  exact Quotient.exact ((hroot (Quotient.mk _ u)).trans (hroot (Quotient.mk _ v)).symm)

end
end Mettapedia.GraphTheory.FourColor.L0ShoreBoundary
