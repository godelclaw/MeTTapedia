import MettapediaFourColor.NativeDiskFaces
import MettapediaFourColor.SphericalStellation
import MettapediaFourColor.NativeSimpleCore

/-!
# Stellation of an actual triangular disk, including its outer face

Insert a vertex in every actual face. Every new face is triangular and
the semantic sphere geometry is preserved. Simplicity follows from the
disk's simple facial boundaries, including the nontriangular outer face.
Deleting the inner triangular apices subsequently leaves the outer cone.
-/
namespace FourColor.NativeDiskStellation

open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24StellarRotationSystem GoertzelV24StellarSubdivision
open GoertzelV24StellarDualStructure GoertzelV24StellarEuler
open GoertzelV24StellarStructure GoertzelV24SpliceUnification
open GoertzelV24PermutationOrbitSurgery
open GoertzelV24OrbitFaceCurvatureBulk EulerianSphere TriangularDiskDouble
open GoertzelV24RotationSystemPrimalGraphBacking

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (disk : DiskGeometry R)

abbrev native := rotationSystem R
abbrev graph := rotationPrimalGraph (native R)

include disk in
theorem euler : (Fintype.card (StellarVertex R) : ℤ) -
    Fintype.card (rewiredDartSystem R).Edge + Fintype.card (OrbitFace (native R)) = 2 := by
  let S := native R
  have onto := NativeDiskFaces.vertex_surjective R disk
  have oldVertices := orbitCount_rho_eq_card_vertex R disk.cyclic onto
  have oldEdges := orbitCount_alpha_eq_card_edge R
  have oldFaces := orbitCount_phi_eq_card_orbitFace R
  have newVertices := orbitCount_rho_eq_card_vertex S
    (stellar_vertexRotationCyclic R disk.cyclic) (stellar_vertOf_surjective R onto)
  have newEdges := orbitCount_alpha_eq_card_edge S
  have newFaces := orbitCount_phi_eq_card_orbitFace S
  have balance := stellar_euler (σ := R.rho) (α := R.alpha)
    R.alpha_involutive R.alpha_fixfree
  change orbitCount S.rho + orbitCount S.phi + orbitCount R.alpha =
    orbitCount R.rho + orbitCount R.phi + orbitCount S.alpha at balance
  change (Fintype.card (StellarVertex R) : ℤ) -
    Fintype.card (rewiredDartSystem R).Edge + Fintype.card (OrbitFace S) = 2
  rw [← newVertices,← newEdges,← newFaces]
  have original := disk.euler
  rw [← oldVertices,← oldEdges,← oldFaces] at original
  omega

include disk in
theorem geometry : Geometry (native R) := by
  have onto := NativeDiskFaces.vertex_surjective R disk
  have paths := wordReachable_pair_all_of_primalConnected R disk.connected disk.cyclic
  exact {
    connected := primalConnected_of_wordReachable_pair_all (native R)
      (stellar_vertOf_surjective R onto) (wordReachable_stellar R.alpha_involutive paths)
    cyclic := stellar_vertexRotationCyclic R disk.cyclic
    euler := euler R disk
    triangles := orbitFaceDarts_card_three R }

include disk in
theorem ordered_injective (simple : NativeSimpleCore.Simple R) :
    Function.Injective (fun d : (native R).D =>
      ((native R).vertOf d,(native R).vertOf ((native R).alpha d))) := by
  intro a b same
  have first := congrArg Prod.fst same
  have second := congrArg Prod.snd same
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [native,rotationSystem_vertOf,rotationSystem_alpha,stellarFlip_old,
      stellarFlip_apex,stellarFlip_rim,stellarVertOf_old,stellarVertOf_apex,
      stellarVertOf_rim,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at first second
  · exact congrArg Sum.inl (simple a b first second)
  · exact congrArg (fun d => Sum.inr (Sum.inl d))
      (NativeDiskFaces.target_injective R disk second first)
  · exact congrArg (fun d => Sum.inr (Sum.inr d))
      (NativeDiskFaces.target_injective R disk first second)

include disk in
theorem endpoint_injective (simple : NativeSimpleCore.Simple R) :
    Function.Injective (native R).endpoints :=
  SimpleSphericalBacking.endpoint_injective (native R) (ordered_injective R disk simple)

def data (simple : NativeSimpleCore.Simple R) : SimpleGraphDartRotation.Data (graph R) :=
  graphData (native R) (endpoint_injective R disk simple)

theorem sphere (simple : NativeSimpleCore.Simple R) :
    SphericalSixStarSupply.Sphere (graph R) (data R disk simple) :=
  SimpleSphericalBacking.sphere (native R) (geometry R disk) (endpoint_injective R disk simple)

theorem old_adj {u v : V} : (graph R).Adj (Sum.inl u) (Sum.inl v) ↔
    (rotationPrimalGraph R).Adj u v := by
  constructor
  · rintro ⟨a,first,second⟩
    rcases a with a | a | a <;>
      simp only [native,rotationSystem_vertOf,rotationSystem_alpha,
        stellarFlip_old,stellarFlip_apex,
        stellarVertOf_old,stellarVertOf_apex,stellarVertOf_rim,
        Sum.inl.injEq,reduceCtorEq] at first second
    exact ⟨a,first,second⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨old a,rfl,rfl⟩

def neighbours (f : OrbitFace R) : Finset (StellarVertex R) :=
  (orbitFaceDarts R f).image (fun d => Sum.inl (R.vertOf (R.alpha d)))

theorem neighbours_cover (f : OrbitFace R) (w : StellarVertex R)
    (adjacent : (graph R).Adj (Sum.inr f) w) : w ∈ neighbours R f := by
  obtain ⟨a,first,second⟩ := adjacent
  rcases a with a | a | a <;>
    simp only [native,rotationSystem_vertOf,rotationSystem_alpha,
      stellarFlip_rim,
      stellarVertOf_old,stellarVertOf_apex,stellarVertOf_rim,
      Sum.inr.injEq,reduceCtorEq] at first second
  exact Finset.mem_image.mpr ⟨a,(mem_orbitFaceDarts_iff _ _ _).mpr first,second⟩

include disk in
theorem neighbours_small (f : OrbitFace R) (inner : f ≠ outer R) :
    (neighbours R f).card ≤ 3 :=
  Finset.card_image_le.trans_eq (disk.triangles f inner)

include disk in
theorem neighbours_clique (f : OrbitFace R) (inner : f ≠ outer R) :
    (graph R).IsClique (neighbours R f : Set _) := by
  intro u hu v hv different
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  have same := ((mem_orbitFaceDarts_iff _ _ _).mp ha).trans
    ((mem_orbitFaceDarts_iff _ _ _).mp hb).symm
  exact (old_adj R).mpr (NativeDiskFaces.target_adjacent R disk same
    (by rwa [(mem_orbitFaceDarts_iff _ _ _).mp ha])
    (fun equal => different (congrArg Sum.inl equal)))

end
end FourColor.NativeDiskStellation
