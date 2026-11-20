import MettapediaFourColor.InducedAnnulusSeparation
import MettapediaFourColor.IndexedDiskBoundary

/-!
# One actual induced boundary supplies a triangular disk

An induced subgraph with one complete simple facial circuit and triangular
returns elsewhere is a disk. Ambient connectivity and the actual deleted
frontier supply connectivity; spherical planarity supplies Euler balance.
The indexed cap retains every boundary dart and its ordered endpoints.
-/
namespace FourColor.InducedDiskRecognition
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence TriangularDiskDouble

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V I : Type*} [Fintype V] [DecidableEq V] [Finite I]
  (G : SimpleGraph V) (rotation : Data G)

local instance : Fintype I := Fintype.ofFinite I

structure Reading where
  keep : Finset V
  hole : V
  removed : hole ∉ keep
  step : Perm I
  root : I
  border : I → (G.induce (keep : Set V)).Dart
  vertices : Function.Injective (fun i => (border i).fst)
  cyclic : ∀ i j, step.SameCycle i j
  advance : ∀ i,
    (InducedSphericalRotation.data G rotation keep (border root)).toRotationSystem.phi
      (border i) = border (step i)
  returns : ∀ d : (G.induce (keep : Set V)).Dart, (∀ i, d ≠ border i) →
    (InducedSphericalRotation.data G rotation keep (border root)).toRotationSystem.phi
      ((InducedSphericalRotation.data G rotation keep (border root)).toRotationSystem.phi
        ((InducedSphericalRotation.data G rotation keep (border root)).toRotationSystem.phi d)) = d
  frontier : ∀ v ∈ keep, ∀ w ∉ keep, G.Adj v w → ∃ i, (border i).fst.val = v

namespace Reading
variable {G rotation} (r : Reading (I := I) G rotation)

abbrev data := InducedSphericalRotation.data G rotation r.keep (r.border r.root)

theorem connected (ambient : G.Connected) : (G.induce (r.keep : Set V)).Connected := by
  have reaches (v : ↥r.keep) :
      (G.induce (r.keep : Set V)).Reachable v (r.border r.root).fst := by
    obtain ⟨_,path⟩ := InducedAnnulusSeparation.every_vertex_reaches_ring G rotation
      r.keep (r.border r.root) r.step r.root (fun _ i => r.border i) r.cyclic
      (fun _ i => r.advance i) r.hole r.removed
      (fun v member w outside edge => by
        obtain ⟨i,same⟩ := r.frontier v member w outside edge
        exact ⟨false,i,same⟩) ambient v
    exact path
  exact {nonempty := ⟨(r.border r.root).fst⟩
         preconnected := fun v w => (reaches v).trans (reaches w).symm}

theorem orbit_iff (d : (G.induce (r.keep : Set V)).Dart) :
    dartOrbitFace r.data.toRotationSystem d = outer r.data.toRotationSystem ↔
      ∃ i, r.border i = d :=
  CyclicFacialRings.orbit_iff r.data.toRotationSystem r.step r.root
    (fun _ i => r.border i) r.cyclic (fun _ i => r.advance i) false d

def rim : I ≃ OuterDart r.data.toRotationSystem := Equiv.ofBijective
  (fun i => ⟨r.border i,(r.orbit_iff _).mpr ⟨i,rfl⟩⟩)
  ⟨fun _ _ same => r.vertices (congrArg (fun d => d.val.fst) same),by
    rintro ⟨d,on_face⟩
    obtain ⟨i,rfl⟩ := (r.orbit_iff d).mp on_face
    exact ⟨i,rfl⟩⟩

theorem outer_simple : Function.Injective
    (fun d : OuterDart r.data.toRotationSystem => r.data.toRotationSystem.vertOf d.val) := by
  intro a b same
  obtain ⟨i,rfl⟩ := r.rim.surjective a
  obtain ⟨j,rfl⟩ := r.rim.surjective b
  exact congrArg r.rim (r.vertices same)

theorem geometry (sphere : SphericalSixStarSupply.Sphere G rotation)
    (minimum : ∀ v : ↥r.keep, 2 ≤ (G.induce (r.keep : Set V)).degree v) :
    DiskGeometry r.data.toRotationSystem where
  connected := (EulerianSimpleColouring.primal _ r.data).symm ▸ r.connected sphere.connected
  cyclic := InducedSphericalRotation.cyclic G rotation r.keep sphere (r.border r.root)
  euler := InducedSphericalRotation.euler G rotation r.keep sphere (r.border r.root)
    (r.connected sphere.connected)
  outer_simple := r.outer_simple
  triangles := fun f different => CyclicFacialRings.other_face_card r.data.toRotationSystem
    r.step r.root (fun _ i => r.border i) r.cyclic (fun _ i => r.advance i)
    (fun d absent => r.returns d (fun i => absent false i)) f different different
  minimum := fun v => by
    rw [EulerianSimpleColouring.degree]
    exact minimum v

def cap (sphere : SphericalSixStarSupply.Sphere G rotation)
    (minimum : ∀ v : ↥r.keep, 2 ≤ (G.induce (r.keep : Set V)).degree v) :
    IndexedTriangularDisk.Cap r.data.toRotationSystem r.step.symm :=
  IndexedTriangularDisk.ofBoundary _ (r.geometry sphere minimum) r.step.symm r.rim (by
    intro i
    change r.data.toRotationSystem.phi (r.border (r.step.symm i)) = r.border i
    simpa only [r.step.apply_symm_apply] using r.advance (r.step.symm i))

theorem cap_port (sphere : SphericalSixStarSupply.Sphere G rotation)
    (minimum : ∀ v : ↥r.keep, 2 ≤ (G.induce (r.keep : Set V)).degree v) (i : I) :
    (r.cap sphere minimum).port i = (r.border i).fst := rfl

end Reading
end
end FourColor.InducedDiskRecognition
