import MettapediaFourColor.InducedAnnulusSeparation
import MettapediaFourColor.InducedComponentRegion
import MettapediaFourColor.IndexedDiskBoundary

/-!
# Disk boundaries supplied by the native annular components

Each side is an actual induced component on original vertices. Its face
steps agree with the original retained rotation. Exactly one of the two
boundary circuits remains on that side; every other face is triangular.
-/
namespace FourColor.InducedAnnularCaps
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence TriangularDiskDouble

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] (G : SimpleGraph V) (rotation : Data G)
  (s : Finset V) (outer : (G.induce (s : Set V)).Dart)
  (c : Perm I) (root : I) (ring : Bool → I → (G.induce (s : Set V)).Dart)
  (cyclic : ∀ i j, c.SameCycle i j)
  (advance : ∀ side i,
    (InducedAnnulusSeparation.data G rotation s outer).toRotationSystem.phi (ring side i) =
      ring side (c i))

abbrev region (side : Bool) := InducedComponentRegion.region G s (ring side root).fst
abbrev sub (side : Bool) := InducedComponentRegion.subset G s (ring side root).fst
abbrev includeDart (side : Bool) := InducedComponentRotation.includeDart G s
  (region G s root ring side) (sub G s root ring side)

include cyclic advance in
theorem boundary_source (side : Bool) (i : I) :
    (ring side i).fst.val ∈ region G s root ring side :=
  (InducedComponentRegion.member_iff G s (ring side root).fst _).mpr
    ⟨(ring side i).fst.property,
      InducedAnnulusSeparation.ring_reachable G rotation s outer c root ring cyclic advance side i⟩

include cyclic advance in
def border (side : Bool) (i : I) : (G.induce (region G s root ring side : Set V)).Dart :=
  ⟨(⟨(ring side i).fst.val,boundary_source G rotation s outer c root ring cyclic advance side i⟩,
    ⟨(ring side i).snd.val,InducedComponentRegion.closed G s (ring side root).fst _
      (boundary_source G rotation s outer c root ring cyclic advance side i) _
      (ring side i).snd.property (ring side i).adj⟩),(ring side i).adj⟩

include cyclic advance in
theorem include_border (side : Bool) (i : I) :
    includeDart G s root ring side (border G rotation s outer c root ring cyclic advance side i) =
      ring side i := rfl

include cyclic advance in
abbrev capData (side : Bool) := InducedSphericalRotation.data G rotation
  (region G s root ring side) (border G rotation s outer c root ring cyclic advance side root)

include cyclic advance in
theorem face_step (side : Bool) (d : (G.induce (region G s root ring side : Set V)).Dart) :
    includeDart G s root ring side
      ((capData G rotation s outer c root ring cyclic advance side).toRotationSystem.phi d) =
    (InducedAnnulusSeparation.data G rotation s outer).toRotationSystem.phi
      (includeDart G s root ring side d) :=
  InducedComponentRotation.face_step G rotation s (region G s root ring side)
    (sub G s root ring side) outer
    (border G rotation s outer c root ring cyclic advance side root)
    (InducedComponentRegion.closed G s (ring side root).fst) d

include cyclic advance in
theorem border_advance (side : Bool) (i : I) :
    (capData G rotation s outer c root ring cyclic advance side).toRotationSystem.phi
      (border G rotation s outer c root ring cyclic advance side i) =
    border G rotation s outer c root ring cyclic advance side (c i) := by
  apply InducedComponentRegion.include_injective G s (ring side root).fst
  exact (face_step G rotation s outer c root ring cyclic advance side
    (border G rotation s outer c root ring cyclic advance side i)).trans (advance side i)

variable (vertices : Function.Injective (fun p : Bool × I => (ring p.1 p.2).fst))

include vertices cyclic advance in
theorem border_injective (side : Bool) : Function.Injective
    (border G rotation s outer c root ring cyclic advance side) := by
  intro i j same
  have equal : (ring side i).fst = (ring side j).fst := by
    apply Subtype.ext
    exact congrArg (fun d => d.fst.val) same
  exact congrArg Prod.snd (vertices (a₁ := (side,i)) (a₂ := (side,j)) equal)

include cyclic advance in
theorem orbit_iff (side : Bool) (d : (G.induce (region G s root ring side : Set V)).Dart) :
    dartOrbitFace (capData G rotation s outer c root ring cyclic advance side).toRotationSystem d =
      TriangularDiskDouble.outer
        (capData G rotation s outer c root ring cyclic advance side).toRotationSystem ↔
    ∃ i, border G rotation s outer c root ring cyclic advance side i = d := by
  exact CyclicFacialRings.orbit_iff
    (capData G rotation s outer c root ring cyclic advance side).toRotationSystem c root
    (fun _ i => border G rotation s outer c root ring cyclic advance side i) cyclic
    (fun _ i => border_advance G rotation s outer c root ring cyclic advance side i) false d

include vertices cyclic advance in
def rim (side : Bool) : I ≃ OuterDart
    (capData G rotation s outer c root ring cyclic advance side).toRotationSystem :=
  Equiv.ofBijective
    (fun i => ⟨border G rotation s outer c root ring cyclic advance side i,
      (orbit_iff G rotation s outer c root ring cyclic advance side _).mpr ⟨i,rfl⟩⟩)
    ⟨fun _ _ same => border_injective G rotation s outer c root ring cyclic advance vertices side
      (congrArg Subtype.val same),by
      rintro ⟨d,on_face⟩
      obtain ⟨i,rfl⟩ := (orbit_iff G rotation s outer c root ring cyclic advance side d).mp on_face
      exact ⟨i,rfl⟩⟩

include vertices cyclic advance in
theorem outer_simple (side : Bool) : Function.Injective
    (fun d : OuterDart (capData G rotation s outer c root ring cyclic advance side).toRotationSystem =>
      (capData G rotation s outer c root ring cyclic advance side).toRotationSystem.vertOf d.val) := by
  intro a b same
  obtain ⟨i,rfl⟩ := (rim G rotation s outer c root ring cyclic advance vertices side).surjective a
  obtain ⟨j,rfl⟩ := (rim G rotation s outer c root ring cyclic advance vertices side).surjective b
  apply congrArg (rim G rotation s outer c root ring cyclic advance vertices side)
  have value := congrArg (fun v : ↥(region G s root ring side) => v.val) same
  change (ring side i).fst.val = (ring side j).fst.val at value
  have equal : (side,i) = (side,j) := vertices (Subtype.ext value)
  exact congrArg Prod.snd equal

variable (separated : ¬ (G.induce (s : Set V)).Reachable
  (ring false root).fst (ring true root).fst)

include cyclic advance separated in
theorem other_not_member (side other : Bool) (different : side ≠ other) (i : I) :
    (ring other i).fst.val ∉ region G s root ring side := by
  intro member
  obtain ⟨_,path⟩ := (InducedComponentRegion.member_iff G s (ring side root).fst _).mp member
  have finish := InducedAnnulusSeparation.ring_reachable G rotation s outer c root ring
    cyclic advance other i
  have joined := path.symm.trans finish
  cases side <;> cases other
  · exact different rfl
  · exact separated joined
  · exact separated joined.symm
  · exact different rfl

variable (returns : ∀ d : (G.induce (s : Set V)).Dart,
    (∀ side i, d ≠ ring side i) →
    (InducedAnnulusSeparation.data G rotation s outer).toRotationSystem.phi
      ((InducedAnnulusSeparation.data G rotation s outer).toRotationSystem.phi
        ((InducedAnnulusSeparation.data G rotation s outer).toRotationSystem.phi d)) = d)

include cyclic advance separated returns in
theorem inner_return (side : Bool) (d : (G.induce (region G s root ring side : Set V)).Dart)
    (interior : dartOrbitFace
      (capData G rotation s outer c root ring cyclic advance side).toRotationSystem d ≠
      TriangularDiskDouble.outer
        (capData G rotation s outer c root ring cyclic advance side).toRotationSystem) :
    (capData G rotation s outer c root ring cyclic advance side).toRotationSystem.phi
      ((capData G rotation s outer c root ring cyclic advance side).toRotationSystem.phi
        ((capData G rotation s outer c root ring cyclic advance side).toRotationSystem.phi d)) = d := by
  have absent : ∀ other i, includeDart G s root ring side d ≠ ring other i := by
    intro other i same
    by_cases equal : side = other
    · subst other
      apply interior
      apply (orbit_iff G rotation s outer c root ring cyclic advance side d).mpr
      refine ⟨i,?_⟩
      apply InducedComponentRegion.include_injective G s (ring side root).fst
      exact same.symm
    · have member : (ring other i).fst.val ∈ region G s root ring side := by
        rw [← same]
        exact d.fst.property
      exact other_not_member G rotation s outer c root ring cyclic advance separated
        side other equal i member
  apply InducedComponentRegion.include_injective G s (ring side root).fst
  let f := (capData G rotation s outer c root ring cyclic advance side).toRotationSystem.phi
  let g := (InducedAnnulusSeparation.data G rotation s outer).toRotationSystem.phi
  let e := includeDart G s root ring side
  have step (q) : e (f q) = g (e q) :=
    face_step G rotation s outer c root ring cyclic advance side q
  exact (step (f (f d))).trans
    ((congrArg g (step (f d))).trans
      ((congrArg (fun x => g (g x)) (step d)).trans (returns _ absent)))

include cyclic advance separated returns in
theorem inner_triangles (side : Bool)
    (f : OrbitFace (capData G rotation s outer c root ring cyclic advance side).toRotationSystem)
    (different : f ≠ TriangularDiskDouble.outer
      (capData G rotation s outer c root ring cyclic advance side).toRotationSystem) :
    (orbitFaceDarts
      (capData G rotation s outer c root ring cyclic advance side).toRotationSystem f).card = 3 := by
  let R := (capData G rotation s outer c root ring cyclic advance side).toRotationSystem
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  have cycle := GoertzelV24HexFaceRungType.faceOrbit_isCycleOn R d
  have period : (R.phi^3) d = d := by
    have cube := inner_return G rotation s outer c root ring cyclic advance
      separated returns side d different
    change R.phi (R.phi (R.phi d)) = d at cube
    exact cube
  have divides := (cycle.pow_apply_eq (R.mem_faceOrbit_self d)).mp period
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp divides with one | three
  · have fixed := cycle.pow_card_apply (R.mem_faceOrbit_self d)
    rw [one,pow_one] at fixed
    exact (EulerianDartGeometry.face_not_fixed R d fixed).elim
  · exact three

include vertices cyclic advance separated returns in
theorem geometry (sphere : SphericalSixStarSupply.Sphere G rotation)
    (minimum : ∀ v : ↥s, 2 ≤ (G.induce (s : Set V)).degree v) (side : Bool) :
    DiskGeometry (capData G rotation s outer c root ring cyclic advance side).toRotationSystem := by
  let C := capData G rotation s outer c root ring cyclic advance side
  have connected := InducedComponentRegion.connected G s (ring side root).fst
  exact {
    connected := (EulerianSimpleColouring.primal _ C).symm ▸ connected
    cyclic := InducedSphericalRotation.cyclic G rotation (region G s root ring side)
      sphere (border G rotation s outer c root ring cyclic advance side root)
    euler := InducedSphericalRotation.euler G rotation (region G s root ring side)
      sphere (border G rotation s outer c root ring cyclic advance side root) connected
    outer_simple := outer_simple G rotation s outer c root ring cyclic advance vertices side
    triangles := inner_triangles G rotation s outer c root ring cyclic advance separated returns side
    minimum := fun v => by
      change 2 ≤ EulerianSphere.degree C.toRotationSystem v
      rw [EulerianSimpleColouring.degree]
      have count := InducedComponentRegion.degree G s (ring side root).fst v
      exact (minimum _).trans_eq count.symm }

include vertices cyclic advance separated returns in
def cap (sphere : SphericalSixStarSupply.Sphere G rotation)
    (minimum : ∀ v : ↥s, 2 ≤ (G.induce (s : Set V)).degree v) (side : Bool) :
    IndexedTriangularDisk.Cap
      (capData G rotation s outer c root ring cyclic advance side).toRotationSystem c.symm :=
  IndexedTriangularDisk.ofBoundary _
    (geometry G rotation s outer c root ring cyclic advance vertices separated returns sphere minimum side)
    c.symm (rim G rotation s outer c root ring cyclic advance vertices side) (by
      intro i
      change (capData G rotation s outer c root ring cyclic advance side).toRotationSystem.phi
        (border G rotation s outer c root ring cyclic advance side (c.symm i)) =
          border G rotation s outer c root ring cyclic advance side i
      have ordered := border_advance G rotation s outer c root ring cyclic advance side (c.symm i)
      simpa only [c.apply_symm_apply] using ordered)

end
end FourColor.InducedAnnularCaps
