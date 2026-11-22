import MettapediaFourColor.NativeSimpleRealization
import MettapediaFourColor.TriangularDiskDoubleColouring
import MettapediaFourColor.GraphDiskEuler

/-!
# Actual simple native disks supply Kempe closure on their whole facial boundary

The graph-dart equivalence preserves the vertex and facial permutations.
Disk Euler balance and triangular inner faces give reference planarity.
The boundary trace retains every vertex of its actual facial orbit, in
order. No colouring-existence theorem or configuration certificate is used.
-/
namespace FourColor.NativeDiskTraceClosure

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere SimpleGraphDartRotation KempeBoundarySplit

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

private theorem chain_map {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (h : ∀ x y, r x y → s (f x) (f y)) {p : List A}
    (hp : IsCyclicChain r p) : IsCyclicChain s (p.map f) := by
  constructor
  · exact (List.isChain_map f).mpr (hp.1.imp (fun {a b} hab => h a b hab))
  · intro x hx y hy
    rw [List.getLast?_map] at hx
    rw [List.head?_map] at hy
    obtain ⟨a,ha,rfl⟩ := Option.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Option.mem_map.mp hy
    exact h a b (hp.2 a ha b hb)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (simple : NativeSimpleCore.Simple R)

local notation "G" => rotationPrimalGraph R
local notation "back" => NativeSimpleRealization.data R simple
local notation "e" => NativeSimpleRealization.dartEquiv R simple

include simple in
theorem cyclic (cycles : VertexRotationCyclic R) : (back).IsVertexwiseCyclic := by
  intro v
  let p := (back).vertexRotation
  have keep (d : (G).Dart) : (p d).fst = d.fst := (back).vertexRotation_fst d
  refine ⟨⟨fun d hd => (keep d).trans hd,p.injective.injOn,?_⟩,?_⟩
  · intro d hd
    refine ⟨p.symm d,?_,p.apply_symm_apply d⟩
    have same := keep (p.symm d)
    rw [p.apply_symm_apply] at same
    exact same.symm.trans hd
  · intro d hd f hf
    let x := (e).symm d
    let y := (e).symm f
    have same : R.vertOf x = R.vertOf y :=
      (NativeSimpleRealization.symm_source R simple d).trans
        (hd.trans (hf.symm.trans (NativeSimpleRealization.symm_source R simple f).symm))
    obtain ⟨n,step⟩ := (cycles x y same).exists_nat_pow_eq
    refine ⟨(n : ℤ),?_⟩
    have result := NativeSimpleRealization.vertex_pow R simple n x
    rw [step] at result
    simpa only [x,y,Equiv.apply_symm_apply,zpow_natCast] using result

def ring (root : R.D) : List R.D := orbitList R.phi root

theorem mem_ring (root d : R.D) (atOuter : dartOrbitFace R root = outer R) :
    d ∈ ring R root ↔ dartOrbitFace R d = outer R := by
  rw [ring,mem_orbitList,← R.mem_faceOrbit,
    ← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,mem_orbitFaceDarts_iff,atOuter]

theorem length_ring (root : R.D) (atOuter : dartOrbitFace R root = outer R) :
    (ring R root).length = (orbitFaceDarts R (outer R)).card := by
  have exactSet : (ring R root).toFinset = orbitFaceDarts R (outer R) := by
    ext d
    rw [List.mem_toFinset,mem_ring R root d atOuter,mem_orbitFaceDarts_iff]
  rw [← exactSet]
  exact (List.toFinset_card_of_nodup (nodup_orbitList R.phi root)).symm

include simple in
theorem closed (disk : DiskGeometry R) (root : R.D)
    (atOuter : dartOrbitFace R root = outer R) :
    KempeClosed (GraphTrace (G) ((ring R root).map R.vertOf)) := by
  let r := (ring R root).map (e)
  have cycle := cyclic R simple disk.cyclic
  have boundary : IsCyclicChain (fun a b => b = (back).toRotationSystem.phi a) r :=
    chain_map (e) (fun a b same => by rw [same,NativeSimpleRealization.face])
      (isCyclicChain_orbitList R.phi root)
  have distinct : r.Nodup := (nodup_orbitList R.phi root).map (e).injective
  have nonempty : r ≠ [] := by
    intro empty
    have length := congrArg List.length empty
    have positive := minimalPeriod_pos R.phi root
    simp only [r,ring,List.length_map,length_orbitList,List.length_nil] at length
    omega
  have triangles (d : (G).Dart) (outside : d ∉ r) :
      (back).toRotationSystem.phi ((back).toRotationSystem.phi
        ((back).toRotationSystem.phi d)) = d := by
    obtain ⟨x,rfl⟩ := (e).surjective d
    have inner : dartOrbitFace R x ≠ outer R := by
      intro same
      exact outside (List.mem_map.mpr ⟨x,(mem_ring R root x atOuter).mpr same,rfl⟩)
    have cube := congrArg Subtype.val (inner_cube R disk.triangles ⟨x,inner⟩)
    rw [NativeSimpleRealization.face,NativeSimpleRealization.face,NativeSimpleRealization.face]
    exact congrArg (e) cube
  have covered : Function.Surjective (fun d : (G).Dart => d.fst) := by
    intro v
    have positive : 0 < (R.dartsAt v).card := (by decide : 0 < 2).trans_le (disk.minimum v)
    obtain ⟨d,member⟩ := Finset.card_pos.mp positive
    exact ⟨e d,(Finset.mem_filter.mp member).2⟩
  have balance : 6 * (1 + Nat.card V) = Nat.card (G).Dart + (2 * r.length + 12) := by
    have darts : Nat.card (G).Dart = Nat.card R.D := (Nat.card_congr (e)).symm
    have faces := original_face_balance R disk.triangles
    have edges := R.card_darts_eq_twice_card_edges
    have euler := disk.euler
    have length : r.length = (orbitFaceDarts R (outer R)).card := by
      rw [List.length_map,length_ring R root atOuter]
    simp only [Nat.card_eq_fintype_card] at darts ⊢
    omega
  have planar := GraphDiskEuler.planar back cycle disk.connected covered r nonempty
    boundary distinct triangles balance
  have closed := PlanarGraphBoundaryClosure.rotation_closed back cycle planar r boundary
    distinct triangles
  simpa only [r,List.map_map,NativeSimpleRealization.source,Function.comp_def] using closed

end
end FourColor.NativeDiskTraceClosure
