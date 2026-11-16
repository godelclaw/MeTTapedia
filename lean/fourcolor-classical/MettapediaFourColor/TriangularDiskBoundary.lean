import MettapediaFourColor.TriangularDiskDoubleColouring
import MettapediaFourColor.GraphSphericalEuler
import MettapediaFourColor.EulerianSimpleColouring

/-!
# Recognized disk boundaries supply the native three-colouring theorem

A duplicate-free facial circuit with distinct source vertices is an exact
outer face, not merely a walk contained in it. Local triangular returns
off that circuit supply the remaining facial orbits. The resulting
criterion consumes an actual graph rotation and geometric Euler balance;
it does not consume a colouring or a successful boundary choice.
-/
namespace FourColor.TriangularDiskBoundary

open Equiv Equiv.Perm Function
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open Mettapedia.GraphTheory.Hypermap.Reference
open TriangularDiskDouble EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (ring : List R.D)

theorem ring_exact
    (chain : IsCyclicChain (fun a b => b = R.phi a) ring)
    (distinct : ring.Nodup) (nonempty : ring ≠ [])
    (head : ring.headD R.outer = R.outer) (d : R.D) :
    d ∈ ring ↔ dartOrbitFace R d = outer R := by
  rw [eq_orbitList_of_isCyclicChain chain distinct nonempty head, mem_orbitList]
  change R.phi.SameCycle R.outer d ↔
    Quotient.mk (SameCycle.setoid R.phi) d = Quotient.mk (SameCycle.setoid R.phi) R.outer
  rw [Quotient.eq]
  exact sameCycle_comm

theorem outer_simple
    (chain : IsCyclicChain (fun a b => b = R.phi a) ring)
    (distinct : ring.Nodup) (nonempty : ring ≠ [])
    (head : ring.headD R.outer = R.outer)
    (sources : ring.Pairwise (fun a b => R.vertOf a ≠ R.vertOf b)) :
    Function.Injective (fun d : OuterDart R => R.vertOf d.val) := by
  intro a b same
  apply Subtype.ext
  have injective : Set.InjOn R.vertOf {d | d ∈ ring} := by
    exact (List.nodup_map_iff_inj_on distinct).mp (List.pairwise_map.mpr sources)
  exact injective ((ring_exact R ring chain distinct nonempty head _).mpr a.property)
    ((ring_exact R ring chain distinct nonempty head _).mpr b.property) same

theorem inner_triangles
    (chain : IsCyclicChain (fun a b => b = R.phi a) ring)
    (distinct : ring.Nodup) (nonempty : ring ≠ [])
    (head : ring.headD R.outer = R.outer)
    (returns : ∀ d, d ∉ ring → R.phi (R.phi (R.phi d)) = d) :
    ∀ f : OrbitFace R, f ≠ outer R → (orbitFaceDarts R f).card = 3 := by
  intro f different
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  have absent : d ∉ ring := by
    simpa only [ring_exact R ring chain distinct nonempty head] using different
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  have cycle := GoertzelV24HexFaceRungType.faceOrbit_isCycleOn R d
  have member := R.mem_faceOrbit_self d
  have period : (R.phi ^ 3) d = d := by simpa [pow_succ] using returns d absent
  have divides := (cycle.pow_apply_eq member).mp period
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp divides with one | three
  · have fixed := cycle.pow_card_apply member
    rw [one,pow_one] at fixed
    exact (EulerianDartGeometry.face_not_fixed R d fixed).elim
  · exact three

variable {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]

/-- All hypotheses are graph geometry and ordinary degree parity. -/
theorem three_colourable (data : Data G)
    (connected : G.Connected) (cyclic : data.IsVertexwiseCyclic)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (ring : List G.Dart) (nonempty : ring ≠ [])
    (chain : IsCyclicChain (fun a b => b = data.toRotationSystem.phi a) ring)
    (distinct : ring.Nodup) (head : ring.headD data.outer = data.outer)
    (sources : ring.Pairwise (fun a b => a.fst ≠ b.fst))
    (returns : ∀ d, d ∉ ring → data.toRotationSystem.phi
      (data.toRotationSystem.phi (data.toRotationSystem.phi d)) = d)
    (minimum : ∀ v, 2 ≤ G.degree v)
    (even : ∀ v, (∀ d ∈ ring, d.fst ≠ v) → Even (G.degree v)) :
    G.Colorable 3 := by
  have covered : Function.Surjective (fun d : G.Dart => d.fst) := by
    intro v
    obtain ⟨w,adjacent⟩ := (G.degree_pos_iff_exists_adj v).mp (show 0 < G.degree v by
      have := minimum v; omega)
    exact ⟨⟨(v,w),adjacent⟩,rfl⟩
  let R := data.toRotationSystem
  have geometry : DiskGeometry R := {
    connected := (EulerianSimpleColouring.primal G data).symm ▸ connected
    cyclic := fun a b h => (cyclic a.fst).2 rfl h.symm
    euler := GraphSphericalEuler.balance data cyclic connected covered planar
    outer_simple := outer_simple R ring chain distinct nonempty head sources
    triangles := inner_triangles R ring chain distinct nonempty head returns
    minimum := fun v => by
      change 2 ≤ degree data.toRotationSystem v
      rw [EulerianSimpleColouring.degree]
      exact minimum v }
  have parity : ∀ v, ¬ boundary R v → Even (degree R v) := by
    intro v interior
    rw [EulerianSimpleColouring.degree]
    apply even v
    intro d member same
    apply interior
    exact ⟨d,(ring_exact R ring chain distinct nonempty head d).mp member,same⟩
  have result := TriangularDiskDouble.three_colourable R geometry parity
  change (rotationPrimalGraph data.toRotationSystem).Colorable 3 at result
  simpa only [EulerianSimpleColouring.primal] using result

end
end FourColor.TriangularDiskBoundary
