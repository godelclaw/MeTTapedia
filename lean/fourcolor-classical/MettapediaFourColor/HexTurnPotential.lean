import MettapediaFourColor.NativeTriangularDual
import Mettapedia.GraphTheory.FourColor.RotationConservedFacePotential

/-!
# Integrating a binary field on a simple spherical triangulation
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation NativeTriangularDual
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24BridgelessFaceTwoSided GoertzelV24TwoEdgeCutMinimality
open RotationConservedFacePotential

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (D : Data G)
  (sphere : SphericalSixStarSupply.Sphere G D)
local notation "R" => D.toRotationSystem
local notation "N" => native D sphere

def edgeField (t : V → V → F2) (sy : ∀ i j, t i j = t j i) (e : G.edgeSet) : F2 :=
  Sym2.lift ⟨t, sy⟩ e.val

include sphere in
private theorem face_zero (t : V → V → F2) (sy : ∀ i j, t i j = t j i)
    (close : ∀ i j k, G.Adj i j → G.Adj j k → G.Adj k i →
      t i j + t j k + t k i = 0)
    (f : OrbitFace R) :
    ∑ e ∈ (N).incidentEdges f, edgeField (G := G) t sy e = 0 := by
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  let a : G.Dart := d
  let b : G.Dart := (R).phi a
  let c : G.Dart := (R).phi b
  have ab : b.fst = a.snd := (R).vert_rho _
  have bc : c.fst = b.snd := (R).vert_rho _
  have ca : a.fst = c.snd := by
    have e : (R).phi c = a := EulerianDartGeometry.triangular R
      (EulerianSphere.ofSimple D sphere) a
    exact (congrArg (fun w : G.Dart => w.fst) e.symm).trans ((R).vert_rho _)
  let name (u : G.Dart) := (R).edgeOf u
  have distinct (u v : G.Dart) (uv : v.fst = u.snd)
      (diff : G.Adj v.snd u.fst) : name u ≠ name v := by
    intro eq
    rcases (R).edge_fiber_two_cases rfl eq.symm with rfl|e
    · exact v.adj.ne uv
    exact diff.ne (congrArg (fun w : G.Dart => w.snd) e)
  have x : name a ≠ name b := distinct a b ab (by rw [← bc,ca]; exact c.adj)
  have y : name b ≠ name c := distinct b c bc (by rw [← ca,ab]; exact a.adj)
  have z : name c ≠ name a := distinct c a ca (by rw [← ab,bc]; exact b.adj)
  have eq : {name a,name b,name c} = (N).incidentEdges (dartOrbitFace R a) := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [RotationSystem.mem_incidentEdges_iff]
      rcases he with rfl|rfl|rfl
      · exact ⟨a,rfl,rfl⟩
      · exact ⟨b,rfl,dartOrbitFace_phi_eq R a⟩
      · exact ⟨c,rfl,(dartOrbitFace_phi_eq R b).trans (dartOrbitFace_phi_eq R a)⟩
    rw [RotationSystem.incidentEdges_card_eq_three_of_isCubic _
      (native_geometry D sphere).spherical.cubic]
    simp [x,y,z.symm]
  change ∑ e ∈ (N).incidentEdges (dartOrbitFace R a), edgeField (G := G) t sy e = 0
  rw [← eq, Finset.sum_insert (by simp [x,z.symm]), Finset.sum_insert (by simp [y]),
    Finset.sum_singleton, ← add_assoc]
  change t a.fst a.snd + t b.fst b.snd + t c.fst c.snd = 0
  rw [← ab,← bc,← ca]
  exact close _ _ _ (by rw [ab]; exact a.adj) (by rw [bc]; exact b.adj)
    (by rw [ca]; exact c.adj)

include sphere in
/-- The vertex bits come from the edge labels on the given sphere.
The proof also works in the presence of separating triangles. -/
theorem potential (t : V → V → F2) (sy : ∀ i j, t i j = t j i)
    (close : ∀ i j k, G.Adj i j → G.Adj j k → G.Adj k i →
      t i j + t j k + t k i = 0) :
    ∃ p : V → F2, ∀ ⦃i j⦄, G.Adj i j → p i + p j = t i j := by
  have h := native_geometry D sphere
  obtain ⟨p,hp⟩ := exists_scalar_potential N (native_two_sided D sphere)
    (orbitFaceInteriorDual_connected N h.spherical.cubic h.primalConnected h.vertexRotationCyclic)
    h.primalConnected h.spherical.euler (edgeField (G := G) t sy) (face_zero D sphere t sy close)
  choose s hs using EulerianSphere.vertex_surjective R (EulerianSphere.ofSimple D sphere)
  have same (u : G.Dart) : dartOrbitFace N (s u.fst) = dartOrbitFace N u := by
    apply Quotient.sound
    change (N).phi.SameCycle (s u.fst) u
    rw [face_step]
    exact (EulerianSphere.ofSimple D sphere).cyclic _ _ (hs u.fst)
  refine ⟨fun i => p (dartOrbitFace N (s i)), ?_⟩
  intro i j ij
  let u : G.Dart := ⟨(i,j),ij⟩
  exact (congrArg₂ (fun x y => p x + p y) (same u) (same u.symm)).trans (hp u)

end
end FourColor.HexTurn
