import MettapediaFourColor.ConservedGraphFlow
import Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided
import MettapediaFourColor.AugmentTait
import MettapediaFourColor.LocalContacts

/-!
# Reading a cubic rotation and the two sides of each edge

The cyclic order and the face potentials are obtained from the given
spherical map. The algebra below will also use the reversed order.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24BridgelessFaceTwoSided
open RotationConservedFacePotential
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k l : V}

structure Rho (G : SimpleGraph V) (R : V → V → V) : Prop where
  near : ∀ ⦃i j⦄, G.Adj i j → G.Adj i (R i j)
  away : ∀ ⦃i j⦄, G.Adj i j → R i j ≠ j
  cycle : ∀ ⦃i j k l⦄, G.Adj i j → G.Adj i k → G.Adj i l →
    j ≠ k → j ≠ l → k ≠ l → R i j = k → R i k = l ∧ R i l = j

def back (R : V → V → V) (i j : V) := R i (R i j)

theorem Rho.triple (r : Rho G R) (ij : G.Adj i j) (ik : G.Adj i k) (il : G.Adj i l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (h : R i j = k) :
    back R i k = j ∧ back R i l = k ∧ back R i j = l := by
  obtain ⟨a,b⟩ := r.cycle ij ik il jk jl kl h
  simp [back,a,b,h]

structure Sides (G : SimpleGraph V) (R : V → V → V) (f : Sym2 V → Ink)
    (d : V → V → Ink) : Prop where
  glue : ∀ ⦃i j⦄, G.Adj i j → d i (R i j) = d j i
  edge : ∀ ⦃i j⦄, G.Adj i j → d i j + d j i = f s(i,j)

variable [Fintype V] [DecidableRel G.Adj]

theorem Rho.three (g : Geometry G) (r : Rho G R) (e : G.Adj i j) :
    back R i j ≠ j ∧ back R i j ≠ R i j ∧ R i (back R i j) = j := by
  have t := r.near e
  have d := r.away e
  obtain ⟨k,s,u,v⟩ := last_neighbor g e t d.symm
  have b := r.cycle e t ((v k).mpr (.inr (.inl rfl))) d.symm s.symm u.symm rfl
  unfold back
  rw [b.1]
  exact ⟨s,u,b.2⟩

theorem Rho.reverse (g : Geometry G) (r : Rho G R) : Rho G (back R) := by
  refine ⟨fun _ _ h => r.near (r.near h),fun _ _ h => (r.three g h).1,?_⟩
  intro i j k l a b c jk jl kl h
  have v := r.three g a
  rw [h] at v
  obtain ⟨u,w⟩ := r.cycle b a c jk.symm kl jl v.2.2
  simp [back,u,w,v.2.2]

variable [DecidableEq V] (D : Data G)

def around (i j : V) := if h : G.Adj i j then (D.vertexRotation ⟨(i,j),h⟩).snd else j

omit [Fintype V] [DecidableEq V] in
theorem around_eq (e : G.Adj i j) :
    around D i j = (D.vertexRotation ⟨(i,j),e⟩).snd := dite_eq_left e

omit [Fintype V] [DecidableEq V] in
theorem around_edge (e : G.Adj i j) : G.Adj i (around D i j) := by
  rw [around_eq _ e]
  have h := (D.vertexRotation ⟨(i,j),e⟩).adj
  rwa [D.vertexRotation_fst] at h

omit [Fintype V] [DecidableEq V] in
theorem around_dart (e : G.Adj i j) :
    D.vertexRotation ⟨(i,j),e⟩ = ⟨(i,around D i j),around_edge D e⟩ :=
  by
    apply Dart.ext
    exact Prod.ext (D.vertexRotation_fst _) (around_eq D e).symm

variable (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem cyclic_data : D.IsVertexwiseCyclic := by
  intro v
  refine ⟨⟨?_,D.vertexRotation.injective.injOn,?_⟩,?_⟩
  · intro d h
    exact (D.vertexRotation_fst d).trans h
  · intro d h
    refine ⟨D.vertexRotation.symm d,?_,D.vertexRotation.apply_symm_apply _⟩
    change (D.vertexRotation.symm d).fst = v
    rw [← D.vertexRotation_fst (D.vertexRotation.symm d),Equiv.apply_symm_apply]
    exact h
  intro d h e t
  exact sphere.vertexRotationCyclic d e (Eq.trans h (Eq.symm t))

include sphere in
theorem around_rho (g : Geometry G) : Rho G (around D) := by
  refine ⟨fun _ _ h => around_edge D h,?_,?_⟩
  · intro i j h e
    let d : G.Dart := ⟨(i,j),h⟩
    obtain ⟨k,_,a,_,n,_,_⟩ := arms g h
    have big : {z : G.Dart | z.fst = i}.Nontrivial :=
      ⟨d,rfl,⟨(i,k),a⟩,rfl,fun b => n (congrArg (fun z : G.Dart => z.snd) b)⟩
    exact (cyclic_data D sphere i).apply_ne big (show d.fst = i from rfl)
      (Dart.ext _ _ (Prod.ext (D.vertexRotation_fst d) ((around_eq D h).symm.trans e)))
  intro i j k l ij ik il jk jl kl e
  have c := Data.vertexRotation_three_cycle_of_eq_second G D (first := ⟨(i,j),ij⟩)
    (second := ⟨(i,k),ik⟩) (third := ⟨(i,l),il⟩)
    (fun i => (degree_instance_independent i _ _).trans (g.incidentDegree i))
    (cyclic_data D sphere)
    rfl rfl (fun b => jk (congrArg (fun z : G.Dart => z.snd) b))
    (fun b => jl (congrArg (fun z : G.Dart => z.snd) b))
    (fun b => kl (congrArg (fun z : G.Dart => z.snd) b))
    (by apply Dart.ext; exact Prod.ext (D.vertexRotation_fst _) ((around_eq D ij).symm.trans e))
  rw [around_eq D ik,around_eq D il,c.1,c.2]
  exact ⟨rfl,rfl⟩

include sphere in
theorem sides_of_single (g : Geometry G) {x y : V} {f : Sym2 V → Ink} (s : Single G x y f) :
    ∃ d, Sides G (around D) f d := by
  let S := D.toRotationSystem
  have c := MinimalSingletonContract.conserved_of_graph_flow D _
    (graph_boundary g (show Boundary G f 0 from s.sum))
  obtain ⟨p,hp⟩ := exists_facePotential S
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided S sphere)
    (orbitFaceInteriorDual_connected S sphere.spherical.cubic
      sphere.primalConnected sphere.vertexRotationCyclic)
    sphere.primalConnected sphere.spherical.euler _ c
  let d := fun i j => if e : G.Adj i j then p (dartOrbitFace S ⟨(i,j),e⟩) else 0
  have val (i j) (e : G.Adj i j) : d i j = p (dartOrbitFace S ⟨(i,j),e⟩) := dite_eq_left e
  refine ⟨d,⟨?_,?_⟩⟩
  · intro i j e
    rw [val _ _ (around_edge D e),val _ _ e.symm,← around_dart D e]
    exact congrArg p (dartOrbitFace_phi_eq S ⟨(j,i),e.symm⟩)
  intro i j e
  rw [val _ _ e,val _ _ e.symm]
  exact hp ⟨(i,j),e⟩

end
end FourColor.Augment.Local
