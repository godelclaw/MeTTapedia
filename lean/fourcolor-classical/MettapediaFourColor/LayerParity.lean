import MettapediaFourColor.TriangularFaceSeparation
import Mettapedia.GraphTheory.FourColor.RotationClosedEdgePotential
import Mettapedia.GraphTheory.FourColor.GoertzelV24NonisolatedFaceDualConnectedness

/-!
# Completing a prescribed first colour bit

The horizontal edges are the ones on which the first bit agrees. Component
parity is dual to completing all the crossing edges to an even subgraph.
On the sphere that subgraph bounds faces. Their indicator alternates
across crossings, giving the missing second edge difference.
-/
namespace FourColor.LayerParity

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24RotationCycleSpace
open GoertzelV24FaceBoundaryLinearAlgebra
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

abbrev diff := (incidenceMatrix R).transpose.mulVecLin

theorem diff_dart (p : V → F2) (d : R.D) :
    diff R p (R.edgeOf d) = p (R.vertOf d) + p (R.vertOf (R.alpha d)) := by
  rw [diff, transpose_incidenceMatrix_apply_edge]
  rcases R.edge_fiber_two_cases rfl (chosenDart_edgeOf R (R.edgeOf d)) with h | h
  · rw [h]
  · rw [h, R.alpha_involutive, add_comm]

/-- Every union of horizontal components has even total ambient degree. -/
def Balanced (p : V → F2) : Prop :=
  ∀ x : V → F2, (∀ e, diff R p e = 0 → diff R x e = 0) →
    ∑ v, (EulerianSphere.degree R v : F2) * x v = 0

def Covers (p z : E → F2) : Prop := ∀ e, p e ≠ 0 → z e = 1

private def mask (p : V → F2) : (V → F2) →ₗ[F2] (E → F2) where
  toFun x e := if diff R p e = 0 then diff R x e else 0
  map_add' x y := by ext e; simp; split <;> simp
  map_smul' a x := by ext e; simp

private def total : (V → F2) →ₗ[F2] F2 where
  toFun x := ∑ e, diff R x e
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

private theorem pair (z : E → F2) (x : V → F2) :
    z ⬝ᵥ diff R x = (incidenceMatrix R).mulVec z ⬝ᵥ x := by
  rw [diff, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem total_eq (x : V → F2) :
    total R x = ∑ v, (EulerianSphere.degree R v : F2) * x v := by
  have h : (incidenceMatrix R).mulVec (fun _ => 1) =
      fun v => (EulerianSphere.degree R v : F2) := by
    funext v
    rw [EulerianSphere.degree, ← R.incidentEdges_card_eq_dartsAt_card]
    simp only [Matrix.mulVec, dotProduct, incidenceMatrix, mul_one, ← Finset.sum_filter]
    simp [RotationSystem.incidentEdges]
  have k := pair R (fun _ => 1) x
  rw [h] at k
  simpa [dotProduct, total] using k

/-- Duality on the horizontal incidence matrix, valid on any rotation. -/
theorem balanced_iff (p : V → F2) :
    Balanced R p ↔ ∃ z ∈ cycleSpace R, Covers (diff R p) z := by
  constructor
  · intro h
    have mem : total R ∈ LinearMap.range (mask R p).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro x hx
      rw [total_eq]
      apply h x
      intro e he
      simpa only [mask,LinearMap.coe_mk,AddHom.coe_mk,he,ite_true,Pi.zero_apply] using
        congrFun (LinearMap.mem_ker.mp hx) e
    obtain ⟨l,hl⟩ := mem
    let u : E → F2 := fun e => l (Pi.single e 1)
    have expand (w : E → F2) : l w = ∑ e, u e * w e := by
      have hw : w = ∑ e, w e • (Pi.single e (1 : F2) : E → F2) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      conv => lhs; rw [hw]
      simp [map_sum,u,mul_comm]
    let z : E → F2 := fun e => 1 + if diff R p e = 0 then u e else 0
    refine ⟨z, ?_, fun e he => by simp only [z,he,ite_false,add_zero]⟩
    have vanish (x : V → F2) : z ⬝ᵥ diff R x = 0 := by
      have eq : l (mask R p x) = total R x := DFunLike.congr_fun hl x
      rw [expand] at eq
      calc
        _ = total R x + ∑ e, u e * mask R p x e := by
          change _ = (∑ e, diff R x e) + _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro e _
          simp [z, mask,add_mul]
        _ = 0 := by rw [eq,zmod2_add_self]
    rw [cycleSpace,LinearMap.mem_ker]
    funext v
    have a := vanish (Pi.single v 1)
    rw [pair,dotProduct_single,mul_one] at a
    exact a
  · rintro ⟨z,hz,hc⟩ x hx
    rw [← total_eq]
    change (∑ e, diff R x e) = 0
    calc
      _ = z ⬝ᵥ diff R x := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : diff R p e = 0
        · rw [hx e h,mul_zero]
        · rw [hc e h,one_mul]
      _ = 0 := by
        rw [cycleSpace,LinearMap.mem_ker,Matrix.mulVecLin_apply] at hz
        rw [pair,hz,zero_dotProduct]

/-- Inspect all three vertices of a literal facial walk. -/
def Mixed (p : V → F2) : Prop :=
  ∀ d : R.D, ¬ (p (R.vertOf d) = p (R.vertOf (R.phi d)) ∧
    p (R.vertOf (R.phi d)) = p (R.vertOf (R.phi (R.phi d))))

def Extends (p q : V → F2) : Prop :=
  ∀ d : R.D, p (R.vertOf d) = p (R.vertOf (R.alpha d)) →
    q (R.vertOf d) ≠ q (R.vertOf (R.alpha d))

theorem step (d : R.D) : R.vertOf (R.phi d) = R.vertOf (R.alpha d) := R.vert_rho _

def reading (p q : V → F2) (d : R.D) : F2 :=
  let a := R.vertOf d
  let b := R.vertOf (R.phi d)
  let c := R.vertOf (R.phi (R.phi d))
  if p a = p b then q b + q c + p b else q a + q b + p a

private theorem triangle_test : ∀ a b c x y z : F2,
    (a = b → x ≠ y) → (b = c → y ≠ z) → (c = a → z ≠ x) →
    ¬ (a = b ∧ b = c) ∧
    (if a = b then y+z+b else x+y+a) = (if b = c then z+x+c else y+z+b) := by
  decide +kernel

variable (s : EulerianSphere.Geometry R)

include s in
theorem triple (d : R.D) :
    orbitFaceDarts R (dartOrbitFace R d) = {d,R.phi d,R.phi (R.phi d)} := by
  symm
  have ne := EulerianDartGeometry.face_not_fixed R
  apply Finset.eq_of_subset_of_card_le
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_orbitFaceDarts_iff,
      dartOrbitFace_phi_eq, and_self]
  · have two : R.phi (R.phi d) ≠ d := fun h =>
      TriangularFaceVertices.source_two_ne R s d (congrArg R.vertOf h)
    rw [s.triangles,Finset.card_triple_eq_three_iff.mpr
      ⟨(ne d).symm,two.symm,(ne _).symm⟩]

include s in
theorem forward (p q : V → F2) (good : Extends R p q) :
    Mixed R p ∧ Balanced R p := by
  have adj (d : R.D) : p (R.vertOf d) = p (R.vertOf (R.phi d)) →
      q (R.vertOf d) ≠ q (R.vertOf (R.phi d)) := by rw [step]; exact good d
  have test (d : R.D) : ¬ (p (R.vertOf d) = p (R.vertOf (R.phi d)) ∧
      p (R.vertOf (R.phi d)) = p (R.vertOf (R.phi (R.phi d)))) ∧
      reading R p q d = reading R p q (R.phi d) := by
    have last := adj (R.phi (R.phi d))
    rw [EulerianDartGeometry.triangular R s] at last
    simp only [reading,EulerianDartGeometry.triangular R s]
    exact triangle_test _ _ _ _ _ _ (adj d) (adj _) last
  refine ⟨fun d => (test d).1,(balanced_iff R p).mpr ?_⟩
  let t (f : OrbitFace R) := reading R p q (Quotient.out f)
  have read (d : R.D) : t (dartOrbitFace R d) = reading R p q d := by
    have h : (dartOrbitFace R d).out ∈ orbitFaceDarts R (dartOrbitFace R d) :=
      (mem_orbitFaceDarts_iff _ _ _).mpr (Quotient.out_eq _)
    rw [triple R s] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    unfold t
    rcases h with e|e|e
    · rw [e]
    · rw [e,← (test d).2]
    · rw [e,← (test (R.phi d)).2,← (test d).2]
  have two : OrbitFacesTwoSided R := by
    intro d same
    have eq := TriangularFaceVertices.source_injective R s
      ((dartOrbitFace_phi_eq R d).trans same) (step R d)
    apply TriangularFaceVertices.source_two_ne R s d
    rw [eq,step,R.alpha_involutive]
  refine ⟨orbitFaceBoundaryLinearMap R t,
    range_faceBoundaryLinearMap_le_cycleSpace R two ⟨t,rfl⟩,?_⟩
  intro e h
  obtain ⟨d,rfl⟩ := show ∃ d, R.edgeOf d = e from ⟨_,chosenDart_edgeOf R e⟩
  rw [diff_dart] at h
  have ne : p (R.vertOf d) ≠ p (R.vertOf (R.alpha d)) := fun eq =>
    h (by rw [eq,zmod2_add_self])
  rw [orbitFaceBoundaryLinearMap_apply_edgeOf R two,read,read]
  simp only [reading,step,R.alpha_involutive,ne,Ne.symm ne,ite_false]
  rw [← f2_add_eq_one_iff_ne] at ne
  exact (by decide +kernel : ∀ a b x y : F2, a+b=1 → x+y+a+(y+x+b)=1) _ _ _ _ ne

def edgeBit (p : V → F2) (t : OrbitFace R → F2) (d : R.D) : F2 :=
  if p (R.vertOf d) = p (R.vertOf (R.phi d)) then 1
  else t (dartOrbitFace R d) + p (R.vertOf d)

private theorem flat_test : ∀ a b c t : F2, ¬ (a=b ∧ b=c) →
    (if a=b then (1:F2) else t+a) + (if b=c then 1 else t+b) +
      (if c=a then 1 else t+c) = 0 := by decide +kernel

open GoertzelV24RotationTaitPotential GoertzelV24NonisolatedFaceDualConnectedness

include s in
theorem complete (p : V → F2) (mix : Mixed R p) (bal : Balanced R p) :
    ∃ q, Extends R p q := by
  have two : OrbitFacesTwoSided R := by
    intro d same
    have eq := TriangularFaceVertices.source_injective R s
      ((dartOrbitFace_phi_eq R d).trans same) (step R d)
    apply TriangularFaceVertices.source_two_ne R s d
    rw [eq,step,R.alpha_involutive]
  have dual := orbitFaceInteriorDual_connected_of_vertexCovered R
    (EulerianSphere.vertex_surjective R s) s.connected s.cyclic
  obtain ⟨z,hz,hc⟩ := (balanced_iff R p).mp bal
  rw [← range_faceBoundaryLinearMap_eq_cycleSpace R two dual s.connected s.euler] at hz
  obtain ⟨t,rfl⟩ := hz
  have flip (d : R.D) : edgeBit R p t (R.alpha d) = edgeBit R p t d := by
    simp only [edgeBit,step,R.alpha_involutive]
    by_cases h : p (R.vertOf d) = p (R.vertOf (R.alpha d))
    · rw [h,ite_eq_left rfl,ite_eq_left rfl]
    rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    have ne := (f2_add_eq_one_iff_ne _ _).mpr h
    have a := hc (R.edgeOf d) (by rw [diff_dart,ne]; exact one_ne_zero)
    rw [orbitFaceBoundaryLinearMap_apply_edgeOf R two] at a
    exact (by decide +kernel : ∀ a b i j : F2, a+b=1 → i+j=1 → j+b=i+a) _ _ _ _ ne a
  let w : E → Color := fun e => (edgeBit R p t (chosenDart R e),0)
  have read (d : R.D) : w (R.edgeOf d) = (edgeBit R p t d,0) := by
    unfold w
    rcases R.edge_fiber_two_cases rfl (chosenDart_edgeOf R (R.edgeOf d)) with h | h
    · rw [h]
    · rw [h,flip]
  have closed (f : OrbitFace R) : ∑ e ∈ orbitFaceBoundary R f, w e = 0 := by
    have inj := Finset.card_image_iff.mp (orbitFaceBoundarySimple_of_twoSided R two f)
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
    rw [orbitFaceBoundary, Finset.sum_image inj, triple R s]
    have two' : R.phi (R.phi d) ≠ d := fun h =>
      TriangularFaceVertices.source_two_ne R s d (congrArg R.vertOf h)
    have ne := EulerianDartGeometry.face_not_fixed R
    rw [Finset.sum_insert (by simp only [Finset.mem_insert,Finset.mem_singleton,
        (ne d).symm,two'.symm,or_self,not_false_eq_true]),
      Finset.sum_insert (by simpa only [Finset.mem_singleton] using (ne (R.phi d)).symm),
      Finset.sum_singleton,read,read,read,← add_assoc]
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_zero,edgeBit,dartOrbitFace_phi_eq,
        EulerianDartGeometry.triangular R s]
      exact flat_test _ _ _ _ (mix d)
    · simp
  let root := R.vertOf R.outer
  refine ⟨fun x => (potential R w s.connected root x).1,?_⟩
  intro d h
  have eq := congrArg Prod.fst (RotationClosedEdgePotential.potential_difference
    R two dual s.connected s.euler w closed root d)
  rw [read,edgeBit,step,ite_eq_left h] at eq
  exact (f2_add_eq_one_iff_ne _ _).mp eq

include s in
theorem criterion (p : V → F2) :
    (∃ q, Extends R p q) ↔ Mixed R p ∧ Balanced R p :=
  ⟨fun ⟨q,h⟩ => forward R s p q h,fun ⟨a,b⟩ => complete R s p a b⟩

end
end FourColor.LayerParity
