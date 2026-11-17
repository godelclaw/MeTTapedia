import MettapediaFourColor.NativeSimpleCore
import MettapediaFourColor.EulerianSimpleColouring

/-!
# Faithfully realizing a simple native sphere on its graph darts

Endpoint uniqueness gives an actual dart equivalence, retaining edge
reversal and the cyclic vertex permutation. No parallel edge is discarded.
Native degrees, triangular faces and spherical Euler balance transport to
the ordinary simple-graph rotation consumed by geometric wheel recognition.
-/
namespace FourColor.NativeSimpleRealization

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (simple : NativeSimpleCore.Simple R)

local notation "G" => rotationPrimalGraph R

def dartEquiv : R.D ≃ (G).Dart := Equiv.ofBijective
  (fun d => ⟨(R.vertOf d,R.vertOf (R.alpha d)),⟨d,rfl,rfl⟩⟩) (by
    constructor
    · intro a b same
      exact simple a b (congrArg (fun x : (G).Dart => x.fst) same)
        (congrArg (fun x : (G).Dart => x.snd) same)
    · intro x
      obtain ⟨d,source,target⟩ := x.adj
      refine ⟨d,?_⟩
      apply SimpleGraph.Dart.ext
      exact Prod.ext source target)

theorem source (d : R.D) : (dartEquiv R simple d).fst = R.vertOf d := rfl
theorem target (d : R.D) : (dartEquiv R simple d).snd = R.vertOf (R.alpha d) := rfl

theorem symm_source (d : (G).Dart) : R.vertOf ((dartEquiv R simple).symm d) = d.fst :=
  congrArg (fun x : (G).Dart => x.fst) ((dartEquiv R simple).apply_symm_apply d)

theorem edge (d : R.D) : dartEquiv R simple (R.alpha d) = (dartEquiv R simple d).symm := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (congrArg R.vertOf (R.alpha_involutive d))

def data : SimpleGraphDartRotation.Data (G) where
  vertexRotation := (dartEquiv R simple).permCongr R.rho
  vertexRotation_fst d := by
    change R.vertOf (R.rho ((dartEquiv R simple).symm d)) = d.fst
    rw [R.vert_rho,symm_source]
  outer := dartEquiv R simple R.outer

theorem vertex (d : R.D) : (data R simple).vertexRotation (dartEquiv R simple d) =
    dartEquiv R simple (R.rho d) := by
  simp only [data,Equiv.permCongr_apply,Equiv.symm_apply_apply]

theorem vertex_pow (n : ℕ) (d : R.D) :
    ((data R simple).vertexRotation ^ n) (dartEquiv R simple d) =
      dartEquiv R simple ((R.rho ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,ih,vertex,pow_succ',Perm.mul_apply]

theorem face (d : R.D) : (data R simple).toRotationSystem.phi (dartEquiv R simple d) =
    dartEquiv R simple (R.phi d) := by
  change (data R simple).vertexRotation ((dartEquiv R simple d).symm) = _
  rw [← edge,vertex]
  rfl

theorem cyclic (geometry : Geometry R) : (data R simple).IsVertexwiseCyclic := by
  intro v
  let p := (data R simple).vertexRotation
  have keep (d : (G).Dart) : (p d).fst = d.fst := (data R simple).vertexRotation_fst d
  refine ⟨⟨fun d hd => (keep d).trans hd,p.injective.injOn,?_⟩,?_⟩
  · intro d hd
    refine ⟨p.symm d,?_,p.apply_symm_apply d⟩
    have same := keep (p.symm d)
    rw [p.apply_symm_apply] at same
    exact same.symm.trans hd
  · intro d hd e he
    let x := (dartEquiv R simple).symm d
    let y := (dartEquiv R simple).symm e
    have same : R.vertOf x = R.vertOf y :=
      (symm_source R simple d).trans (hd.trans (he.symm.trans (symm_source R simple e).symm))
    obtain ⟨n,step⟩ := (geometry.cyclic x y same).exists_nat_pow_eq
    refine ⟨(n : ℤ),?_⟩
    have result := vertex_pow R simple n x
    rw [step] at result
    simpa only [x,y,Equiv.apply_symm_apply,zpow_natCast] using result

theorem triangles (geometry : Geometry R) :
    ∀ f : OrbitFace (data R simple).toRotationSystem,
      (orbitFaceDarts (data R simple).toRotationSystem f).card = 3 := by
  apply EulerianDartGeometry.triangles_of_cube
  intro x
  obtain ⟨d,rfl⟩ := (dartEquiv R simple).surjective x
  rw [face,face,face,EulerianDartGeometry.triangular R geometry]

include simple in
theorem degree (v : V) : (G).degree v = EulerianSphere.degree R v := by
  let X := {d : R.D // R.vertOf d = v}
  let e : X ≃ (G).neighborSet v := Equiv.ofBijective
    (fun d => ⟨R.vertOf (R.alpha d.val),⟨d.val,d.property,rfl⟩⟩) (by
      constructor
      · intro a b same
        apply Subtype.ext
        exact simple a.val b.val (a.property.trans b.property.symm) (congrArg Subtype.val same)
      · rintro ⟨w,⟨d,src,dst⟩⟩
        exact ⟨⟨d,src⟩,Subtype.ext dst⟩)
  have count : Fintype.card X = EulerianSphere.degree R v :=
    Fintype.card_of_subtype _ (fun d => by simp [RotationSystem.dartsAt])
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr e).symm.trans count

theorem sphere (geometry : Geometry R) : SphericalSixStarSupply.Sphere (G) (data R simple) := by
  let S := (data R simple).toRotationSystem
  have count : Fintype.card S.D = Fintype.card R.D := (Fintype.card_congr (dartEquiv R simple)).symm
  have edges : Fintype.card (G).edgeSet = Fintype.card E := by
    have first := S.card_darts_eq_twice_card_edges
    have second := R.card_darts_eq_twice_card_edges
    omega
  have faces : Fintype.card (OrbitFace S) = Fintype.card (OrbitFace R) := by
    have first : Fintype.card S.D = 3 * Fintype.card (OrbitFace S) := by
      calc
        _ = ∑ f : OrbitFace S, (orbitFaceDarts S f).card :=
          (sum_card_orbitFaceDarts_eq_card_darts S).symm
        _ = ∑ _f : OrbitFace S, 3 :=
          Finset.sum_congr rfl (fun f _ => triangles R simple geometry f)
        _ = _ := by simp [Nat.mul_comm]
    have second := EulerianSphere.dart_count R geometry
    omega
  exact ⟨geometry.connected,cyclic R simple geometry,by rw [edges,faces]; exact geometry.euler,
    triangles R simple geometry⟩

end
end FourColor.NativeSimpleRealization
