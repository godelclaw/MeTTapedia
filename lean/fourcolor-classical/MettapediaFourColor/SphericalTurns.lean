import MettapediaFourColor.EulerianSpherePlanarity
import MettapediaFourColor.EulerianDartGeometry

/-!
# Integrating the three edge names on a sphere

Give each corner a turn modulo three. If the turns sum to zero about
each vertex and on each face, they are differences of edge names.
A dart indexes the corner *starting* at that dart in vertex order.

The signed incidence matrix has one column per corner and one row
per vertex or face. Its transpose kills exactly the constants. The
edge-to-corner difference map also kills exactly the constants. Euler's
identity therefore makes all consistent turns integrable.

For the application to Heawood signs see E. G. Belaga (2001),
*Mod 3 arithmetic on triangulated Riemann surfaces*, Appendix.
-/
namespace FourColor.SphericalTurns

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open GoertzelV24StellarDualStructure EulerianSphere
open Module LinearMap Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

abbrev K := ZMod 3

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geo : Geometry R)

include geo in
private theorem propagate {A : Type*} (p : R.D → A)
    (turn : ∀ d, p (R.rho d) = p d) (flip : ∀ d, p (R.alpha d) = p d)
    (x y : R.D) : p x = p y := by
  have h := wordReachable_pair_all_of_primalConnected R geo.connected geo.cyclic x y
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨g,member,rfl⟩ := step
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ih.trans (turn _).symm
    · exact ih.trans (flip _).symm

/-- Two consecutive edges in the vertex rotation meet at this corner. -/
def changeAt : (E → K) →ₗ[K] (R.D → K) where
  toFun x d := x (R.edgeOf (R.rho d)) - x (R.edgeOf d)
  map_add' x y := by ext d; simp only [Pi.add_apply]; abel
  map_smul' c x := by ext d; simp [mul_sub]

/-- Every corner links one vertex and one face. -/
def incidence : Matrix (V ⊕ OrbitFace R) R.D K := Matrix.of fun i d =>
  match i with
  | .inl v => if R.vertOf d = v then 1 else 0
  | .inr f => if dartOrbitFace R (R.alpha d) = f then -1 else 0

theorem atVertex (t : R.D → K) (v : V) :
    (incidence R).mulVecLin t (.inl v) = ∑ d ∈ R.dartsAt v, t d := by
  simp [mulVec, dotProduct, incidence, RotationSystem.dartsAt,
    Finset.sum_filter, ite_mul]

theorem atFace (t : R.D → K) (f : OrbitFace R) :
    (incidence R).mulVecLin t (.inr f) = -(∑ d ∈ orbitFaceDarts R f, t (R.alpha d)) := by
  simp only [mulVecLin_apply, mulVec, dotProduct, incidence, of_apply, ite_mul,
    neg_one_mul, zero_mul, ← Finset.sum_filter, Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_equiv R.alpha
  · intro d
    simp [mem_orbitFaceDarts_iff]
  · intros; rw [R.alpha_involutive]

theorem transpose_at (q : V ⊕ OrbitFace R → K) (d : R.D) :
    (incidence R)ᵀ.mulVecLin q d =
      q (.inl (R.vertOf d)) - q (.inr (dartOrbitFace R (R.alpha d))) := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec]
  simp [dotProduct, Fintype.sum_sum_type, incidence, ite_mul, sub_eq_add_neg]

private theorem nullity {A B : Type*} [Finite A]
    (L : (A → K) →ₗ[K] (B → K)) (a : A)
    (eq : ∀ x ∈ ker L, ∀ b, x b = x a) :
    finrank K (ker L) ≤ 1 := by
  let ev : ker L →ₗ[K] K := (LinearMap.proj a).domRestrict (ker L)
  have inj : Function.Injective ev := by
    intro x y he
    apply Subtype.ext
    ext b
    exact (eq x x.property b).trans (he.trans (eq y y.property b).symm)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

include geo in
private theorem edge_nullity : finrank K (ker (changeAt R)) ≤ 1 := by
  apply nullity _ (R.edgeOf R.outer)
  intro x hx e
  have turn (d : R.D) : x (R.edgeOf (R.rho d)) = x (R.edgeOf d) :=
    sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hx) d)
  have two := R.edge_fiber_two e
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
    (fun d => R.edgeOf d = e)).card)
  rw [← (Finset.mem_filter.mp hd).2]
  exact propagate R geo (fun d => x (R.edgeOf d)) turn (by simp [R.edge_alpha]) d _

include geo in
private theorem incidence_nullity : finrank K (ker (incidence R)ᵀ.mulVecLin) ≤ 1 := by
  apply nullity _ (.inl (R.vertOf R.outer))
  intro q hq
  have endpoint (d : R.D) :
      q (.inl (R.vertOf (R.alpha d))) = q (.inr (dartOrbitFace R d)) := by
    have e := congrFun (LinearMap.mem_ker.mp hq) (R.alpha d)
    rw [transpose_at,R.alpha_involutive] at e
    exact sub_eq_zero.mp e
  let p (d : R.D) := q (.inl (R.vertOf d))
  have turn (d : R.D) : p (R.rho d) = p d := by simp [p,R.vert_rho]
  have flip (d : R.D) : p (R.alpha d) = p d := by
    obtain ⟨e,rfl⟩ := R.phi.surjective d
    exact (endpoint (R.phi e)).trans ((congrArg (fun f => q (.inr f))
      (dartOrbitFace_phi_eq R e)).trans ((endpoint e).symm.trans (turn (R.alpha e)).symm))
  have all d := propagate R geo p turn flip d R.outer
  rintro (v | f)
  · obtain ⟨d,rfl⟩ := vertex_surjective R geo v
    exact all d
  · obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
    exact (endpoint d).symm.trans (all _)

private theorem consecutive (x : E → K) (d : R.D) :
    changeAt R x (R.alpha d) = x (R.edgeOf (R.phi d)) - x (R.edgeOf d) := by
  change x (R.edgeOf (R.phi d)) - x (R.edgeOf (R.alpha d)) = _
  rw [R.edge_alpha]

private theorem telescopes :
    LinearMap.range (changeAt R) ≤ ker (incidence R).mulVecLin := by
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  cases i with
  | inl v =>
    rw [atVertex]
    change (∑ d ∈ R.dartsAt v, (x (R.edgeOf (R.rho d)) - x (R.edgeOf d))) = 0
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    apply Finset.sum_equiv R.rho
    · simp [RotationSystem.dartsAt, R.vert_rho]
    · intros; rfl
  | inr f =>
    rw [atFace]
    simp only [consecutive, Finset.sum_sub_distrib, Pi.zero_apply, neg_eq_zero, sub_eq_zero]
    apply Finset.sum_equiv R.phi
    · simp only [mem_orbitFaceDarts_iff,dartOrbitFace_phi_eq, implies_true]
    · intros; rfl

include geo in
/-- There are E−1 independent edge changes. Euler gives exactly the
same dimension for the jointly closed turns. -/
theorem exactness :
    LinearMap.range (changeAt R) = ker (incidence R).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le (telescopes R)
  have x := LinearMap.finrank_range_add_finrank_ker (changeAt R)
  have y := LinearMap.finrank_range_add_finrank_ker (incidence R).mulVecLin
  have z := LinearMap.finrank_range_add_finrank_ker (incidence R)ᵀ.mulVecLin
  have rank : finrank K (LinearMap.range (incidence R)ᵀ.mulVecLin) =
      finrank K (LinearMap.range (incidence R).mulVecLin) := rank_transpose (incidence R)
  rw [rank] at z
  simp only [Module.finrank_pi, Fintype.card_sum] at x y z
  have a := incidence_nullity R geo
  have b := edge_nullity R geo
  have c := geo.euler
  have d := R.card_darts_eq_twice_card_edges
  omega

/-- Face turns are read on physical darts. Rotating a face preserves
its sign. At vertex v the incident corners start at the darts based at v. -/
structure Signing (s : R.D → K) : Prop where
  nonzero : ∀ d, s d ≠ 0
  face : ∀ d, s (R.phi d) = s d
  vertex : ∀ v, ∑ d ∈ R.dartsAt v, s d = 0

include geo in
/-- Modulo three a constant turn already closes on every triangle. -/
theorem integrate {s : R.D → K} (h : Signing R s) :
    ∃ x : E → K, ∀ d, x (R.edgeOf (R.phi d)) - x (R.edgeOf d) = s d := by
  let t (d : R.D) := s (R.alpha d)
  have closed : t ∈ ker (incidence R).mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext i
    cases i with
    | inl v =>
      refine (atVertex R t v).trans (Eq.trans ?_ (h.vertex v))
      apply Finset.sum_equiv R.rho
      · simp [RotationSystem.dartsAt,R.vert_rho]
      · intro d _
        have eq := h.face (R.alpha d)
        change s (R.rho (R.alpha (R.alpha d))) = _ at eq
        rw [R.alpha_involutive] at eq
        exact eq.symm
    | inr f =>
      obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
      let F := orbitFaceDarts R (dartOrbitFace R d)
      have same (e : R.D) (he : e ∈ F) : t (R.alpha e) = s d := by
        have cycle : R.phi.SameCycle d e := by
          change e ∈ orbitFaceDarts R (dartOrbitFace R d) at he
          rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at he
          exact (Finset.mem_filter.mp he).2
        obtain ⟨m,hm⟩ := cycle.exists_nat_pow_eq
        have iter (n : ℕ) : s ((R.phi ^ n) d) = s d := by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,h.face,ih]
        simp only [t,R.alpha_involutive,← hm,iter]
      rw [atFace, Finset.sum_congr rfl same, Finset.sum_const]
      change -(F.card • s d) = 0
      rw [show F.card = 3 from geo.triangles _, nsmul_eq_mul]
      rw [show (↑(3 : ℕ) : K) = 0 by decide +kernel, zero_mul, neg_zero]
  rw [← exactness R geo] at closed
  obtain ⟨x,hx⟩ := closed
  refine ⟨x, fun d => ?_⟩
  rw [← consecutive]
  simpa only [t,R.alpha_involutive] using congrFun hx (R.alpha d)

end
end FourColor.SphericalTurns
