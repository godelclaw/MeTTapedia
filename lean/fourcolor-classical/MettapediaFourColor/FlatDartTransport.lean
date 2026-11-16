import MettapediaFourColor.EulerianDartGeometry

/-!
# Commuting native transports at a six-valent endpoint

The translations are words in the actual edge flip and vertex rotation.
Triangular faces give the braid relation. The six-step vertex return then
makes the two local translation orders agree on the same original dart.
No injective planar development or colouring is assumed.
-/
namespace FourColor.FlatDartTransport
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor EulerianSphere

private theorem braid {G : Type*} [Group G] (r a : G)
    (aa : a * a = 1) (tri : (r * a)^3 = 1) : a * r * a = r⁻¹ * a * r⁻¹ := by
  have first : r*(a*r*a)*(r*a) = 1 := by
    calc
      _ = (r*a)^3 := by simp [pow_succ,mul_assoc]
      _ = 1 := tri
  have second : r*(r⁻¹*a*r⁻¹)*(r*a) = 1 := by
    calc
      _ = a*a := by group
      _ = 1 := aa
  apply mul_left_cancel (a := r)
  exact mul_right_cancel (first.trans second.symm)

private theorem translation_word {G : Type*} [Group G] (r a : G)
    (aa : a * a = 1) (tri : (r * a)^3 = 1) :
    r^3*a*r^2*a*r = r^2*a*(r⁻¹)^2*a := by
  have inverse : a⁻¹ = a := inv_eq_of_mul_eq_one_right aa
  have conjugate : a*r^2*a = (a*r*a)^2 := by
    calc
      _ = a*r^2*a⁻¹ := by rw [inverse]
      _ = (a*r*a⁻¹)^2 := by simp only [pow_two]; group
      _ = _ := by rw [inverse]
  calc
    _ = r^3*(a*r^2*a)*r := by group
    _ = r^3*(a*r*a)^2*r := by rw [conjugate]
    _ = r^3*(r⁻¹*a*r⁻¹)^2*r := by rw [braid r a aa tri]
    _ = _ := by
      rw [show (r⁻¹*a*r⁻¹)^2 = (r⁻¹*a*r⁻¹)*(r⁻¹*a*r⁻¹) by rw [pow_two]]
      group

noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)

def along : Perm R.D := R.rho^3*R.alpha
def across : Perm R.D := R.rho^2*R.alpha*R.rho

private theorem flip_squared : R.alpha*R.alpha = 1 := by
  ext d
  exact R.alpha_involutive d

include geometry in
private theorem face_cubed : (R.rho*R.alpha)^3 = 1 := by
  ext d
  exact EulerianDartGeometry.triangular R geometry d

include geometry in
theorem triangular_braid :
    R.alpha * R.rho * R.alpha = R.rho⁻¹ * R.alpha * R.rho⁻¹ :=
  braid R.rho R.alpha (flip_squared R) (face_cubed R geometry)

include geometry in
/-- Both paths end at the same directed native edge, not merely the same
vertex or a coordinate with the same colour. -/
theorem commute_at (d : R.D) (six : degree R (R.vertOf (R.alpha d)) = 6) :
    along R (across R d) = across R (along R d) := by
  have period := EulerianDartGeometry.vertex_period R geometry (R.alpha d)
  rw [six] at period
  have inverse : ((R.rho⁻¹)^2) (R.alpha d) = (R.rho^4) (R.alpha d) := by
    apply (R.rho^2).injective
    change ((R.rho^2)*(R.rho⁻¹)^2) (R.alpha d) =
      ((R.rho^2)*(R.rho^4)) (R.alpha d)
    rw [show R.rho^2*(R.rho⁻¹)^2 = 1 by group,
      show R.rho^2*R.rho^4 = R.rho^6 by group]
    exact period.symm
  have word := translation_word R.rho R.alpha (flip_squared R) (face_cubed R geometry)
  change ((R.rho^3*R.alpha)*(R.rho^2*R.alpha*R.rho)) d =
    ((R.rho^2*R.alpha*R.rho)*(R.rho^3*R.alpha)) d
  rw [show (R.rho^3*R.alpha)*(R.rho^2*R.alpha*R.rho) =
    R.rho^3*R.alpha*R.rho^2*R.alpha*R.rho by group,word]
  change (R.rho^2) (R.alpha (((R.rho⁻¹)^2) (R.alpha d))) = _
  rw [inverse]
  change (R.rho^2*R.alpha*R.rho^4*R.alpha) d = _
  rw [show R.rho^2*R.alpha*R.rho^4*R.alpha =
    (R.rho^2*R.alpha*R.rho)*(R.rho^3*R.alpha) by group]

include geometry in
/-- Transport a whole row, retaining each actual directed edge. -/
theorem row_transport (d : R.D) (n : ℕ)
    (regular : ∀ j < n, degree R (R.vertOf (R.alpha ((along R)^[j] d))) = 6) :
    (along R)^[n] (across R d) = across R ((along R)^[n] d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih (fun j small => regular j (by omega))]
    exact commute_at R geometry ((along R)^[n] d) (regular n (by omega))

include geometry in
/-- A native period propagates to the next regular row. It is not guessed
from repeated vertex names or independent boundary observations. -/
theorem period_transport (d : R.D) (n : ℕ)
    (regular : ∀ j < n, degree R (R.vertOf (R.alpha ((along R)^[j] d))) = 6)
    (period : (along R)^[n] d = d) :
    (along R)^[n] (across R d) = across R d := by
  rw [row_transport R geometry d n regular,period]

include geometry in
theorem return_iff (d : R.D) (n : ℕ)
    (regular : ∀ j < n, degree R (R.vertOf (R.alpha ((along R)^[j] d))) = 6) :
    (along R)^[n] (across R d) = across R d ↔ (along R)^[n] d = d := by
  rw [row_transport R geometry d n regular]
  exact (across R).injective.eq_iff

end
end FourColor.FlatDartTransport
