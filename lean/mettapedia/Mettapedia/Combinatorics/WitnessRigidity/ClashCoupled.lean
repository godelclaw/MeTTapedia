import Mettapedia.Combinatorics.WitnessRigidity.ClashHits

/-!
# The dual inequality for coupled witnesses
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq Y] [Fintype Y]
  [Fintype I] [DecidableEq I] [Fintype Z] [AddCommGroup Z] [Module F Z]
  {P : Input I → Y} {T : Vec I × Z → Y}

def leftMass (P : Input I → Y) (f : Y →ₗ[F] F) :=
  ∑ x, corr (family (f ∘ P) x) (family (f ∘ P) x)

def rightMass (T : Vec I × Z → Y) (f : Y →ₗ[F] F) :=
  corr (f ∘ pure T) (f ∘ pure T)

def joint (P : Input I → Y) (T : Vec I × Z → Y) (f : Y →ₗ[F] F) :=
  ∑ b : I → Bool, cross (family (f ∘ P) (digits b)) (family (f ∘ T) (digits b))

omit [Fintype Y] [DecidableEq Y] in
theorem coupled (p : Quadratic P) (t : Quadratic T) (f : Y →ₗ[F] F) :
    3^Fintype.card I * (joint P T f)^2 ≤ (4^Fintype.card I * leftMass P f) * rightMass T f := by
  apply compare_cross (compose p f) (fun b => family (f ∘ T) (digits b)) _
    (norm_nonneg (f ∘ pure T))
  intro b
  have g : pure (f ∘ T) = f ∘ pure T := by funext z; simp [pure,polar]
  rw [← g]
  exact upper (compose t f) _

omit [Fintype Y] [DecidableEq Y] in
theorem together [Fintype (Y →ₗ[F] F)] (p : Quadratic P) (t : Quadratic T) :
    3^Fintype.card I * (∑ f, joint P T f)^2 ≤
      (4^Fintype.card I * ∑ f, leftMass P f) * ∑ f, rightMass T f := by
  let k := (3:ℤ)^Fintype.card I
  let v := (4:ℤ)^Fintype.card I
  have nn (f : Y →ₗ[F] F) : 0 ≤ leftMass P f :=
    sum_nonneg fun _ _ => norm_nonneg _
  have ok (f : Y →ₗ[F] F) : (k * joint P T f)^2 ≤
      k * (v * leftMass P f) * rightMass T f := by
    rw [mul_pow,sq k,mul_assoc k,mul_assoc k]
    exact mul_le_mul_of_nonneg_left (coupled p t f) (by unfold k; positivity)
  have g := aggregate_square (fun f => k * (v * leftMass P f)) (rightMass T)
    (fun f => k * joint P T f) (fun f => by unfold k v; have := nn f; positivity)
    (fun f => norm_nonneg _) ok
  rw [← mul_sum,← mul_sum,← mul_sum,mul_pow,sq k,mul_assoc k,mul_assoc k] at g
  exact le_of_mul_le_mul_left g (by unfold k; positivity : 0 < k)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
