import Mettapedia.Combinatorics.WitnessRigidity.LocusGraph

/-!
# Keep some witness coordinates as polynomial variables

A residual label pays by its alphabet size. Each remaining trit pays
according to its exponents zero, one and two.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module
variable {I W Y : Type*} [AddCommGroup W] [Module F W] [AddCommGroup Y] [Module F Y]

def bundle {A : Type*} (b : Vec I) (R : Vec I →ₗ[F] W) (U : Vec A →ₗ[F] W) :
    Vec (I ⊕ A) →ₗ[F] Point I W where
  toFun p := direction b (p ∘ Sum.inl) (R (p ∘ Sum.inl) + U (p ∘ Sum.inr))
  map_add' x y := by
    change direction b (x ∘ Sum.inl + y ∘ Sum.inl)
      (R (x ∘ Sum.inl + y ∘ Sum.inl) + U (x ∘ Sum.inr + y ∘ Sum.inr)) = _
    simp [direction,funext_iff,mul_add,add_add_add_comm]
  map_smul' t x := by
    change direction b (t • (x ∘ Sum.inl))
      (R (t • (x ∘ Sum.inl)) + U (t • (x ∘ Sum.inr))) = _
    simp [direction,funext_iff,smul_add,mul_left_comm]

variable {o : Y} {L : Point I W →ₗ[F] Y} {Q : Form I W Y} {r : ℕ}
  {A Z : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype Z]

theorem Exact.hybrid (h : Exact o L Q)
    (b : Vec I) (R : Vec I →ₗ[F] W) (U : Vec A →ₗ[F] W)
    (z : W → Z) (f : W → Vec A)
    (split : ∀ a c, z a = z c → a - c = U (f a - f c))
    (J : Y →ₗ[F] Vec (Fin r)) (see : Sees Q (bundle b R U) J) :
    2^Fintype.card I ≤ Fintype.card Z * cost (mixed I A) (2*r) := by
  obtain ⟨w,ok⟩ := h.choose b
  let a := fun x => w x - R (sign x)
  let p := fun x => Sum.elim (sign x) (f (a x))
  have diff (x y) (l : z (a y) = z (a x)) :
      lift b w y - lift b w x = bundle b R U (p y - p x) := by
    rw [chord_direction]
    have e : w y - w x = R (sign y - sign x) + U (f (a y) - f (a x)) := by
      rw [← split _ _ l,map_sub]
      unfold a
      abel
    rw [e]
    rfl
  have t := (mixed_grid (f ∘ a)).labels (z := z ∘ a)
    (fun x => h.isolate ok p (z ∘ a) (bundle b R U) diff x J see)
  simpa only [Cube,Fintype.card_fun,Fintype.card_bool] using t

theorem Exact.free {o : Y} {L : Point I (Vec A) →ₗ[F] Y} {Q : Form I (Vec A) Y}
    (h : Exact o L Q)
    (b : Vec I) (J : Y →ₗ[F] Vec (Fin r))
    (see : ∀ d : Vec I, ∀ w : Vec A, J (Q (direction b d w) (direction b d w)) = 0 →
      Q (direction b d w) (direction b d w) = 0) :
    2^Fintype.card I ≤ cost (mixed I A) (2*r) := by
  have t : Sees Q (bundle b 0 LinearMap.id) J := by
    intro x e
    exact see _ _ e
  have w := h.hybrid b 0 LinearMap.id (fun _ => ()) id (fun _ _ _ => rfl) J t
  simpa using w

end Mettapedia.Combinatorics.WitnessRigidity.Locus
