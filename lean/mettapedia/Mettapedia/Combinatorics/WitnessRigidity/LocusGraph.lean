import Mettapedia.Combinatorics.WitnessRigidity.LocusChord

/-!
# Pure selector directions after arbitrary linear witness substitutions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module
variable {I W Y : Type*} [AddCommGroup W] [Module F W] [AddCommGroup Y] [Module F Y]

def graph (b : Vec I) (R : Vec I →ₗ[F] W) : Vec I →ₗ[F] Point I W where
  toFun d := direction b d (R d)
  map_add' x y := by
    simp [direction,funext_iff,mul_add]
  map_smul' t x := by
    simp [direction,funext_iff,mul_left_comm]

def Sees {U : Type*} [AddCommGroup U] [Module F U]
    (Q : Form I W Y) (E : U →ₗ[F] Point I W) {r : ℕ} (J : Y →ₗ[F] Vec (Fin r)) :=
  ∀ d, J (Q (E d) (E d)) = 0 → Q (E d) (E d) = 0

variable {o : Y} {L : Point I W →ₗ[F] Y} {Q : Form I W Y} {r : ℕ}

/-- The measurements can depend on the accepted point. -/
theorem Exact.isolate (h : Exact o L Q) {b : Vec I} {w : Cube I → W}
    (ok : ∀ x, value o L Q (lift b w x) = 0)
    {A Z : Type*} (p : Cube I → Vec A) (z : Cube I → Z)
    (E : Vec A →ₗ[F] Point I W)
    (diff : ∀ x y, z y = z x → lift b w y - lift b w x = E (p y - p x))
    (x : Cube I) (J : Y →ₗ[F] Vec (Fin r)) (see : Sees Q E J) :
    Isolate p z x r := by
  have d : Detect Q (lift b w) z x r := by
    refine ⟨J,fun y l e => h.chord ok x y ?_⟩
    rw [diff x y l] at e ⊢
    exact see _ e
  exact d.isolate (fun y _ => (ok y).trans (ok x).symm) E (diff x)

variable [Fintype I] [DecidableEq I] [Fintype W]

theorem Exact.slice (h : Exact o L Q)
    (b : Vec I) (R : Vec I →ₗ[F] W) (J : Y →ₗ[F] Vec (Fin r))
    (see : Sees Q (graph b R) J) :
    2^Fintype.card I ≤ Fintype.card W * cost (Bit I) (2*r) := by
  obtain ⟨w,ok⟩ := h.choose b
  let z := fun x => w x - R (sign x)
  have diff (x y) (a : z y = z x) :
      lift b w y - lift b w x = graph b R (sign y - sign x) := by
    rw [chord_direction]
    change w y - R (sign y) = w x - R (sign x) at a
    have e : w y - w x = R (sign y - sign x) := by
      rw [map_sub]
      linear_combination (norm := abel) a
    rw [e]
    rfl
  have t := sign_grid.labels (z := z) (fun x => h.isolate ok sign z (graph b R) diff x J see)
  simpa only [Cube,Fintype.card_fun,Fintype.card_bool] using t

end Mettapedia.Combinatorics.WitnessRigidity.Locus
