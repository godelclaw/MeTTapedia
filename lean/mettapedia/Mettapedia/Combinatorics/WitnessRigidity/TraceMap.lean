import Mettapedia.Combinatorics.WitnessRigidity.TraceTransfer

/-!
# First moments for arbitrary ternary quadratic maps
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem coordinates_sum (x : Vec I) : ∑ i, x i • (Pi.single i (1 : F) : Vec I) = x := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem quadratic (B : Quad (Vec I) F) : Degree (fun x => B x x) 2 := by
  let t (i : I) := B (Pi.single i 1)
  have e : (fun x => B x x) = ∑ i, (fun x => x i * t i x) := by
    funext x
    have q := congrArg (fun z => B z x) (coordinates_sum x)
    simpa only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Finset.sum_apply,t] using q.symm
  rw [e]
  unfold Degree
  apply Submodule.sum_mem
  intro i _
  have u := mul grid (coordinate i) (linear (t i))
  exact u

variable {J : Type*}

theorem components (b : Vec J) (L : Vec I →ₗ[F] Vec J) (Q : Quad (Vec I) (Vec J))
    (j : J) : Degree (fun x => value b L Q x j) 2 := by
  let l := (LinearMap.proj j : Vec J →ₗ[F] F).comp L
  let B : Quad (Vec I) F :=
    { toFun := fun x => (LinearMap.proj j).comp (Q x)
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro a x; ext z; simp }
  let W := space (id : Vec I → Vec I) (Radix I) 2
  exact W.add_mem (W.add_mem (constant (b j) 2) (mono id _ (by decide : 1 ≤ 2) (linear l)))
    (quadratic B)

variable [Fintype J] [DecidableEq J] {b : Vec J} {L : Vec I →ₗ[F] Vec J}
  {Q : Quad (Vec I) (Vec J)} {w : Vec I → F}

theorem quadratic_neutral (small : 2*Fintype.card J ≤ Fintype.card I)
    (a : Factors (value b L Q) w) (norm : ∑ x, w x = 1) (i : I)
    (zero : ∑ x, w x * x i = 0) :
    (∀ y, push (value b L Q) (fun x => x i) y = 0) ∧
    (∀ y, push (value b L Q) (fun _ => 1) y ≠ 0) :=
  neutral (components _ _ _) (coordinate i) (by omega) a norm zero

theorem quadratic_trace (small : 2*Fintype.card J ≤ Fintype.card I)
    {f : Vec I → F} {d : ℕ} (u : Degree f d) :
    Degree (push (value b L Q) f) (d / 2) :=
  push_degree (components _ _ _) u (by omega)

end Mettapedia.Combinatorics.WitnessRigidity.Trace
