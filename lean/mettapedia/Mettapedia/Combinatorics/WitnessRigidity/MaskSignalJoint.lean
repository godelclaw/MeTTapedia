import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalWeakness

/-!
# Giving both outputs together costs no fewer probes than giving the verdict
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {v : (I → Bool) → ℤ} {l : ℤ} {s : Finset I} {x : I → Bool}
variable {p f g : (I → Bool) → Bool} {d : ℕ}
variable {A : Type*} {k : ℕ}

def joint (p f : (I → Bool) → Bool) (x : I → Bool) := (f x,off p f x)
def observed (f : (I → Bool) → Bool) (d : ℕ) (x : I → Bool) := (f x,multiplicity f d x)

omit [Fintype I] [DecidableEq I] in
theorem split (p f g : (I → Bool) → Bool) (x : I → Bool) (w : Bool × Bool → ℤ) :
    2 * (w (joint p f x) - w (joint p g x)) =
      diff f g x * (w (true,false) + w (true,true) - w (false,false) - w (false,true)) +
      signal p f g x * (w (false,true) + w (true,true) - w (false,false) - w (true,false)) := by
  unfold joint diff signal bit off err
  cases p x <;> cases f x <;> cases g x <;> simp <;> ring

theorem same_joint (hp : Alternates p) (hf : Extremal p f d) (hg : Extremal p g d)
    (hk : (d : ℤ) + 2*k < Fintype.card I) : Same k (joint p f) (joint p g) := by
  intro t
  have hh (a) : ∑ x, diff f g x * (t a).run x = 0 := depth (value_eigen hp hf hg) _ hk id
  have hw (a) : ∑ x, signal p f g x * (t a).run x = 0 :=
    depth (error_eigen hp hf hg) _ (by omega) id
  have he := sum_congr (s₁ := univ) rfl
    (fun x _ => split p f g x (fun a => (t a).run x))
  rw [← mul_sum,sum_sub_distrib] at he
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,hh,hw,
    add_zero,sub_zero] at he
  unfold score
  omega

theorem joint_threshold (hp : Alternates p) (hf : Extremal p f d) (hg : Extremal p g d)
    (hcf : Faced f d) (hcg : Faced g d) (hd : 0 < d)
    (hk : 2*k + d = Fintype.card I) (hv : FirstAt f g k) :
    FirstAt (observed f d) (observed g d) k := by
  refine ⟨fun j hj => ?_,fun h => hv.2 (h.map Prod.fst)⟩
  let a := fun z : Bool × Bool => (z.1, if z.2 then Fintype.card I / d else 1)
  have he (u) (hu : Extremal p u d) (hc : Faced u d) : observed u d = a ∘ joint p u := by
    funext x
    rw [observed,decode hp hu hc hd]
    rfl
  rw [he _ hf hcf,he _ hg hcg]
  exact (same_joint hp hf hg (k := j) (by omega)).map a

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
