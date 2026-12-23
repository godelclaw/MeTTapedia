import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalTranscript

/-!
# Two exact levels for the error and the verdict
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {v : (I → Bool) → ℤ} {l : ℤ} {s : Finset I} {x : I → Bool}
variable {p f g : (I → Bool) → Bool} {d : ℕ}

def err (p f : (I → Bool) → Bool) (x : I → Bool) : ℤ := if p x = f x then 0 else 1

def signal (p f g : (I → Bool) → Bool) (x : I → Bool) := err p f x - err p g x

def bit (b : Bool) : ℤ := if b then 1 else 0
def diff (f g : (I → Bool) → Bool) (x : I → Bool) := bit (f x) - bit (g x)

omit [Fintype I] [DecidableEq I] in
theorem identity (p f g : (I → Bool) → Bool) (x : I → Bool) :
    diff f g x = (1 - 2*bit (p x)) * signal p f g x := by
  unfold diff signal err bit
  cases p x <;> cases f x <;> cases g x <;> decide

omit [DecidableEq I] in
theorem adjacency (hp : Alternates p) (h : Extremal p f d) (x : I → Bool) :
    ∑ i, err p f (ParityFace.flip i x) = d * (1 - err p f x) := by
  by_cases hx : p x = f x
  · have hh (i : I) : err p f (ParityFace.flip i x) = if Safe f x i then 1 else 0 := by
      have he := hp i x
      rw [err,Safe,← hx]
      revert he
      cases p x <;> cases p (ParityFace.flip i x) <;> cases f (ParityFace.flip i x) <;> simp
    simp_rw [hh]
    have he := h.regular x hx
    simpa [free,err,hx] using congrArg (Nat.cast : ℕ → ℤ) he
  simp [err,hx,error_neighbor hp h.isolated hx]

omit [DecidableEq I] in
theorem error_eigen (hp : Alternates p) (hf : Extremal p f d) (hg : Extremal p g d) :
    Eigen (-(d : ℤ)) (signal p f g) := by
  intro z
  unfold signal
  rw [sum_sub_distrib,adjacency hp hf,adjacency hp hg]
  ring

omit [DecidableEq I] in
theorem value_eigen (hp : Alternates p) (hf : Extremal p f d) (hg : Extremal p g d) :
    Eigen (d : ℤ) (diff f g) := by
  intro z
  have he (i : I) : 1 - 2*bit (p (ParityFace.flip i z)) = -(1 - 2*bit (p z)) := by
    have hh := hp i z
    revert hh
    cases p (ParityFace.flip i z) <;> cases p z <;> decide
  simp_rw [identity p,he]
  rw [← mul_sum,error_eigen hp hf hg z]
  ring

omit [Fintype I] [DecidableEq I] in
theorem nonzero (p : (I → Bool) → Bool) (hx : f x ≠ g x) :
    signal p f g x ≠ 0 ∧ diff f g x ≠ 0 := by
  unfold signal err diff bit
  revert hx
  cases p x <;> cases f x <;> cases g x <;> decide

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
