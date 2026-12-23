import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalExperiment

/-!
# Two different read thresholds for the same two extremizers
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {v : (I → Bool) → ℤ} {l : ℤ} {s : Finset I} {x : I → Bool}
variable {p f g : (I → Bool) → Bool} {d : ℕ}
variable {A : Type*} {k : ℕ}

def FirstAt (R S : (I → Bool) → A) (k : ℕ) :=
  (∀ j, j < k → Same j R S) ∧ ¬ Same k R S

theorem bool_first (hv : Eigen l (diff f g)) (hne : f ≠ g) :
    ∃ k : ℕ, l + 2*k = Fintype.card I ∧ FirstAt f g k := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ g x := by by_contra! h; exact hne (funext h)
  have hi : Function.Injective bit := by
    intro a b
    cases a <;> cases b <;> decide
  obtain ⟨s,hs,hh⟩ := detect bit hx hi hv
  exact ⟨s.card,hs,fun j hj => same_bool hv (by omega),hh⟩

def off (p f : (I → Bool) → Bool) (x : I → Bool) := decide (p x ≠ f x)

omit [Fintype I] [DecidableEq I] in
theorem off_diff (p f g : (I → Bool) → Bool) : diff (off p f) (off p g) = signal p f g := by
  funext x
  unfold diff off bit signal err
  cases p x <;> cases f x <;> cases g x <;> decide

theorem both (hp : Alternates p) (hf : Extremal p f d) (hg : Extremal p g d) (hne : f ≠ g) :
    ∃ k : ℕ, 2*k + d = Fintype.card I ∧ FirstAt f g k ∧ FirstAt (off p f) (off p g) (k+d) := by
  obtain ⟨k,hk,hv⟩ := bool_first (value_eigen hp hf hg) hne
  have hn : off p f ≠ off p g := by
    intro he
    apply hne
    funext x
    have hh := congrFun he x
    unfold off at hh
    revert hh
    cases p x <;> cases f x <;> cases g x <;> decide
  have hh : Eigen (-(d : ℤ)) (diff (off p f) (off p g)) := by
    rw [off_diff]
    exact error_eigen hp hf hg
  obtain ⟨j,hj,hc⟩ := bool_first hh hn
  have he : j = k+d := by omega
  exact ⟨k,by omega,hv,he ▸ hc⟩

omit [Fintype I] [DecidableEq I] in
theorem value_by_error (p f : (I → Bool) → Bool) (x : I → Bool) :
    f x = if off p f x then !(p x) else p x := by
  unfold off
  cases p x <;> cases f x <;> decide

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
