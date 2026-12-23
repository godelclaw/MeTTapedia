import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparing records of a linear evolution to a hidden Markov chain

A measurement with finitely many outcomes is a family of linear maps on
a space of signed states. A scalar functional reads the final mass. Control
the effect of each outcome on a finite list of proposed states, with errors
measured by a common function contracting after summation over outcomes.
This controls expectations of arbitrary bounded tests of the complete
record, even when the proposed states themselves have no positivity.
-/

noncomputable section
set_option autoImplicit false

namespace Mettapedia.ProbabilityTheory.TransferRecords

variable {E A S : Type*} [AddCommGroup E] [Module ℝ E] [Fintype A] [Fintype S]
    (T : A → E →ₗ[ℝ] E) (φ : E →ₗ[ℝ] ℝ) (P : S → A → S → ℝ)

/-- Test of a record from the linear evolution. -/
def read : (n : ℕ) → ((Fin n → A) → ℝ) → (E →ₗ[ℝ] ℝ)
  | 0, f => f Fin.elim0 • φ
  | n+1, f => ∑ a, (read n (fun u => f (Fin.cons a u))).comp (T a)

/-- Test of a record starting at a specified hidden state, with joint
transition and observation weights P. -/
def hidden : (n : ℕ) → ((Fin n → A) → ℝ) → S → ℝ
  | 0, f, _ => f Fin.elim0
  | n+1, f, i => ∑ a, ∑ j, P i a j * hidden n (fun u => f (Fin.cons a u)) j

variable (p : E → ℝ) (v : S → E)
    (hφ : ∀ x, |φ x| ≤ p x) (hT : ∀ x, (∑ a, p (T a x)) ≤ p x)

include hφ hT in
theorem abs_read (n : ℕ) (f : (Fin n → A) → ℝ) (hf : ∀ u, |f u| ≤ 1) (x : E) :
    |read T φ n f x| ≤ p x := by
  induction n generalizing x with
  | zero =>
    rw [read, LinearMap.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hφ x)
  | succ n ih =>
    rw [read, LinearMap.sum_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (hT x)
    exact Finset.sum_le_sum fun a _ => ih _ (fun u => hf (Fin.cons a u)) _

variable (hp : ∀ i a j, 0 ≤ P i a j) (hm : ∀ i, ∑ a, ∑ j, P i a j = 1)
    (hv : ∀ i, φ (v i) = 1) {ε : ℝ}
    (hε : ∀ i, ∑ a, p (T a (v i) - ∑ j, P i a j • v j) ≤ ε)

include hφ hT hp hm hv hε in
/-- Uniform error over the entire record at a pure starting label. -/
theorem error (n : ℕ) (f : (Fin n → A) → ℝ) (hf : ∀ u, |f u| ≤ 1) (i : S) :
    |read T φ n f (v i) - hidden P n f i| ≤ n * ε := by
  induction n generalizing i with
  | zero => simp [read, hidden, hv]
  | succ n ih =>
    rw [read, LinearMap.sum_apply, hidden, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have step (a : A) :
        |(read T φ n (fun u => f (Fin.cons a u))).comp (T a) (v i) -
          ∑ j, P i a j * hidden P n (fun u => f (Fin.cons a u)) j| ≤
          p (T a (v i) - ∑ j, P i a j • v j) + (∑ j, P i a j) * (n * ε) := by
      let F := fun u : Fin n → A => f (Fin.cons a u)
      let L := read T φ n F
      have hb (u) : |F u| ≤ 1 := hf _
      have h := abs_read T φ p hφ hT n F hb (T a (v i) - ∑ j, P i a j • v j)
      change |L _| ≤ _ at h
      rw [map_sub, map_sum] at h
      simp only [map_smul, smul_eq_mul] at h
      refine (abs_sub_le _ (∑ j, P i a j * L (v j)) _).trans (add_le_add h ?_)
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp i a j)]
      exact mul_le_mul_of_nonneg_left (ih F hb j) (hp i a j)
    refine (Finset.sum_le_sum (fun a _ => step a)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hm, one_mul, Nat.cast_succ, add_mul, one_mul,
      add_comm (↑n * ε)]
    exact add_le_add_left (hε i) _

include hφ hT hp hm hv hε in
/-- Uniform error with an initial distribution over hidden labels. -/
theorem mixture (n : ℕ) (f : (Fin n → A) → ℝ) (hf : ∀ u, |f u| ≤ 1) (q : S → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∑ i, q i = 1) :
    |read T φ n f (∑ i, q i • v i) - ∑ i, q i * hidden P n f i| ≤ n * ε := by
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, q i * (n * ε) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hq i)]
      exact mul_le_mul_of_nonneg_left (error T φ P p v hφ hT hp hm hv hε n f hf i) (hq i)
    _ = _ := by rw [← Finset.sum_mul, hq', one_mul]

section Ordered
variable [Lattice E]

/-- With monotone transfers and a conserved positive functional, the
absolute mass is a suitable choice of control. -/
theorem absolute_mass (hpos : Monotone φ) (hmon : ∀ a, Monotone (T a))
    (hfix : ∀ x, ∑ a, φ (T a x) = φ x) :
    (∀ x, |φ x| ≤ φ |x|) ∧ (∀ x, ∑ a, φ |T a x| ≤ φ |x|) := by
  constructor
  · intro x
    exact abs_le'.mpr ⟨hpos (le_abs_self x), by simpa using hpos (neg_le_abs x)⟩
  · intro x
    refine le_trans (b := ∑ a, φ (T a |x|)) ?_ (hfix _).le
    apply Finset.sum_le_sum
    intro a _
    exact hpos (abs_le'.mpr ⟨hmon a (le_abs_self x), by simpa using hmon a (neg_le_abs x)⟩)

end Ordered
end Mettapedia.ProbabilityTheory.TransferRecords

namespace Mettapedia.ProbabilityTheory.TransferRecords.Binary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetric binary channel with correlation a. -/
def channel (a : ℝ) (i j : Bool) : ℝ :=
  if i = j then (1+a)/2 else (1-a)/2

/-- Emit with correlation b from the current state and move with correlation r. -/
def model (b r : ℝ) (i σ j : Bool) := channel b i σ * channel r i j

private theorem nonneg {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (i j : Bool) :
    0 ≤ channel a i j := by
  unfold channel
  split <;> linarith [ha.1,ha.2]

private theorem mass (b r : ℝ) (i : Bool) : ∑ σ, ∑ j, model b r i σ j = 1 := by
  cases i <;> simp [model, channel] <;> ring

def spin (i : Bool) : ℝ := if i then 1 else -1

/-- The state vectors may be signed. -/
def state (g u : E) (i : Bool) : E := g + spin i • u

private theorem correction (g u : E) (i σ : Bool) (b r c : ℝ) :
    ((1 + spin σ * spin i * b)/2) • g +
      ((spin i * r + spin σ * b * c)/2) • u -
      ∑ j, model b r i σ j • state g u j =
      (spin σ * b * (c-r)/2) • u := by
  cases i <;> cases σ <;> simp [state, model, spin, channel] <;> module

/-- Compare the entire observation record under an invariant starting
vector to observations from the symmetric two-state chain. The projected
coefficients can use different propagation times for the measured and
unmeasured parts. η bounds the norm of the component left over per outcome. -/
theorem signed_records (T : Bool → E →ₗ[ℝ] E) (φ : E →ₗ[ℝ] ℝ)
    (p : E → ℝ) (hφ : ∀ x, |φ x| ≤ p x) (hT : ∀ x, ∑ a, p (T a x) ≤ p x)
    (hbound : ∀ x, p x ≤ ‖x‖)
    (g u : E) (hg : φ g = 1) (hu : φ u = 0) (hn : ‖u‖ = 1)
    {b r c η : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i σ, ‖T σ (state g u i) -
      (((1 + spin σ * spin i * b)/2) • g +
        ((spin i * r + spin σ * b * c)/2) • u)‖ ≤ η)
    (n : ℕ) (f : (Fin n → Bool) → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    |read T φ n f g - ∑ i, (1/2:ℝ) * hidden (model b r) n f i| ≤
      n * (2 * η + |c-r|) := by
  have step (i σ) :
      p (T σ (state g u i) - ∑ j, model b r i σ j • state g u j) ≤ η + |c-r|/2 := by
    refine (hbound _).trans ((norm_sub_le_norm_sub_add_norm_sub _
      (((1 + spin σ * spin i * b)/2) • g +
        ((spin i * r + spin σ * b * c)/2) • u) _).trans (add_le_add (he i σ) ?_))
    rw [correction, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos
      (show (0:ℝ) < 2 by norm_num), abs_mul, abs_mul,
      show |spin σ| = 1 by cases σ <;> simp [spin], one_mul, abs_of_nonneg hb.1]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) hb.2) (by norm_num)
  have he' (i : Bool) :
      ∑ σ, p (T σ (state g u i) - ∑ j, model b r i σ j • state g u j) ≤
        2 * η + |c-r| := by
    rw [Fintype.sum_bool]
    linarith only [step i true, step i false]
  have hi : (∑ i, (1/2 : ℝ) • state g u i) = g := by
    simp [state, spin]
    module
  have ht := mixture T φ (model b r) p (state g u) hφ hT
    (fun i σ j => mul_nonneg (nonneg hb i σ) (nonneg hr i j)) (mass b r)
    (by intro i; simp [state, hg, hu]) he' n f hf (fun _ => 1/2)
    (by intro; norm_num) (by norm_num [Fintype.sum_bool])
  rw [hi] at ht
  exact ht

end Mettapedia.ProbabilityTheory.TransferRecords.Binary
