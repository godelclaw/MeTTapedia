import Mettapedia.Combinatorics.WitnessRigidity.ShortHingeFour
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

/-!
# Integer local laws and their realization as rational distributions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
open Finset SimpleGraph
open scoped Classical

variable {V A : Type*} [DecidableEq V] [Fintype A]
variable {s t : Finset V} {k N : ℕ} {a b : V → A}

noncomputable section

abbrev Counts (V A : Type*) := Finset V → (V → A) → ℕ
abbrev Weights (V A : Type*) := Finset V → (V → A) → ℚ

def Agrees (s : Finset V) (a b : V → A) := ∀ i ∈ s, a i = b i

/-- Only one-point deletions need certificates. A count is the mass of
one colouring on the marked vertices, independent of all other entries. -/
structure Rows (p : Counts V A) (N k : ℕ) : Prop where
  positive : 0 < N
  base : ∀ a, p ∅ a = N
  local_eq : ∀ s, s.card ≤ k → ∀ a b, Agrees s a b → p s a = p s b
  extension : ∀ s, s.card < k → ∀ i ∉ s, ∀ a,
    ∑ c : A, p (insert i s) (Function.update a i c) = p s a

variable [Fintype V] {p : Counts V A} {μ : Weights V A} {i : V}

def marginal (w : (V → A) → ℚ) (s : Finset V) (a : V → A) :=
  ∑ b ∈ univ with Agrees s b a, w b

structure Laws (μ : Weights V A) (k : ℕ) : Prop where
  nn : ∀ s a, 0 ≤ μ s a
  total : ∀ s, s.card ≤ k → ∑ a, μ s a = 1
  restrict : ∀ s t, s ⊆ t → t.card ≤ k → ∀ a,
    marginal (μ s) s a = marginal (μ t) s a

/-- A fixed filler suffices. There is no assumption of uniformity
of the distribution outside the marked set. -/
def pad (d : A) (s : Finset V) (a : V → A) : V → A := fun i => if i ∈ s then a i else d

def realize (p : Counts V A) (N : ℕ) (d : A) : Weights V A :=
  fun s a => if ∀ i ∉ s, a i = d then (p s a : ℚ) / N else 0

omit [Fintype A] in
theorem nonneg (d : A) (s : Finset V) (a : V → A) : 0 ≤ realize p N d s a := by
  unfold realize
  split
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

omit [Fintype A] in
theorem supported {d : A} (h : 0 < realize p N d s a) : 0 < p s a := by
  by_contra! hh
  have he := Nat.eq_zero_of_le_zero hh
  simp [realize,he] at h

theorem Rows.self (hp : Rows p N k) (d : A) (hs : s.card ≤ k) (a : V → A) :
    marginal (realize p N d s) s a = (p s a : ℚ) / N := by
  have hg : Agrees s (pad d s a) a := by
    intro i hi
    simp [pad,hi]
  unfold marginal
  rw [sum_eq_single (pad d s a)]
  · have hh : ∀ i ∉ s, pad d s a i = d := fun i hi => by simp [pad,hi]
    rw [realize,ite_eq_left hh,hp.local_eq s hs _ _ hg]
  · intro b hb hne
    obtain ⟨_,hb⟩ := mem_filter.mp hb
    unfold realize
    split
    · next he =>
      exfalso
      apply hne
      funext i
      by_cases hi : i ∈ s
      · exact (hb i hi).trans (hg i hi).symm
      · simp [pad,hi,he i hi]
    · rfl
  · simp [hg]

end

end Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
