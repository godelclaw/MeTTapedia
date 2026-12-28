import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceMoments
import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceReduce

/-!
# Only repetitions on small supports need to be measured
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

variable {w : Finset V → R}

def layer (w : Finset V → R) (f : MvPolynomial V R) :=
  ∑ t, w t • BooleanSlice.reduce t f

def Covers (F : Visible V) (k : ℕ) (f : MvPolynomial V R) :=
  ∀ d ∈ f.support, d.support.card ≤ k → F (repeats d)

theorem exact_term (hw : Balanced F w) (hf : Lower F) (d : V →₀ ℕ) (a : R) (hd : F (repeats d)) :
    layer w (monomial d a) = term univ d a := by
  rw [layer,locality _ _ univ,univ_inter]
  rw [← restrict_sum hw hf hd (fun t => term t d a)]
  apply sum_congr rfl
  intro t _
  rw [reduce_term,locality d a t]

theorem layer_term (hw : Balanced F w) (hf : Lower F) (d : V →₀ ℕ) (a : R)
    (hd : d.support.card ≤ k → F (repeats d)) :
    homogeneousComponent k (layer w (monomial d a)) = homogeneousComponent k (term univ d a) := by
  by_cases hh : d.support.card ≤ k
  · rw [exact_term hw hf d a (hd hh)]
  have he := lt_of_not_ge hh
  rw [above d a _ he,layer,map_sum]
  apply sum_eq_zero
  intro t _
  rw [map_smul,reduce_term,above d a _ he,smul_zero]

theorem layer_sum (w : Finset V → R) (f : MvPolynomial V R) :
    layer w f = ∑ d ∈ f.support, layer w (monomial d (coeff d f)) := by
  unfold layer
  rw [sum_comm (s := f.support)]
  apply sum_congr rfl
  intro t _
  rw [← Finset.smul_sum,← map_sum,← as_sum f]

theorem layer_slice (hw : Balanced F w) (hf : Lower F) (h : Covers F k f) :
    homogeneousComponent k (layer w f) =
      ∑ d ∈ f.support, homogeneousComponent k (term univ d (coeff d f)) := by
  rw [layer_sum,map_sum]
  exact sum_congr rfl (fun d hd => layer_term hw hf d _ (h d hd))

def work (w : Finset V → R) : ℕ :=
  ∑ t ∈ univ with w t ≠ 0, 2^t.card

def bill (F : Visible V) : ℕ :=
  ∑ t ∈ univ with coefficient F t ≠ 0, 2^t.card

theorem Cost.layer (h : Cost f n) (w : Finset V → R) :
    Cost (BooleanSlice.layer w f) (work w * (n+9) + 1) := by
  let s := univ.filter (fun t => w t ≠ 0)
  have he : BooleanSlice.layer w f = ∑ t ∈ s, w t • BooleanSlice.reduce t f := by
    symm
    apply sum_subset (subset_univ _)
    intro t ht hn
    have hz : w t = 0 := by simpa [s] using hn
    simp [hz]
  let b (t : Finset V) := 2^t.card*(n+9)
  have hh (t : Finset V) : Cost (w t • BooleanSlice.reduce t f) (b t - 1) := by
    have h₁ := (Gate.const (V := V) (S := ∅) (w t : R)).make
    have h₂ := h.reduce t
    have hw : 9 ≤ b t := le_trans (by omega : 9 ≤ n+9)
      (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
    rw [smul_eq_C_mul]
    exact (h₁.mul h₂).more (by unfold b at *; omega)
  rw [he]
  refine Make.more (sum_cost s _ (fun t => b t - 1) (fun i _ => hh i)) ?_
  unfold work
  rw [sum_mul]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro t _
  have hw : 9 ≤ b t := le_trans (by omega : 9 ≤ n+9)
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  change b t - 1 + 1 ≤ b t
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
