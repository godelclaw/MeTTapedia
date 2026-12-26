import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankControls
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# The exponent of a marked subset

Each term chooses a subset and adds the power r at one site.
The exponent together with the site recovers the subset.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

def mass (e : Fin n → ℕ) : ℕ := ∑ i, e i

def Plain (e : Fin n → ℕ) : Prop := ∀ i, e i ≤ 1

def Fits (r : ℕ) (e : Fin n → ℕ) (j : Fin n) : Prop :=
  (e j = r ∨ e j = r+1) ∧ ∀ i, i ≠ j → e i ≤ 1

def High (r : ℕ) (e : Fin n → ℕ) : Prop := ∃ j, Fits r e j ∧ 1 < e j

noncomputable def mark (r : ℕ) (j : Fin n) (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  (∑ i ∈ S, Finsupp.single i 1) + Finsupp.single j r

theorem mark_apply (j i : Fin n) (S : Finset (Fin n)) :
    mark r j S i = (if i ∈ S then 1 else 0) + (if i = j then r else 0) := by
  simp [mark, Finsupp.single_apply, eq_comm]

theorem mass_mark (j : Fin n) (S : Finset (Fin n)) :
    mass (mark r j S) = S.card + r := by
  simp [mass, mark_apply, sum_add_distrib]

theorem fits_mark (j : Fin n) (S : Finset (Fin n)) : Fits r (mark r j S) j := by
  constructor
  · rw [mark_apply,ite_eq_left rfl]
    split <;> omega
  · intro i ne
    rw [mark_apply,ite_eq_right ne]
    split <;> omega

def recover (r : ℕ) (j : Fin n) (e : Fin n → ℕ) : Finset (Fin n) :=
  univ.filter fun i => (if i = j then r else 0) < e i

theorem recover_mark (j : Fin n) (S : Finset (Fin n)) :
    recover r j (mark r j S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [recover,mark_apply,hi]

theorem mark_recover {j : Fin n} {t : Fin n →₀ ℕ} (h : Fits r t j) :
    mark r j (recover r j t) = t := by
  ext i
  simp only [mark_apply, recover, mem_filter, mem_univ, true_and]
  by_cases e : i = j
  · subst i
    rw [ite_eq_left rfl]
    have := h.1
    split <;> omega
  · rw [ite_eq_right e]
    have := h.2 i e
    split <;> omega

theorem mark_eq_iff (j : Fin n) (S : Finset (Fin n)) (t : Fin n →₀ ℕ) :
    mark r j S = t ↔ Fits r t j ∧ S = recover r j t := by
  constructor
  · rintro rfl
    exact ⟨fits_mark _ _,(recover_mark _ _).symm⟩
  · rintro ⟨h,rfl⟩
    exact mark_recover h

theorem High.not_plain {e : Fin n → ℕ} (h : High r e) : ¬ Plain e := by
  obtain ⟨j,_,hj⟩ := h
  exact fun hp => hj.not_ge (hp j)

theorem Fits.bound {e : Fin n → ℕ} {j : Fin n} (h : Fits r e j) (i : Fin n) :
    e i ≤ r+1 := by
  by_cases he : i = j
  · subst i
    have := h.1
    omega
  · have := h.2 i he
    omega

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
