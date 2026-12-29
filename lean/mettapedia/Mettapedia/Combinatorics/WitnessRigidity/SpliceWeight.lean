import Mettapedia.Combinatorics.WitnessRigidity.SpliceMask

/-!
# A partition of input pools conserves local weights over every commutative semiring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

variable {I C : Type*} {X : I → Type*} {M : (∀ i, X i) → I → C}
variable {x y : ∀ i, X i} {p q : ∀ i, C → X i}

variable [Fintype I] [Fintype C] [∀ i, Fintype (X i)]
variable {R : Type*} [CommSemiring R] {w : ∀ i, C → X i → R}

def UnitMass (w : ∀ i, C → X i → R) := ∀ i c, ∑ u, w i c u = 1

def picked (M : (∀ i, X i) → I → C) (w : ∀ i, C → X i → R) (x : ∀ i, X i) :=
  ∏ i, w i (M x i) (x i)

def localWeight (w : ∀ i, C → X i → R) (i : I) (c : C) (u : X i) (d : C) (v : X i) :=
  if d = c ∧ v ≠ u then 0 else w i d v

omit [Fintype I] in
theorem UnitMass.local_sum (h : UnitMass w) (i : I) (c : C) (u : X i) :
    (∏ d, ∑ v, localWeight w i c u d v) = w i c u := by
  rw [prod_eq_single c]
  · rw [sum_eq_single u]
    · simp [localWeight]
    · intro v _ hv
      simp [localWeight,hv]
    · simp
  · intro d _ hd
    simp [localWeight,hd,h i d]
  · simp

def poolWeight (w : ∀ i, C → X i → R) (p : ∀ i, C → X i) :=
  ∏ i, ∏ c, w i c (p i c)

theorem UnitMass.total (h : UnitMass w) : ∑ p, poolWeight w p = 1 := by
  unfold poolWeight
  rw [← Fintype.prod_sum (fun (i : I) (u : C → X i) => ∏ c, w i c (u c))]
  exact prod_eq_one fun i _ => by rw [← Fintype.prod_sum];simp [h i]

theorem UnitMass.tile (h : UnitMass w) (M : (∀ i, X i) → I → C) (x : ∀ i, X i) :
    (∑ p, if FitsMask M x p then poolWeight w p else 0) = picked M w x := by
  have he (p : ∀ i, C → X i) : (if FitsMask M x p then poolWeight w p else 0) =
      ∏ i, ∏ c, localWeight w i (M x i) (x i) c (p i c) := by
    split
    · next hx =>
      apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro c _
      by_cases hh : c = M x i
      · subst c
        simp [localWeight,hx i]
      · simp [localWeight,hh]
    · next hx =>
      unfold FitsMask at hx
      push Not at hx
      obtain ⟨i,hi⟩ := hx
      symm
      exact prod_eq_zero (mem_univ i)
        (prod_eq_zero (mem_univ (M x i)) (by simp [localWeight,hi]))
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (i : I) (u : C → X i) =>
    ∏ c, localWeight w i (M x i) (x i) c (u c))]
  apply prod_congr rfl
  intro i _
  rw [← Fintype.prod_sum]
  exact h.local_sum _ _ _

theorem Resolves.conserve (h : Resolves M) (hw : UnitMass w) :
    ∑ x, picked M w x = 1 := by
  simp_rw [← hw.tile M]
  rw [sum_comm,← hw.total]
  apply sum_congr rfl
  intro p _
  obtain ⟨x,hx,hu⟩ := h p
  rw [sum_eq_single x]
  · simp [hx]
  · intro y _ hy
    exact ite_eq_right (fun hh => hy (hu y hh))
  · simp

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
