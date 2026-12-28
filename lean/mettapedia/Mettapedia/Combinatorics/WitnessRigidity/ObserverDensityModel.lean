import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverColor

/-!
# Forgetting a request in a weighted family of decisions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

def Avoid (r : E → A → I) (w : E → ℝ) :=
  ∀ e, w e ≠ 0 → ∀ i, ∃ a, r e a ≠ i

def fine (r : E → A → I) (w : E → ℝ) (i : I) (x : E × I) (a : A) :=
  if x.2 = i then if r x.1 a = i then -w x.1 else 0 else 0

def merged (r : E → A → I) (w : E → ℝ) (i : I) (e : E) (a : A) :=
  if r e a = i then -w e else 0

def cut (s : Finset I) (p : I → ℝ) (i : I) := if i ∈ s then p i else 0

def low (r : E → A → I) (e : E) (p : I → ℝ) :=
  univ.inf' univ_nonempty fun a => p (r e a)

def damage (r : E → A → I) (w : E → ℝ) (p : I → ℝ) :=
  ∑ e, w e * low r e p

def inside (r : E → A → I) (w : E → ℝ) (s : Finset I) :=
  ∑ e, if ∀ a, r e a ∈ s then w e else 0

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}

omit [Fintype A] [Nonempty A] in
theorem forget (r : E → A → I) (w : E → ℝ) :
    coarse (fine r w) (observe Prod.fst) = merged r w := by
  funext i e a
  rw [coarse,Fintype.sum_prod_type,sum_eq_single e]
  · simp [fine,observe,merged]
  · intro j _ hj
    simp [observe,hj]
  simp

omit [Fintype I] [Fintype E] in
theorem low_le (r : E → A → I) (e : E) (p : I → ℝ) (a : A) :
    low r e p ≤ p (r e a) := inf'_le _ (mem_univ a)

omit [Fintype I] [Fintype E] in
theorem attained_low (r : E → A → I) (e : E) (p : I → ℝ) :
    ∃ a, low r e p = p (r e a) := by
  obtain ⟨a,_,h⟩ := exists_mem_eq_inf' univ_nonempty (fun a => p (r e a))
  exact ⟨a,h⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
