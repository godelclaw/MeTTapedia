import Mettapedia.Combinatorics.WitnessRigidity.QuarticAdjacency

/-!
# Compressing four equality tests into three ratio tests

At label i a row equates entries i and i+1. If a label lacks
an exclusive row it can be deleted. Otherwise choose one such
row at each label. A ratio common to two adjacent chosen rows
can replace both labels at once. The replacement relies on a
uniqueness condition only outside the opposite label.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent.Cycle
variable {Γ R : Type*} [AddCommGroup Γ]

structure Test (Γ : Type*) where
  left : Fin 4
  right : Fin 4
  apart : left ≠ right
  value : Γ

def Test.holds (t : Test Γ) (u : Fin 4 → Γ) := ratio u t.left t.right = t.value

def same (i : Fin 4) : Test Γ := ⟨i, i+1, (by fin_cases i <;> decide), 0⟩

def Tie (u : Fin 4 → Γ) (i : Fin 4) := u i = u (i+1)

def Only (u : Fin 4 → Γ) (i : Fin 4) :=
  Tie u i ∧ ¬ Tie u (i+1) ∧ ¬ Tie u (i+2) ∧ ¬ Tie u (i+3)

theorem same_iff (u : Fin 4 → Γ) (i : Fin 4) : (same i).holds u ↔ Tie u i :=
  sub_eq_zero

def Three (w : R → Fin 4 → Γ) :=
  ∃ t : Fin 3 → Test Γ, ∀ r, ∃ i, (t i).holds (w r)

theorem of_three {w : R → Fin 4 → Γ} (a b c : Test Γ)
    (h : ∀ r, a.holds (w r) ∨ b.holds (w r) ∨ c.holds (w r)) : Three w := by
  refine ⟨![a,b,c],fun r => ?_⟩
  rcases h r with ha | hb | hc
  · exact ⟨0,ha⟩
  · exact ⟨1,hb⟩
  · exact ⟨2,hc⟩

theorem around (i k : Fin 4) : k = i ∨ k = i+1 ∨ k = i+2 ∨ k = i+3 := by
  revert i k
  decide

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ]

structure Conditions (w : R → Fin 4 → Γ) : Prop where
  cover : ∀ r, ∃ i, Tie (w r) i
  strict : ∀ r i, Only (w r) i → Strict (w r) i
  unique : ∀ r s i, Tie (w r) i → ¬ Tie (w r) (i+2) →
    Tie (w s) i → ¬ Tie (w s) (i+2) → ∀ j k, ratio (w r) j k = ratio (w s) j k
  singular : ∀ f : Fin 4 → R, (matrix (fun i j => w (f i) j - w (f i) i)).det = 0

namespace Conditions
variable {w : R → Fin 4 → Γ} (h : Conditions w)
include h

omit [IsOrderedAddMonoid Γ] in
theorem missing (i : Fin 4) (no : ¬ ∃ r, Only (w r) i) : Three w := by
  refine of_three (same (i+1)) (same (i+2)) (same (i+3)) fun r => ?_
  simp only [same_iff]
  obtain ⟨k,hit⟩ := h.cover r
  rcases around i k with rfl | rfl | rfl | rfl
  · by_contra! e
    exact no ⟨r,hit,e.1,e.2.1,e.2.2⟩
  · exact .inl hit
  · exact .inr (.inl hit)
  · exact .inr (.inr hit)

omit [IsOrderedAddMonoid Γ] in
theorem merge (f : Fin 4 → R) (single : ∀ i, Only (w (f i)) i)
    (i j k : Fin 4) (ne : j ≠ k)
    (eq : ratio (w (f i)) j k = ratio (w (f (i+1))) j k) : Three w := by
  refine of_three (same (i+2)) (same (i+3))
    ⟨j,k,ne,ratio (w (f i)) j k⟩ fun r => ?_
  simp only [same_iff]
  by_cases u : Tie (w r) (i+2)
  · exact .inl u
  by_cases v : Tie (w r) (i+3)
  · exact .inr (.inl v)
  right
  right
  obtain ⟨t,hit⟩ := h.cover r
  rcases around i t with rfl | rfl | rfl | rfl
  · exact h.unique r _ _ hit u (single _).1 (single _).2.2.1 j k
  · have nv : ¬ Tie (w r) (i+1+2) := by simpa [add_assoc] using v
    exact (h.unique r _ _ hit nv (single _).1 (single _).2.2.1 j k).trans eq.symm
  · exact (u hit).elim
  · exact (v hit).elim

theorem three : Three w := by
  by_cases all : ∀ i, ∃ r, Only (w r) i
  · choose f single using all
    obtain ⟨i,j,k,ne,eq⟩ := adjacent (u := fun i => w (f i))
      (fun i => h.strict _ _ (single i)) (h.singular f)
    exact h.merge f single i j k ne eq
  · obtain ⟨i,hi⟩ := not_forall.mp all
    exact h.missing i hi

end Conditions
end Mettapedia.Combinatorics.WitnessRigidity.Laurent.Cycle
