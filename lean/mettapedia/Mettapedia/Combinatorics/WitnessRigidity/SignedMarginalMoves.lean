import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalBalance

/-!
# A circulation inequality for lists of moves
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

variable {k N : ℕ} {r : Counts V A} {z : (V → A) → ℤ}
variable {G : SimpleGraph V} {Ω : Type*} {D : System Ω A} {m : Ω → ℕ}
variable {read : Finset V → (V → A) → Ω}

variable {I U : Type*} [Fintype I] [DecidableEq I]

def hits (index : U → I) (check : U → (V → A) → Prop)
    (u : U) (i : I) (a : V → A) : Prop := index u = i ∧ check u a

def gain (index : U → I) (check : U → (V → A) → Prop)
    (l : List (U × U)) (i : I) (a : V → A) : ℤ :=
  ((l.filter (fun e => decide (hits index check e.1 i a))).length : ℤ) -
    (l.filter (fun e => decide (hits index check e.2 i a))).length

omit [Fintype V] [DecidableEq V] [Fintype A] [Fintype I] [DecidableEq I] in
theorem gain_cons (index : U → I) (check : U → (V → A) → Prop)
    (l : List (U × U)) (e : U × U) (i : I) (a : V → A) :
    gain index check (e :: l) i a = gain index check l i a +
      ((if hits index check e.1 i a then 1 else 0) -
        (if hits index check e.2 i a then 1 else 0)) := by
  by_cases h : hits index check e.1 i a <;> by_cases q : hits index check e.2 i a <;>
    simp [gain,h,q] <;> omega

omit [Fintype V] [DecidableEq V] [Fintype A] [Fintype I] [DecidableEq I] in
theorem gain_local (index : U → I) (check : U → (V → A) → Prop) (s : I → Finset V)
    (hl : ∀ u a b, Agrees (s (index u)) a b → (check u a ↔ check u b))
    (l : List (U × U)) (i : I) : Local (s i) (gain index check l i) := by
  intro a b hab
  have he (u : U) : hits index check u i a ↔ hits index check u i b := by
    by_cases h : index u = i
    · simp [hits,h,hl u a b (by rwa [h])]
    · simp [hits,h]
  simp only [gain,he]

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem gain_cancel (index : U → I) (check : U → (V → A) → Prop) (l : List (U × U))
    (he : ∀ e ∈ l, ∀ a, check e.1 a ↔ check e.2 a) (a : V → A) :
    ∑ i, gain index check l i a = 0 := by
  have hr (u : U) : (∑ i, if hits index check u i a then (1 : ℤ) else 0) =
      if check u a then 1 else 0 := by
    by_cases h : check u a <;> simp [hits,h]
  induction l with
  | nil => simp [gain]
  | cons e l ih =>
    simp only [gain_cons,sum_add_distrib,sum_sub_distrib,hr,he e (by simp)]
    simpa using ih (fun x hx => he x (by simp [hx]))

theorem Legal.moves [Nonempty I] (hz : Legal G k z)
    (s : I → Finset V) (size : ∀ i, (s i).card ≤ k)
    (index : U → I) (check : U → (V → A) → Prop)
    (hl : ∀ u a b, Agrees (s (index u)) a b → (check u a ↔ check u b))
    (l : List (U × U)) (he : ∀ e ∈ l, ∀ a, check e.1 a ↔ check e.2 a) :
    ¬ ∀ i a, Proper G (s i) a → 0 < gain index check l i a :=
  hz.no_strict_gain s size _ (gain_local index check s hl l) (gain_cancel index check l he)

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
