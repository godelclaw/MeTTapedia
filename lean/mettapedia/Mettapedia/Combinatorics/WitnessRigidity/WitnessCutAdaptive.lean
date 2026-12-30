import Mettapedia.Combinatorics.WitnessRigidity.EluderObserve
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutContrast

/-!
# Adaptive access to the witness predicate under a conflict promise
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows FiniteCoupling RereadGap
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {r t s n : ℕ}

variable {p q : Panel I Y} {y : Finset I → Bits I} {w : Bits Y}

variable {C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {paint : I × I → C} {R : Bits I → Bits Y → Prop}
variable {F : K → Finset (Bits Y)} {d : Bits Y} {yes : K → Prop} {k : K}


variable {S T : Finset (Bits Y)} {l h m : ℕ} {A : Bits I → Prop}

variable {D : ℕ} {u : QueryTree (Bits Y) Bool Bool D}

open Eluder

/-- Only responses to witness queries may depend on the input. All
computation determining the next query from those answers is free. -/
theorem adaptive_mass (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅) (hl : expense*n < Fintype.card I)
    (hu : ∀ z, u.run (answers R z) = true → Allowed G z)
    (hv : ∀ x, Legal G x → A x → u.run (answers R x) = true)
    (hc : ∀ x, Legal G x → A x → Eluder.cost (Legal G) (Allowed G) R
      (cuts a s) (u.trace (answers R x)) ≤ l) :
    2^n * (seeds G side A).card ≤
      2^(sharedBits a s r + l) * Fintype.card (Word I) := by
  obtain ⟨B,hb,he⟩ := certificates u hu (P := Legal G) (V := fun x => Legal G x ∧ A x)
    (fun _ hx => hx.1) (fun x hx => hv x hx.1 hx.2) (fun x hx => hc x hx.1 hx.2)
  let T (y : (Bits Y → Bool)) := Contrast.core (Legal G) (Allowed G) R (u.trace y)
  let E (y : ↥B) := Sufficient R (Allowed G) (T y.val)
  refine density (F := fun y : ↥B => T y.val) hg hs ht hn hl E (fun _ => 1)
    (fun _ _ _ h => h) Nat.one_pos ?_ ?_
  · simp only [one_mul]
    rw [sum_coe_sort _ (fun y => 2^(cuts a s * (T y).card))]
    exact he
  · intro x hx ha
    obtain ⟨y,hy,hh⟩ := hb x ⟨hx,ha⟩
    have hh : E ⟨y,hy⟩ x := hh
    exact le_trans (by rw [ite_eq_left hh]) (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_univ ⟨y,hy⟩))

theorem adaptive_rank (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅) (hl : expense*n < Fintype.card I)
    (hu : ∀ z, u.run (answers R z) = true → Allowed G z) :
    2^n * (seeds G side (fun x => u.run (answers R x) = true ∧
        Eluder.rank (differences (Legal G) (Allowed G) R) (u.trace (answers R x)) ≤ m)).card ≤
      2^(sharedBits a s r + (cuts a s * m + (m-1))) * Fintype.card (Word I) :=
  adaptive_mass hg hs ht hn hl hu (fun _ _ hx => hx.1)
    (fun _ _ hx => Eluder.cost_bound hx.2)

theorem adaptive_budget (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (hu : ∀ z, u.run (answers R z) = true → Allowed G z)
    (hv : ∀ x, Legal G x → u.run (answers R x) = true)
    (hc : ∀ x, Legal G x → Eluder.cost (Legal G) (Allowed G) R
      (cuts a s) (u.trace (answers R x)) ≤ l) :
    Fintype.card I ≤ expense * (sharedBits a s r + l) := by
  obtain ⟨B,hb,he⟩ := certificates u hu (P := Legal G) (fun _ hx => hx) hv hc
  let T (y : (Bits Y → Bool)) := Contrast.core (Legal G) (Allowed G) R (u.trace y)
  apply sufficient_cost (F := fun y : ↥B => T y.val) hg hs ht hn
  · intro x hx
    obtain ⟨y,hy,hh⟩ := hb _ hx
    exact ⟨⟨y,hy⟩,hh⟩
  rw [sum_coe_sort _ (fun y => 2^(cuts a s * (T y).card))]
  exact he

theorem adaptive_lower (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (hu : ∀ z, u.run (answers R z) = true → Allowed G z)
    (hv : ∀ x, Legal G x → u.run (answers R x) = true)
    (hc : ∀ x, Legal G x →
      Eluder.rank (differences (Legal G) (Allowed G) R) (u.trace (answers R x)) ≤ m) :
    Fintype.card I ≤ expense * (sharedBits a s r + (cuts a s * m + (m-1))) :=
  adaptive_budget hg hs ht hn hu hv (fun x hx => Eluder.cost_bound (hc x hx))

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
