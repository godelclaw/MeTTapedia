import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTicks

/-!
# A family attaining every heterogeneous rank profile
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type*} {K : I → Type*} {h : ∀ i, K i → ℕ}

abbrev Letter (h : ∀ i, K i → ℕ) (i : I) := Σ c, Fin (h i c + 1)

def chain (h : ∀ i, K i → ℕ) (i : I) (y z : Letter h i) :=
  y.1 = z.1 → y.2.val ≤ z.2.val

def rank (h : ∀ i, K i → ℕ) (i : I) (y : Letter h i) := y.2.val

theorem chain_rise (h : ∀ i, K i → ℕ) (i : I) :
    Rise (chain h i) Sigma.fst (rank h i) := by
  rintro ⟨c,u⟩ ⟨d,v⟩ hr he hn
  change c = d at he
  subst d
  exact lt_of_le_of_ne (hr rfl) (fun hh => hn (by rw [show u = v from Fin.ext hh]))

def schedule (e : Tick h ↪ ℕ) (x : Σ k, Event h k) (i : I) : Letter h i :=
  ⟨x.1 i,⟨(past e (time e x.1 x.2) i (x.1 i)).card,
    Nat.lt_succ_of_le (by simpa using card_le_univ (past e (time e x.1 x.2) i (x.1 i)))⟩⟩

theorem schedule_mono (e : Tick h ↪ ℕ) {x z : Σ k, Event h k}
    (ht : time e x.1 x.2 ≤ time e z.1 z.2) :
    Product (chain h) (schedule e x) (schedule e z) := by
  intro i he
  change x.1 i = z.1 i at he
  change (past e _ _ (x.1 i)).card ≤ (past e _ _ (z.1 i)).card
  rw [he]
  exact card_le_card (past_mono e ht _ _)

theorem schedule_inj (e : Tick h ↪ ℕ) : Function.Injective (schedule e) := by
  rintro ⟨k,t⟩ ⟨l,u⟩ he
  have hh : k = l := funext (fun i => congrArg Sigma.fst (congrFun he i))
  subst l
  have hn (i) : (past e (time e k t) i (k i)).card = (past e (time e k u) i (k i)).card :=
    congrArg (rank h i) (congrFun he i)
  have ht : time e k t = time e k u := by
    rcases lt_trichotomy (time e k t) (time e k u) with htu|htu|htu
    · obtain ⟨i,hi⟩ := increase e k u htu
      exact ((hn i).not_lt hi).elim
    · exact htu
    obtain ⟨i,hi⟩ := increase e k t htu
    exact ((hn i).symm.not_lt hi).elim
  rw [time_injective e k ht]

theorem many (e : Tick h ↪ ℕ) {C : Type*} {f : (∀ i, Letter h i) → C}
    (hf : Proper (Product (chain h)) f) : Function.Injective (f ∘ schedule e) := by
  intro x z he
  apply schedule_inj e
  rcases le_total (time e x.1 x.2) (time e z.1 z.2) with ht|ht
  · exact hf _ _ (schedule_mono e ht) he
  exact (hf _ _ (schedule_mono e ht) he.symm).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
