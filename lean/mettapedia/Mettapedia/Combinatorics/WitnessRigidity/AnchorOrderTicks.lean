import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderHeight

/-!
# Synchronizing all rank increments across different color profiles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type*} {K : I → Type*} {h : ∀ i, K i → ℕ}

abbrev Tick (h : ∀ i, K i → ℕ) := Σ i, Σ c, Fin (h i c)

abbrev Event (h : ∀ i, K i → ℕ) (k : ∀ i, K i) := Option (Σ i, Fin (h i (k i)))

def time (e : Tick h ↪ ℕ) (k : ∀ i, K i) : Event h k → ℕ
  | none => 0
  | some ⟨i,u⟩ => e ⟨i,k i,u⟩ + 1

theorem time_injective (e : Tick h ↪ ℕ) (k : ∀ i, K i) : Function.Injective (time e k) := by
  rintro (_|⟨i,u⟩) (_|⟨j,v⟩) he <;> simp only [time] at he
  · rfl
  · omega
  · omega
  have hh := e.injective (Nat.succ.inj he)
  have he' : i = j := congrArg Sigma.fst hh
  subst j
  simp at hh
  rw [hh]

def past (e : Tick h ↪ ℕ) (t : ℕ) (i : I) (c : K i) :=
  univ.filter (fun u : Fin (h i c) => e ⟨i,c,u⟩ < t)

theorem past_mono (e : Tick h ↪ ℕ) {t v : ℕ} (ht : t ≤ v) (i : I) (c : K i) :
    past e t i c ⊆ past e v i c := fun _ hu =>
  mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hu).2 ht⟩

theorem increase (e : Tick h ↪ ℕ) (k : ∀ i, K i) {t : ℕ} (v : Event h k)
    (ht : t < time e k v) :
    ∃ i, (past e t i (k i)).card < (past e (time e k v) i (k i)).card := by
  rcases v with _|⟨i,u⟩
  · exact (Nat.not_lt_zero t ht).elim
  refine ⟨i,card_lt_card ⟨past_mono e ht.le i _,?_⟩⟩
  intro hn
  have hu : u ∈ past e (time e k (some ⟨i,u⟩)) i (k i) :=
    mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_self _⟩
  have he := (mem_filter.mp (hn hu)).2
  exact he.not_ge (Nat.le_of_lt_succ ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
