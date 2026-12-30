import Mettapedia.Combinatorics.WitnessRigidity.TriggerTies

/-!
# Uniqueness for every nonterminal threshold on missed labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {E : Type} [Fintype E] {r : ℕ} {a : Setting E r}
variable {F : Column E r} {P : Finset E → Prop} {e : E}

def high (g : ℕ) (U : Finset E) := g ≤ U.card

theorem upper_tail {g : ℕ} (hg : 0 < g) (ht : g < Fintype.card E) (hf : F ≠ univ) :
    frequency F (high g) < frequency (univ : Column E r) (high g) := by
  have hp : Monotone (high (E := E) g) := fun _ _ h hu => hu.trans (card_le_card h)
  have hn : ¬ high (E := E) g ∅ := by simpa [high] using hg.ne'
  have hu : high (E := E) g univ := by simpa [high] using ht.le
  have hs (e : E) : high g (univ.erase e) := by
    rw [high,card_erase_of_mem (mem_univ _),card_univ]
    omega
  exact lt_of_le_of_ne (rising F _ hp) (mt (unique_maximum hp hn hu hs).mp hf)

theorem final_tail (he : 0 < Fintype.card E) :
    frequency F (high (Fintype.card E)) =
      frequency (univ : Column E r) (high (Fintype.card E)) ↔
      ∃ R : Finset (Site E r), ∀ T, bitsOf T ∈ F ↔ T ⊆ R := by
  have hp : Monotone (high (E := E) (Fintype.card E)) :=
    fun _ _ h hu => hu.trans (card_le_card h)
  have hn : ¬ high (E := E) (Fintype.card E) ∅ := by simpa [high] using he.ne'
  have hu : high (E := E) (Fintype.card E) univ := by simp [high]
  rw [ties _ hp hn hu]
  have ht (e : E) : ¬ high (Fintype.card E) (univ.erase e) := by
    rw [high,card_erase_of_mem (mem_univ _),card_univ]
    omega
  simp [ht]

def topWord (E : Type) (r : ℕ) : Word E r := fun _ => true

def punctured (E : Type) [Fintype E] (r : ℕ) := univ.erase (topWord E r)

def topSetting (E : Type) (r : ℕ) : Setting E r := fun _ => some false

omit [Fintype E] in
theorem top_iff : center a = topWord E r ↔ a = topSetting E r := by
  constructor
  · intro h
    funext j
    simpa [center,topWord,topSetting] using congrFun h j
  rintro rfl
  funext j
  simp [center,topWord,topSetting]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
