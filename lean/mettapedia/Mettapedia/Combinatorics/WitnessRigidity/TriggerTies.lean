import Mettapedia.Combinatorics.WitnessRigidity.TriggerReadout

/-!
# All filters that tie the full column on an increasing event
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {E : Type} [Fintype E] {r : ℕ} {a : Setting E r}
variable {F : Column E r} {P : Finset E → Prop} {e : E}

def frequency (F : Column E r) (P : Finset E → Prop) :=
  (univ.filter fun a => P (missing F a)).card

theorem absent_singleton (j : Site E r) :
    absent {j} = univ.erase j.1 := by
  ext i
  simp [absent,ne_comm]

theorem absent_anti : Antitone (absent (E := E) (r := r)) := by
  intro T U h i hi
  exact mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp hi).2 j (h hj)⟩

theorem off (h : center a ∉ F) : missing F a = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ he => h (mem_missing.mp he).1

theorem event (F : Column E r) (hn : ¬ P ∅) :
    frequency F P = total univ (setsOf F) (P ∘ absent) := by
  unfold frequency total tally
  rw [cube_all]
  congr 1
  ext a
  by_cases hd : center a ∈ F
  · simp [Good,mem_sets,centers,hd,missing_eq hd]
  simp [Good,mem_sets,centers,hd,off hd,hn]

theorem all_sets : setsOf (univ : Column E r) = (univ : Finset (Site E r)).powerset := by
  ext
  simp [mem_sets]

theorem ties (F : Column E r) (hp : Monotone P) (hn : ¬ P ∅) (hu : P univ) :
    frequency F P = frequency (univ : Column E r) P ↔
      ∃ R : Finset (Site E r), (∀ j : Site E r, P (univ.erase j.1) → j ∈ R) ∧
        ∀ T, bitsOf T ∈ F ↔ T ⊆ R := by
  have hh : Antitone (P ∘ absent (r := r)) := hp.comp_antitone absent_anti
  have h₀ : (P ∘ absent (r := r)) ∅ := by simpa [absent]
  have hs : setsOf F ⊆ (univ : Finset (Site E r)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [event F hn,event univ hn,all_sets,equality hs hh h₀]
  simp only [subset_univ,mem_univ,Function.comp_apply,absent_singleton,true_and,
    forall_true_left,Finset.ext_iff,mem_sets,mem_powerset]

theorem unique_maximum (hp : Monotone P) (hn : ¬ P ∅) (hu : P univ)
    (hs : ∀ e, P (univ.erase e)) :
    frequency F P = frequency (univ : Column E r) P ↔ F = univ := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  obtain ⟨R,hr,hf⟩ := (ties _ hp hn hu).mp h
  ext w
  obtain ⟨T,rfl⟩ := bits_onto w
  exact iff_of_true ((hf T).mpr (fun j _ => hr j (hs j.1))) (mem_univ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
