import Mettapedia.Combinatorics.WitnessRigidity.MarkedWidthLift

/-!
# Each new marked site gives three choices and every other site gives two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
open Finset DynamicCover Profile ForestCut MarkedLists MarkedTable Priced
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s : Finset V} {v : V}

noncomputable def choices (A : Finset V) (v : V) := if v ∈ A then 3 else 2

noncomputable def supply (A s : Finset V) : ℕ := 3^(s ∩ A).card * 2^(s \ A).card

theorem supply_add (A : Finset V) (fresh : v ∉ s) :
    supply A (insert v s) = supply A s * choices A v := by
  by_cases mark : v ∈ A
  · have away : v ∉ s ∩ A := fun m => fresh (mem_inter.mp m).1
    rw [supply,insert_inter_of_mem mark,insert_sdiff_of_mem _ mark,
      card_insert_of_notMem away,pow_succ,supply,choices,ite_eq_left mark]
    ring
  have away : v ∉ s \ A := fun m => fresh (mem_sdiff.mp m).1
  rw [supply,insert_inter_of_notMem mark,insert_sdiff_of_notMem _ mark,
    card_insert_of_notMem away,pow_succ,supply,choices,ite_eq_right mark,mul_assoc]

theorem supply_all [Fintype V] (A : Finset V) : supply A univ = capacity A := by
  rw [supply,univ_inter,card_sdiff_of_subset (subset_univ _),card_univ,capacity]

variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
include sym irr

theorem Minor.grow (m : Minor E A s) (fresh : v ∉ s) (h : Step E A s v) :
    ∃ n : Minor E A (insert v s), n.size = m.size * choices A v := by
  by_cases mark : v ∈ A
  · obtain ⟨n,eq⟩ := m.extend sym irr fresh
      (fun _ c => (c,true)) (fun _ c => c) (fun _ _ _ => mark)
      (fun _ _ u hu e => (h.2 mark u hu e).elim) (fun _ _ _ => eq_comm)
    exact ⟨n,by simpa [choices,mark,Colour] using eq⟩
  choose c hc using fun i => h.1.choose (m.word i)
  have free (i : m.I) (a : Bool) : Available E s v (m.word i) (shade (c i) a) := by
    intro u hu e
    rw [hc _ _ hu e]
    exact Ne.symm ((shade_range _ _).mpr ⟨a,rfl⟩)
  obtain ⟨n,eq⟩ := m.extend sym irr fresh (fun i a => (shade (c i) (!a),false))
    (fun i a => shade (c i) a) (by simp) free (fun i => twin (c i))
  exact ⟨n,by simpa [choices,mark] using eq⟩

theorem build (h : Rooted E A) (s : Finset V) :
    ∃ m : Minor E A s, m.size = supply A s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · let m : Minor E A ∅ := {
        I := Unit
        fi := inferInstance
        word := fun _ _ => 0
        lists := fun _ => MarkedLists.pairs (fun _ => 0)
        valid := fun _ => pairs_valid _ _
        proper := by simp [Legal]
        diag := by simp }
      exact ⟨m,by simp [Minor.size,m,supply]⟩
    obtain ⟨v,hv,step⟩ := h s ne
    obtain ⟨m,eq⟩ := ih (s.erase v) (erase_ssubset hv)
    obtain ⟨n,size⟩ := m.grow sym irr (notMem_erase v s) (step.mono (erase_subset _ _))
    rw [eq,← supply_add A (notMem_erase v s)] at size
    rw [← insert_erase hv]
    exact ⟨n,size⟩

end Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
