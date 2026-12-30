import Mettapedia.Combinatorics.WitnessRigidity.TriggerNear

/-!
# Generating subsets under the implications of a hypergraph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I} {A B C J X Y : Finset I}


/-- Each edge can supply its last missing site. -/
def Fixed (F : Finset (Finset I)) (J : Finset I) :=
  ∀ E ∈ F, ∀ i ∈ E, E.erase i ⊆ J → i ∈ J

def Spans (F : Finset (Finset I)) (Y J : Finset I) :=
  ∀ K, Fixed F K → Y ⊆ K → J ⊆ K

def Independent (F : Finset (Finset I)) (Y : Finset I) :=
  ∀ E ∈ F, ¬ E ⊆ Y

theorem Fixed.mono (h : Fixed F J) (hg : G ⊆ F) : Fixed G J :=
  fun _ he => h _ (hg he)

theorem Fixed.ext (hj : Fixed F J) (hk : Fixed F X) (hy : Y ⊆ J)
    (hu : Y ⊆ X) (ha : Spans F Y J) (hb : Spans F Y X) : J = X :=
  Subset.antisymm (ha X hk hu) (hb J hj hy)

theorem last_site (he : E ∈ F) (hj : E ⊆ J) (hi : i ∈ E) :
    Spans F (J.erase i) J := by
  intro K hk hu j h
  by_cases hji : j = i
  · subst j
    exact hk E he i hi ((erase_subset_erase i hj).trans hu)
  exact hu (mem_erase.mpr ⟨hji,h⟩)

theorem Spans.trans (h : Spans F Y X) (g : Spans F X J) : Spans F Y J :=
  fun K hk hu => g K hk (h K hk hu)

theorem extend_free (hy : Independent F Y) (hj : Y ⊆ J) :
    ∃ B, Y ⊆ B ∧ B ⊆ J ∧ Independent F B ∧ Spans F B J := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : Independent F J
    · exact ⟨J,hj,Subset.refl _,h,fun _ _ hh => hh⟩
    unfold Independent at h
    push Not at h
    obtain ⟨E,he,hu⟩ := h
    obtain ⟨i,hi,hn⟩ := not_subset.mp (hy _ he)
    have ht : Y ⊆ J.erase i := fun j ha =>
      mem_erase.mpr ⟨fun h => hn (h ▸ ha),hj ha⟩
    obtain ⟨B,h₁,h₂,h₃,h₄⟩ := ih _ (erase_ssubset (hu hi)) ht
    exact ⟨B,h₁,h₂.trans (erase_subset _ _),h₃,h₄.trans (last_site he hu hi)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
