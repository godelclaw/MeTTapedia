import Mettapedia.Combinatorics.WitnessRigidity.TriggerMixed

/-!
# Agreement of the two extremal projections at every site
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

def Rigid (S : Finset I) := ∀ Γ, ¬ Γ ∅ → ∀ X, Sharp S Γ X → Formed S Γ X

theorem agree (hi : i ∉ S) (hx : Sharp (insert i S) Γ X)
    (hn : ¬ Γ ∅) (ih : Rigid S) : cut S X i true = cut S X i false := by
  have hh := hx.sections hi
  have h₁ := ih Γ hn _ (hh.cuts true)
  have h₂ := ih Γ hn _ (hh.cuts false)
  by_cases hg : Γ {i}
  · exact singleton_eq hi hx hn hg h₁
  have h₃ : ¬ contract Γ i ∅ := by simp [contract,hg,hn]
  obtain ⟨σ,hσ,he⟩ := ih _ h₃ _ hh.shared
  by_contra hne
  obtain ⟨T,ht,hT,hb⟩ := differs hn h₁ h₂ hne
  have hw (b) : pureWord T b ∉ oriented S (contract Γ i) σ := by
    rw [← he]
    exact fun h => hb b (both_subset S X i h)
  obtain ⟨E,hE,ha,hA⟩ := omitted h₃ ht (hw true)
  obtain ⟨F,hF,hd,hD⟩ := omitted h₃ ht (hw false)
  have hu := hE.trans ht
  have hv := hF.trans ht
  have hdis := opposite_disjoint hσ hu hv ⟨ha,hA⟩ ⟨hd,hD⟩
  have hea := not_empty_edge h₃ ha
  have hed := not_empty_edge h₃ hd
  obtain ⟨hp,hp'⟩ := part_forbidden hT hE hF hdis hed ha.1
  obtain ⟨hq,hq'⟩ := part_forbidden hT hF hE hdis.symm hea hd.1
  apply mixed hi hx h₁ hdis hu hv hp hq hp' hq'
  · rw [he]
    by_contra hm
    have := (read_sign h₃ hu ha).mp hm
    simp [hA] at this
  rw [he]
  by_contra hm
  have := (read_sign h₃ hv hd).mp hm
  simp [hD] at this

def Closed (X : Finset (Pair I)) := ∀ x ∈ X, ∀ i, put i none x ∈ X

theorem closed_of_smaller (hx : Sharp S Γ X) (hn : ¬ Γ ∅)
    (ih : ∀ T ⊂ S, Rigid T) : Closed X := by
  intro x h i
  by_cases hi : i ∈ S
  · have hh : Sharp (insert i (S.erase i)) Γ X := by rwa [insert_erase hi]
    have hu := agree (notMem_erase i S) hh hn (ih _ (erase_ssubset hi))
    exact (hh.sections (notMem_erase _ _)).shrink hu h (hh.inside h)
  have he := mem_cube.mp (hx.inside h) i hi
  rwa [← he,put_same]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
