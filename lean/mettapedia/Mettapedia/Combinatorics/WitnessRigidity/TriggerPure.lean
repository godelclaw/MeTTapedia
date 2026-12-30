import Mettapedia.Combinatorics.WitnessRigidity.TriggerSharp

/-!
# Reading the orientation from pure words
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

def Formed (S : Finset I) (Γ : Finset I → Prop) (X : Finset (Pair I)) :=
  ∃ σ, Consistent S Γ σ ∧ X = oriented S Γ σ

def pureWord (T : Finset I) (b : Bool) : Pair I :=
  fun i => if i ∈ T then some b else none

def blank : Pair I := fun _ => none

theorem pure_in (ht : T ⊆ S) (b : Bool) : pureWord T b ∈ cube S :=
  mem_cube.mpr fun j hj => by simp [pureWord,mt (@ht j) hj]

theorem pure_pos (T : Finset I) :
    active (pureWord T true) = T ∧ passive (pureWord T true) = ∅ := by
  constructor <;> ext j <;> by_cases hj : j ∈ T <;>
    simp [mem_active,mem_passive,pureWord,hj]

theorem pure_neg (T : Finset I) :
    active (pureWord T false) = ∅ ∧ passive (pureWord T false) = T := by
  constructor <;> ext j <;> by_cases hj : j ∈ T <;>
    simp [mem_active,mem_passive,pureWord,hj]

theorem Formed.admits (h : Formed S Γ X) (hx : x ∈ cube S) (ha : Ban Γ (active x))
    (hd : Ban Γ (passive x)) : x ∈ X := by
  obtain ⟨σ,_,rfl⟩ := h
  exact mem_filter.mpr ⟨hx,fun T ht he => ha T ht he.1.1,fun T ht he => hd T ht he.1.1⟩

theorem blank_in (S : Finset I) : blank ∈ cube S := mem_cube.mpr fun _ _ => rfl

theorem Formed.blank_mem (h : Formed S Γ X) (hn : ¬ Γ ∅) : blank ∈ X := by
  have ha : active (blank : Pair I) = ∅ := by ext; simp [mem_active,blank]
  have hd : passive (blank : Pair I) = ∅ := by ext; simp [mem_passive,blank]
  have he : Ban Γ ∅ := fun U hu => by rwa [subset_empty.mp hu]
  exact h.admits (blank_in S) (ha.symm ▸ he) (hd.symm ▸ he)

theorem omitted (hn : ¬ Γ ∅) (ht : T ⊆ S)
    (hx : pureWord T b₁ ∉ oriented S Γ σ) :
    ∃ U ⊆ T, Edge Γ U ∧ σ U = b₁ := by
  by_contra! h
  have ha : Ban (shade Γ σ b₁) T := fun U hu he => h U hu he.1 he.2
  have hb (b) : Ban (shade Γ σ b) ∅ := by
    intro U hu he
    exact hn ((subset_empty.mp hu) ▸ he.1.1)
  apply hx
  refine mem_filter.mpr ⟨pure_in ht _,?_⟩
  unfold admissible
  cases b₁
  · rw [(pure_neg T).1,(pure_neg T).2]
    exact ⟨hb _,ha⟩
  rw [(pure_pos T).1,(pure_pos T).2]
  exact ⟨ha,hb _⟩

theorem read_sign (hn : ¬ Γ ∅) (ht : T ⊆ S) (he : Edge Γ T) :
    pureWord T b₁ ∉ oriented S Γ σ ↔ σ T = b₁ := by
  constructor
  · intro hx
    obtain ⟨U,hu,hU,hs⟩ := omitted hn ht hx
    rwa [← he.only hu hU.1]
  rintro hs hx
  have hu := (mem_filter.mp hx).2
  cases b₁
  · exact hu.2 T (pure_neg T).2.symm.subset ⟨he,hs⟩
  exact hu.1 T (pure_pos T).1.symm.subset ⟨he,hs⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
