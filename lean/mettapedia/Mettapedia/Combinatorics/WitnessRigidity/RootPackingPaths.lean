import Mettapedia.Combinatorics.WitnessRigidity.RootPackingSizes

/-!
# Rooted paths and directed vertex boundaries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

inductive Built (R : X → X → Prop) (x : X) : Finset X → Prop
  | start : Built R x {x}
  | add {S : Finset X} {a b : X} :
      Built R x S → a ∈ S → R a b → Built R x (insert b S)

variable {root : I → X} {R : X → X → Prop} {x : X} {S T : Finset X}

theorem Built.fixed (h : Built R x S) : x ∈ S := by
  induction h with
  | start => simp
  | add _ _ _ ih => exact mem_insert_of_mem ih

theorem Built.step (hs : Built R x S) (ht : Built R x T) (hn : ¬T ⊆ S) :
    ∃ b ∈ T, b ∉ S ∧ Built R x (insert b S) := by
  induction ht with
  | start => exact False.elim (hn (singleton_subset_iff.mpr hs.fixed))
  | @add U a b _ ha hr ih =>
    by_cases h : U ⊆ S
    · exact ⟨b,mem_insert_self _ _,fun hb => hn (insert_subset hb h),hs.add (h ha) hr⟩
    obtain ⟨c,hc,ho,h₀⟩ := ih h
    exact ⟨c,mem_insert_of_mem hc,ho,h₀⟩

def paths (h : Function.Injective root) (R : X → X → Prop) : System I X where
  root := root
  inj := h
  ok i := Built R (root i)
  seed _ := .start
  fixed := fun _ _ => Built.fixed
  step := fun _ _ _ => Built.step

variable [Fintype I] [Fintype X]

def boundary (R : X → X → Prop) (U : Finset X) :=
  univ.filter (fun y => y ∉ U ∧ ∃ x ∈ U, R y x)

/-- A rooted directed vertex cut hypothesis. The set may be disconnected. -/
def Fan (root : I → X) (R : X → X → Prop) :=
  ∀ ⦃U : Finset X⦄, U.Nonempty → (∀ i, root i ∉ U) →
    Fintype.card I ≤ (boundary R U).card

theorem Fan.expands (hf : Fan root R) (h : Function.Injective root) :
    Expands (paths h R) := by
  intro A a p ha hn
  let G := paths h R
  let U := univ.filter (fun x => Free A x ∧ ¬ Touch G A x)
  have no (i : I) : root i ∉ U := by
    intro hi
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
    rcases p.ok i with he|he
    · exact h₂ ⟨i,by rw [he]; exact G.seed i⟩
    · exact h₁ i (Built.fixed he)
  refine (hf (U := U) ⟨a,mem_filter.mpr ⟨mem_univ _,ha,hn⟩⟩ no).trans (card_le_card ?_)
  intro y hy
  obtain ⟨ho,x,hx,hr⟩ := (mem_filter.mp hy).2
  have hh : Free A y := by
    intro i hi
    rcases p.ok i with he|he
    · simp [he] at hi
    · exact (mem_filter.mp hx).2.2 ⟨i,Built.add he hi hr⟩
  have hu : Touch G A y := by
    by_contra ht
    exact ho (mem_filter.mpr ⟨mem_univ _,hh,ht⟩)
  exact mem_filter.mpr ⟨mem_univ _,hh,hu⟩

theorem Fan.partition (hf : Fan root R) (h : Function.Injective root)
    {t : I → ℕ} (ht : ∀ i, 0 < t i) (hs : ∑ i, t i = Fintype.card X) :
    ∃ P, Pack (paths h R) t P ∧ univ.biUnion P = univ := by
  obtain ⟨P,p⟩ := (hf.expands h).exact_sizes ht hs.le
  exact ⟨P,p,eq_of_subset_of_card_le (subset_univ _) (by rw [p.card,card_univ,hs])⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
