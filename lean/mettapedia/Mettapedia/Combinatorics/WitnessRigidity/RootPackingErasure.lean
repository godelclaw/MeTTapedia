import Mettapedia.Combinatorics.WitnessRigidity.RootPackingPaths

/-!
# Erasure resilience exactly characterizes the frontier condition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

variable {G : System I X} {P A K : Parts I X} {i j r : I} {S T : Finset X} {a b : X}
    {t : I → ℕ}
variable [Fintype X] [Fintype I]

def Avoids (A : Parts I X) (D : Finset X) := ∀ x ∈ D, Free A x

def Resilient (G : System I X) (k : ℕ) :=
  ∀ ⦃A D⦄, Partial G A → Avoids A D → D.card < k →
    ∃ B, Partial G B ∧ A ≤ B ∧ Avoids B D ∧ ∀ x, Free B x → x ∈ D

omit [Fintype I] [Fintype X] in
theorem Partial.grow (p : Partial G A) (ha : Free A a)
    (hi : G.ok i (insert a (A i))) :
    Partial G (Function.update A i (insert a (A i))) := by
  let B := Function.update A i (insert a (A i))
  have he : A ≤ B := by
    intro j
    by_cases hj : j = i <;> simp [B,hj]
  have ho : ∀ j, a ∈ B j → j = i := by
    intro j hj
    by_contra hn
    exact ha j (by simpa [B,hn] using hj)
  have old : ∀ j x, x ≠ a → x ∈ B j → x ∈ A j := by
    intro j x hn hx
    by_cases hj : j = i <;> simpa [B,hj,hn] using hx
  obtain ⟨j,x,hx⟩ := p.some
  refine ⟨?_,?_,j,x,he j hx⟩
  · intro l
    by_cases hl : l = i
    · simp [hl,hi]
    · simpa [hl] using p.ok l
  · intro l m y hy hz
    by_cases h : y = a
    · subst y
      exact (ho l hy).trans (ho m hz).symm
    exact p.sep (old _ _ h hy) (old _ _ h hz)

omit [Fintype I] [Fintype X] in
theorem Partial.first (p : Partial G A) (q : Partial G P) (he : A ≤ P)
    (hn : ¬ P ≤ A) : ∃ b, Free A b ∧ Touch G A b ∧ ¬ Free P b := by
  have hh : ∃ i, ¬ P i ⊆ A i := by
    by_contra! h
    exact hn h
  obtain ⟨i,hi⟩ := hh
  have hq : G.ok i (P i) := (q.ok i).resolve_left (fun h => hi (h ▸ empty_subset _))
  have hh' : ∃ b ∈ P i, b ∉ A i ∧ G.ok i (insert b (A i)) := by
    rcases p.ok i with h|h
    · exact ⟨G.root i,G.fixed hq,by simp [h],by rw [h]; exact G.seed i⟩
    · exact G.step h hq hi
  obtain ⟨b,hb,ho,h⟩ := hh'
  refine ⟨b,?_,⟨i,h⟩,fun h => h i hb⟩
  intro j hj
  have hh := q.sep (he j hj) hb
  exact ho (hh ▸ hj)

theorem resilience {k : ℕ} : Resilient G k ↔
    ∀ ⦃A a⦄, Partial G A → Free A a → ¬ Touch G A a → k ≤ (frontier G A).card := by
  constructor
  · intro h A a p ha hn
    by_contra! hl
    have hu : Avoids A (frontier G A) := fun _ hx => (mem_filter.mp hx).2.1
    obtain ⟨B,q,he,hb,hc⟩ := h p hu hl
    have hne : ¬ B ≤ A := fun he' => hn
      (mem_filter.mp (hc a (fun i hi => ha i (he' i hi)))).2.2
    obtain ⟨b,h₀,h₁,h₂⟩ := p.first q he hne
    exact h₂ (hb b (mem_filter.mpr ⟨mem_univ _,h₀,h₁⟩))
  · intro h A D p he hd
    let L := univ.filter (fun Q => Partial G Q ∧ A ≤ Q ∧ Avoids Q D)
    obtain ⟨B,hb,hm⟩ := L.exists_max_image tally
      ⟨A,mem_filter.mpr ⟨mem_univ _,p,le_rfl,he⟩⟩
    obtain ⟨q,h₀,h₁⟩ := (mem_filter.mp hb).2
    have sub : frontier G B ⊆ D := by
      intro b hx
      obtain ⟨ho,i,hi⟩ := (mem_filter.mp hx).2
      by_contra hn
      have hh : Function.update B i (insert b (B i)) ∈ L := by
        refine mem_filter.mpr ⟨mem_univ _,q.grow ho hi,h₀.trans ?_,?_⟩
        · intro j
          by_cases hj : j = i <;> simp [hj]
        · intro y hy j
          have hne : y ≠ b := by rintro rfl; contradiction
          by_cases hj : j = i
          · simp [hj,hne,h₁ y hy i]
          · simp [hj,h₁ y hy j]
      exact (tally_more (card_lt_card (ssubset_insert (ho i)))).not_ge (hm _ hh)
    refine ⟨B,q,h₀,h₁,fun a ha => ?_⟩
    by_cases ht : Touch G B a
    · exact sub (mem_filter.mpr ⟨mem_univ _,ha,ht⟩)
    · exact False.elim (hd.not_ge ((h q ha ht).trans (card_le_card sub)))

theorem resilient_iff : Resilient G (Fintype.card I) ↔ Expands G := resilience

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
