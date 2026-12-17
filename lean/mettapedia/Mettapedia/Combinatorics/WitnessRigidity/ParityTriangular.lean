import Mettapedia.Combinatorics.WitnessRigidity.ParityReader

/-!
# Rank distance to strict triangular form

Choose one raw column from each block and order the blocks. An
admissible correction subtracts a column in D so that only earlier
output directions remain. The least possible dimension of D is
exactly the minimum dimension of a seed.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V B L : Type*} [AddCommGroup V] [Module F V] [Fintype B] [Nonempty L]
  {A : B → L → V} {d : B → V} {D : Submodule F V}

def earlier (d : B → V) (level : B → ℕ) (b : B) :=
  Submodule.span F (d '' {c | level c < level b})

def repairable (d : B → V) (A : B → L → V) (D : Submodule F V) :=
  ∃ (j : B → L) (level : B → ℕ) (error : B → V),
    (∀ b, error b ∈ D) ∧ ∀ b, A b (j b) - error b ∈ earlier d level b

omit [Nonempty L] [Fintype B] in
theorem repairable.seed (h : repairable d A D)
    (gen : Submodule.span F (Set.range d) = ⊤) : Seeds d A D := by
  classical
  obtain ⟨j,l,e,mem,tri⟩ := h
  intro W sub closed
  suffices all : ∀ b, d b ∈ W by
    rw [eq_top_iff,← gen,Submodule.span_le]
    rintro _ ⟨b,rfl⟩
    exact all b
  intro b
  induction n : l b using Nat.strong_induction_on generalizing b with
  | h k ih =>
    have below : earlier d l b ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨c,hc,rfl⟩
      exact ih (l c) (n ▸ show l c < l b from hc) c rfl
    apply closed b (j b)
    exact (W.sub_mem_iff_left (sub (mem b))).mp (below (tri b))

theorem Seeds.order (h : Seeds d A D) :
    ∃ (j : B → L) (level : B → ℕ), ∀ b, A b (j b) ∈ D ⊔ earlier d level b := by
  classical
  suffices progress : ∀ n : ℕ, ∀ S : Finset B, #S+n = Fintype.card B →
      ∀ (j : B → L) (l : B → ℕ), (∀ b ∈ S, l b < #S ∧ A b (j b) ∈ D ⊔ earlier d l b) →
        (∀ b ∉ S, l b = Fintype.card B) → ∃ (p : B → L) (r : B → ℕ), ∀ b, A b (p b) ∈ D ⊔ earlier d r b by
    exact progress (Fintype.card B) ∅ (by simp) (fun _ => Classical.arbitrary L) (fun _ => Fintype.card B) (by simp) (by simp)
  intro n
  induction n with
  | zero =>
    intro S eq j l good _
    have e : S = univ := eq_univ_of_card S (by simpa using eq)
    exact ⟨j,l,fun b => (good b (e ▸ mem_univ _)).2⟩
  | succ n ih =>
    intro S eq j l good future
    let W := D ⊔ Submodule.span F (d '' (S : Set B))
    have step : ∃ b ∉ S, ∃ k, A b k ∈ W := by
      by_contra! no
      have full : W = ⊤ := by
        apply h _ le_sup_left
        intro b k m
        by_cases present : b ∈ S
        · exact (show Submodule.span F (d '' (S : Set B)) ≤ W from le_sup_right)
            (Submodule.subset_span ⟨b,present,rfl⟩)
        exact (no b present k m).elim
      have all : S = univ := by
        apply eq_univ_of_forall
        intro b
        by_contra miss
        exact no b miss (Classical.arbitrary L) (by rw [full]; trivial)
      rw [all,card_univ] at eq
      omega
    obtain ⟨b,miss,k,m⟩ := step
    let r (c : B) := if c = b then #S else l c
    let p (c : B) := if c = b then k else j c
    refine ih (insert b S) (by rw [card_insert_of_notMem miss]; omega) p r ?_ ?_
    intro c hc
    rw [card_insert_of_notMem miss]
    rcases mem_insert.mp hc with e|old
    · subst c
      have sub : W ≤ D ⊔ earlier d r b := by
        refine sup_le_sup_left (Submodule.span_mono (Set.image_mono ?_)) _
        intro a ha
        change r a < r b
        simp [r,ne_of_mem_of_not_mem ha miss,(good a ha).1]
      exact ⟨by simp [r],by simpa [p] using sub m⟩
    obtain ⟨small,entry⟩ := good c old
    have ne := ne_of_mem_of_not_mem old miss
    have live : D ⊔ earlier d l c ≤ D ⊔ earlier d r c := by
      refine sup_le_sup_left (Submodule.span_mono (Set.image_mono ?_)) _
      intro a ha
      change l a < l c at ha
      change r a < r c
      by_cases h : a = b
      · subst a
        have := future b miss
        omega
      simp [r,h,ne,ha]
    exact ⟨by simp [r,ne]; omega,by simpa [p,ne] using live entry⟩
    intro a ma
    simp only [mem_insert,not_or] at ma
    simp [r,ma.1,future _ ma.2]

theorem Seeds.repair (h : Seeds d A D) : repairable d A D := by
  obtain ⟨j,l,ok⟩ := h.order
  choose e he u hu eq using fun b => Submodule.mem_sup.mp (ok b)
  refine ⟨j,l,e,he,fun b => ?_⟩
  rw [← eq,add_sub_cancel_left]
  exact hu b

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
