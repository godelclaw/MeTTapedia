import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesTiles

/-!
# From a cover of the positive tests to a rewriting
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

def terms (U : Finset I) (H : Finset (Finset I)) := H.image (U \ ·)

theorem terms_iff : DNF (terms U H) B ↔ ∃ T ∈ H, B ∩ U ⊆ T := by
  constructor
  · rintro ⟨A,ha,hd⟩
    obtain ⟨T,ht,rfl⟩ := mem_image.mp ha
    refine ⟨_,ht,?_⟩
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    exact by_contra fun hn => disjoint_right.mp hd hi (mem_sdiff.mpr ⟨hj,hn⟩)
  rintro ⟨T,ht,hs⟩
  refine ⟨_,mem_image_of_mem _ ht,disjoint_left.mpr ?_⟩
  intro i hi hj
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact hn (hs (mem_inter.mpr ⟨hj,hi⟩))

theorem compile (hu : core G ⊆ U)
    (hs : ∀ T ∈ H, ∀ B ⊆ T, B.card ≤ b → DNF G B)
    (hc : ∀ B ⊆ U, B.card ≤ b → DNF G B → ∃ T ∈ H, B ⊆ T) :
    Agrees G (terms U H) b := by
  intro B hb
  have hh : (B ∩ U).card ≤ b := (card_le_card inter_subset_left).trans hb
  rw [terms_iff]
  refine ⟨fun h => hc _ inter_subset_right hh (h.sub inter_subset_left),?_⟩
  rintro ⟨T,ht,h⟩
  exact ((hs _ ht _ h hh).sub (inter_subset_inter (Subset.refl _) hu)).restrict

theorem pair_or_empty (hc : B.card ≤ 2) : B = ∅ ∨ ∃ i j, B = {i,j} := by
  rcases Nat.eq_zero_or_pos B.card with h|h
  · exact .inl (card_eq_zero.mp h)
  by_cases hh : B.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hh
    exact .inr ⟨i,i,by simp⟩
  obtain ⟨i,j,_,he⟩ := card_eq_two.mp (show B.card = 2 by omega)
  exact .inr ⟨i,j,he⟩

theorem two_compile (h : Tiles G A H) (hs : Clique G S) (hu : A ∪ S = core G)
    (hg : G.Nonempty) :
    Agrees G (terms (core G) (extend G H A S)) 2 := by
  apply compile (Subset.refl _)
  · intro T ht B hb hc
    rcases pair_or_empty hc with rfl|⟨i,j,rfl⟩
    · obtain ⟨E,he⟩ := hg
      exact ⟨_,he,by simp⟩
    exact (h.extend hs).good _ ht _ (hb (mem_insert_self ..)) _
      (hb (mem_insert_of_mem (mem_singleton_self _)))
  intro B hb hc hd
  rw [← hu] at hb
  rcases pair_or_empty hc with rfl|⟨i,j,rfl⟩
  · exact ⟨_,mem_insert_self ..,empty_subset _⟩
  obtain ⟨hi,hj⟩ := insert_subset_iff.mp hb
  obtain ⟨T,ht,hi,hj⟩ := extended h hs hi (singleton_subset_iff.mp hj) hd
  exact ⟨_,ht,insert_subset hi (singleton_subset_iff.mpr hj)⟩

theorem two_upper (ha : ∀ E ∈ G, E.card ≤ a) :
    ∃ H : Finset (Finset I), H.card ≤ (a+2)^2/4 ∧ Agrees G H 2 ∧ core H ⊆ core G := by
  rcases G.eq_empty_or_nonempty with h|⟨A,he⟩
  · subst G
    exact ⟨∅,by simp,fun _ _ => Iff.rfl,Subset.refl _⟩
  let S := core G \ A
  have hs : Clique G S := DNF.clique ⟨_,he,disjoint_sdiff_self_right⟩
  obtain ⟨H,hh,hc⟩ := tiles G A
  refine ⟨_,?_,two_compile hh hs (union_sdiff_of_subset (in_core he)) ⟨_,he⟩,?_⟩
  · apply card_image_le.trans
    have := ha _ he
    have hd := extend_size G H A S
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    nlinarith
  intro i hi
  obtain ⟨E,he,hi⟩ := mem_core.mp hi
  obtain ⟨T,_,rfl⟩ := mem_image.mp he
  exact (mem_sdiff.mp hi).1

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
