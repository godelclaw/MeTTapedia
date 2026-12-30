import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesKraft

/-!
# A canonical minimum DNF for the hitting predicate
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

def blocker (G : Finset (Finset I)) := (core G).powerset.filter (Minimal G)

theorem mem_blocker : T ∈ blocker G ↔ Minimal G T := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
  have hc : Cover G (T ∩ core G) := by
    intro E he
    obtain ⟨i,hi,hi'⟩ := h.cover _ he
    exact ⟨_,mem_inter.mpr ⟨hi,in_core he hi'⟩,hi'⟩
  exact (h.least _ inter_subset_left hc).trans inter_subset_right

/-- Here X lists the sites set to one. -/
def Positive (H : Finset (Finset I)) (X : Finset I) := ∃ T ∈ H, T ⊆ X

theorem hit : Positive (blocker G) X ↔ Cover G X := by
  constructor
  · rintro ⟨T,ht,hs⟩ E he
    obtain ⟨i,hi,hi'⟩ := (mem_blocker.mp ht).cover _ he
    exact ⟨_,hs hi,hi'⟩
  intro hc
  obtain ⟨T,ht,hl⟩ := exists_min_image (X.powerset.filter (Cover G)) card
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc⟩⟩
  obtain ⟨hs,hg⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp hs
  refine ⟨T,mem_blocker.mpr ⟨hg,?_⟩,hs⟩
  intro Y hy hd
  have := hl Y (mem_filter.mpr ⟨mem_powerset.mpr (hy.trans hs),hd⟩)
  exact (eq_of_subset_of_card_le hy this).ge

theorem prime (hh : ∀ X, Positive H X ↔ Cover G X) : blocker G ⊆ H := by
  intro T ht
  have hm := mem_blocker.mp ht
  obtain ⟨Y,hy,hs⟩ := (hh T).mpr hm.cover
  have hc := (hh Y).mp ⟨Y,hy,Subset.refl _⟩
  exact Subset.antisymm hs (hm.least _ hs hc) ▸ hy

theorem minimum_DNF (G : Finset (Finset I)) :
    IsLeast {H | ∀ X, Positive H X ↔ Cover G X} (blocker G) :=
  ⟨fun _ => hit,fun _ => prime⟩

theorem prime_bound (hp : 0 < a) (ha : ∀ E ∈ G, E.card ≤ a)
    (hh : ∀ X, Positive H X ↔ Cover G X) (hb : ∀ T ∈ H, T.card ≤ b) :
    (blocker G).card ≤ a^b :=
  minimal_count hp ha (fun _ => mem_blocker.mp) fun _ h => hb _ (prime hh h)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
