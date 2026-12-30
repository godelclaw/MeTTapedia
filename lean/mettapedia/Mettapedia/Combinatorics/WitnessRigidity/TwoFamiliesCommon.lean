import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesBipartite

/-!
# Exactly when a single replacement term suffices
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

def common (G : Finset (Finset I)) := (core G).filter fun i => ¬ DNF G {i}

theorem mem_common (hg : G.Nonempty) : i ∈ common G ↔ ¬ DNF G {i} := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨E,he⟩ := hg
  exact in_core he (by_contra fun hn => h ⟨_,he,by simpa using hn⟩)

theorem common_subset (he : E ∈ G) : common G ⊆ E := by
  intro i hi
  exact by_contra fun hn => (mem_filter.mp hi).2 ⟨_,he,by simpa using hn⟩

theorem single_iff (hg : G.Nonempty) (hb : 1 ≤ b) :
    Agrees G {A} b ↔ A = common G ∧
      ∀ B : Finset I, B.card ≤ b → (∀ i ∈ B, DNF G {i}) → DNF G B := by
  constructor
  · intro h
    have he : A = common G := by
      ext i
      rw [mem_common hg,h _ (by simpa using hb)]
      simp [DNF]
    refine ⟨he,?_⟩
    intro B hc hh
    refine (h _ hc).mpr ⟨_,mem_singleton_self _,disjoint_right.mpr ?_⟩
    intro i hi
    rw [he,mem_common hg]
    exact not_not.mpr (hh _ hi)
  rintro ⟨rfl,hh⟩ B hc
  constructor
  · rintro ⟨E,he,hd⟩
    exact ⟨_,mem_singleton_self _,hd.mono_left (common_subset he)⟩
  rintro ⟨E,he,hd⟩
  rw [mem_singleton.mp he] at hd
  refine hh _ hc fun i hi => ?_
  exact by_contra fun hn => disjoint_right.mp hd hi ((mem_common hg).mpr hn)

theorem one_upper (ha : ∀ E ∈ G, E.card ≤ a) :
    ∃ H : Finset (Finset I), H.card ≤ 1 ∧ Agrees G H 1 ∧ ∀ E ∈ H, E.card ≤ a := by
  rcases G.eq_empty_or_nonempty with h|h
  · subst G
    exact ⟨∅,by simp,fun _ _ => Iff.rfl,by simp⟩
  refine ⟨{common G},by simp,(single_iff h le_rfl).mpr ⟨rfl,?_⟩,?_⟩
  · intro B hc hh
    rcases B.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · obtain ⟨E,he⟩ := h
      exact ⟨_,he,by simp⟩
    exact (hh _ hi).sub fun j hj => mem_singleton.mpr (card_le_one.mp hc _ hj _ hi)
  intro E he
  obtain ⟨A,ha'⟩ := h
  rw [mem_singleton.mp he]
  exact (card_le_card (common_subset ha')).trans (ha _ ha')

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
