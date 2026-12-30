import Mettapedia.Combinatorics.WitnessRigidity.PairGroundDisjoint

/-!
# All sources of loss near the maximum, and the equality case
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

def unused (G : Finset (Finset I)) (C : Finset I → Finset I) (t D : ℕ) :=
  ∑ A ∈ G, (D-(t+(C A).card))

def excess (G : Finset (Finset I)) (C : Finset I → Finset I) :=
  (∑ A ∈ G, (external G C A).card) - (G.biUnion (external G C)).card

structure Canonical (G : Finset (Finset I)) (C : Finset I → Finset I) (t D : ℕ) : Prop where
  full : G = (core G).powersetCard t
  order : (core G).card = pivot t D
  tight : ∀ A ∈ G, t+(C A).card = D
  privateSites : (↑G : Set (Finset I)).PairwiseDisjoint (external G C)

theorem Rows.tail_identity (h : Rows G C t D) (ht : 0 < t)
    (hg : G = (core G).powersetCard t) :
    (span G C).card + unused G C t D + excess G C =
    gain t D (core G).card + (core G).card := by
  have he (A) (ha : A ∈ G) :
      D-(t+(C A).card) + (external G C A).card = D-(core G).card := by
    have := h.external_full ht hg ha
    have := h.budget _ ha
    omega
  have hw := sum_congr rfl he
  have hc : G.card = (core G).card.choose t := (congrArg card hg).trans (card_powersetCard ..)
  rw [sum_add_distrib,sum_const,smul_eq_mul,hc] at hw
  have hu : (G.biUnion (external G C)).card ≤ ∑ A ∈ G, (external G C A).card :=
    card_biUnion_le
  rw [split_count,unused,excess,gain]
  omega

theorem Rows.account (h : Rows G C t D) (ht : 2 ≤ t)
    (hd : (e+1)*cutoff t ≤ D) (hh : peak t D + pivot t D ≤ (span G C).card + e) :
    (span G C).card + unused G C t D + excess G C + (pivot t D-(core G).card) =
      peak t D + pivot t D := by
  obtain ⟨hg,ho,_⟩ := h.stability ht hd hh
  have hp : (core G).card ≤ pivot t D := by rcases ho with h|⟨h,_⟩ <;> omega
  rw [h.tail_identity (by omega) hg,ho.peak_eq (by omega)]
  omega

theorem Rows.equality (h : Rows G C t D) (ht : 2 ≤ t) (hd : cutoff t ≤ D) :
    (span G C).card = peak t D + pivot t D ↔ Canonical G C t D := by
  constructor
  · intro hh
    have hh' : peak t D + pivot t D ≤ (span G C).card + 0 := by omega
    obtain ⟨hg,ho,_⟩ := h.stability ht (by simpa using hd) hh'
    have hw := h.account ht (by simpa using hd) hh'
    refine ⟨hg,by rcases ho with h|⟨h,_⟩ <;> omega,?_,?_⟩
    · intro A ha
      have hl : D-(t+(C A).card) ≤ unused G C t D :=
        single_le_sum (f := fun A => D-(t+(C A).card)) (fun _ _ => Nat.zero_le _) ha
      have := h.budget _ ha
      omega
    apply distinct_of_full_union
    have hl : (G.biUnion (external G C)).card ≤ ∑ A ∈ G, (external G C A).card :=
      card_biUnion_le
    unfold excess at hw
    omega
  intro hc
  have hu : unused G C t D = 0 := sum_eq_zero fun A ha => by rw [hc.tight _ ha,Nat.sub_self]
  have hv : excess G C = 0 := by rw [excess,card_biUnion hc.privateSites,Nat.sub_self]
  have hw := h.tail_identity (by omega) hc.full
  rw [hu,hv,add_zero,add_zero,hc.order] at hw
  exact hw

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
