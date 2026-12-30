import Mettapedia.Combinatorics.WitnessRigidity.PairGroundThreshold

/-!
# Criticality throughout the near-extremal window
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {e : ℕ}

theorem Rows.transfer (h : Rows G C t (t+d)) (ht : 2 ≤ t)
    (hd : (e+1)*cutoff t ≤ t+d)
    (hh : peak t (t+d) + pivot t (t+d) ≤ (span G C).card + e) :
    Critical (G.image C) t d ∧ core (G.image C) = span G C := by
  obtain ⟨hg,_,_⟩ := h.stability ht hd hh
  have he := h.account ht hd hh
  obtain ⟨b,hs⟩ := stable_exists ht hd
  have hu : t + excess G C < (core G).card := by
    have := hs.pivot_low
    have := hs.start
    have := hs.spare
    have := Nat.le_mul_of_pos_left (1+t*cost t+e) hs.positive
    omega
  exact ⟨h.critical hs.positive hg hu,h.second_eq hs.positive hg (by omega)⟩

theorem Rows.second_bound (h : Rows G C t D) (ht : 2 ≤ t) (hd : cutoff t ≤ D) :
    (core (G.image C)).card ≤ peak t D + pivot t D :=
  (card_le_card (second_sub ..)).trans (h.sharp ht hd)

theorem Rows.second_equality (h : Rows G C t (t+d)) (ht : 2 ≤ t)
    (hd : cutoff t ≤ t+d) :
    (core (G.image C)).card = peak t (t+d) + pivot t (t+d) ↔ Canonical G C t (t+d) := by
  rw [← h.equality ht hd]
  constructor
  · intro he
    exact le_antisymm (h.sharp ht hd) (he ▸ card_le_card (second_sub ..))
  intro he
  have hh := h.transfer ht (e := 0) (by simpa using hd) (by omega)
  rw [hh.2,he]

theorem Critical.equality (h : Critical H t d) (ht : 2 ≤ t) (hd : cutoff t ≤ t+d) :
    (core H).card = peak t (t+d) + pivot t (t+d) ↔
      ∃ (G : Finset (Finset I)) (C : Finset I → Finset I),
        Rows G C t (t+d) ∧ Canonical G C t (t+d) ∧ G.image C = H := by
  constructor
  · intro he
    obtain ⟨G,C,hr,rfl⟩ := h.as_rows
    exact ⟨G,C,hr,(hr.second_equality ht hd).mp he,rfl⟩
  rintro ⟨G,C,hr,hc,rfl⟩
  exact (hr.second_equality ht hd).mpr hc

theorem Critical.reward (h : Critical H t d) (ht : 2 ≤ t)
    (hd : cutoff t ≤ t+d) (k : ℕ) :
    (core H).card + H.card*k ≤ value t (t+d) k := by
  obtain ⟨G,C,hr,rfl⟩ := h.as_rows
  rw [card_image_of_injOn hr.inj]
  exact (Nat.add_le_add_right (card_le_card (second_sub ..)) _).trans (hr.reward k ht hd)

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
