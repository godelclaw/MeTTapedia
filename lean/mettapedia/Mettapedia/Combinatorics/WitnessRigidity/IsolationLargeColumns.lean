import Mettapedia.Combinatorics.WitnessRigidity.IsolationPacking
import Mettapedia.Combinatorics.WitnessRigidity.LabelDeficit
import Mettapedia.Combinatorics.WitnessRigidity.IsolationSignatures

/-!
# Selective families need many large columns near the covering threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} {F : K → Finset Y} {a b u q : ℕ} {S T : Finset Y}

variable {P A B : Finset (Finset Y)} {C : Finset K}

variable [Fintype K] [Fintype Y] {r : ℕ}

theorem selective_count (h : IsolatesSmall F a) (hu : 4*u ≤ a) (q : ℕ) :
    ∃ p, 2 * Fintype.card Y ≤ 4*p + 2*(little F q).card + 2 + (little F q).card*q ∧
      p.choose u ≤ 2 ^ (big F q).card := by
  obtain ⟨P,hp,hh⟩ := low_pairs (F := F) (C := little F q) (q := q)
    (fun _ hj => mem_little.mp hj)
  exact ⟨P.card,hh,hp.choose h (by omega)⟩

theorem IsolatesSmall.large (h : IsolatesSmall F a) (hu : 4*u ≤ a)
    (hq : 16 ≤ q) (hy : 32 ≤ Fintype.card Y)
    (hk : 2 * (Fintype.card K * q) ≤ 3 * Fintype.card Y) :
    (Fintype.card Y / 16).choose u ≤ 2 ^ (big F q).card := by
  obtain ⟨p,hp,hh⟩ := selective_count h hu q
  have hc := Nat.mul_le_mul_right q (card_le_univ (little F q))
  have hl := Nat.mul_le_mul_left (little F q).card hq
  exact (Nat.choose_le_choose u (show Fintype.card Y / 16 ≤ p by omega)).trans hh

theorem IsolatesSmall.bits (h : IsolatesSmall F a) (hu : 4*u ≤ a)
    (hq : 16 ≤ q) (hy : 32 ≤ Fintype.card Y)
    (hk : 2 * (Fintype.card K * q) ≤ 3 * Fintype.card Y)
    (hr : 16 * (u * 2^r) ≤ Fintype.card Y) : r * u ≤ (big F q).card := by
  have he := (power_choose (show u * 2^r ≤ Fintype.card Y / 16 by omega)).trans
    (h.large hu hq hy hk)
  rw [← pow_mul] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

theorem selective_deficit (h : IsolatesSmall F a) (hu : 4*u ≤ a)
    (hq : 16 ≤ q) (hy : 32 ≤ Fintype.card Y)
    (hk : 2 * (Fintype.card K * q) ≤ 3 * Fintype.card Y)
    (hr : 16 * (u * 2^r) ≤ Fintype.card Y)
    (hn : ∀ d, ¬ Affordable F q (incident F d)) :
    6 * Fintype.card Y + (r * u) * q ≤ 6 * (Fintype.card K * q) :=
  (Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.bits hu hq hy hk hr)) _).trans (deficit hn)

theorem IsolatesSmall.discount (h : IsolatesSmall F a) (hu : 4*u ≤ a)
    (hq : 16 ≤ q) (hy : 32 ≤ Fintype.card Y)
    (hk : 2 * (Fintype.card K * q) ≤ 3 * Fintype.card Y)
    (hr : 16 * (u * 2^r) ≤ Fintype.card Y)
    (hc : 6 * (Fintype.card K * q) < 6 * Fintype.card Y + (r * u) * q) :
    ∃ d, Affordable F q (incident F d) :=
  by_contra (fun hn => hc.not_ge (selective_deficit h hu hq hy hk hr (not_exists.mp hn)))

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
