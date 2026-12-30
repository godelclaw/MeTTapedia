import MettapediaFourColor.HexTurnIncidence
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Odd sets in a trivalent network with no bridges
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

/-- Three ports per cell. Parallel connections keep their separate ports.
The last clause exhibits an even circuit system through any prescribed port. -/
structure Wiring (J : Type) where
  mate : J × Fin 3 → J × Fin 3
  twice : Function.Involutive mate
  apart : ∀ t, (mate t).1 ≠ t.1
  covered : ∀ t, ∃ d : J × Fin 3 → F2, d t = 1 ∧
    (∀ e, d (mate e) = d e) ∧ ∀ j, ∑ k, d (j,k) = 0

variable {J : Type} (w : Wiring J)

def graph : SimpleGraph J where
  Adj i j := ∃ k, (w.mate (i,k)).1 = j
  symm := by
    constructor
    rintro i j ⟨k,rfl⟩
    exact ⟨(w.mate (i,k)).2,congrArg Prod.fst (w.twice (i,k))⟩
  loopless := by
    constructor
    rintro i ⟨k,h⟩
    exact w.apart (i,k) h

def exits (s : Finset J) : Finset (J × Fin 3) :=
  (s ×ˢ univ).filter fun e => (w.mate e).1 ∉ s

theorem mem_exits (s : Finset J) (e : J × Fin 3) :
    e ∈ exits w s ↔ e.1 ∈ s ∧ (w.mate e).1 ∉ s := by
  simp [exits]

/-- Every internal contribution has its mate, leaving the cut sum. -/
theorem cancel (s : Finset J) (d : J × Fin 3 → F2)
    (same : ∀ t, d (w.mate t) = d t) :
    ∑ t ∈ exits w s, d t = ∑ t ∈ s ×ˢ univ, d t := by
  have z : ∑ t ∈ (s ×ˢ univ).filter (fun t => (w.mate t).1 ∈ s), d t = 0 := by
    apply sum_involution (fun t _ => w.mate t)
    · intro t _
      rw [same,zmod2_add_self]
    · exact fun t _ _ eq => w.apart t (congrArg Prod.fst eq)
    · intro t ht
      simp only [mem_filter,mem_product,mem_univ,and_true,w.twice t] at ht ⊢
      exact ht.symm
    · exact fun _ _ => w.twice _
  have both := sum_filter_add_sum_filter_not (s ×ˢ univ) (fun t => (w.mate t).1 ∈ s) d
  rwa [z,zero_add] at both

/-- An odd collection has an odd number of exits, and a single exit
would be crossed just once by one of the circuits. -/
theorem three (s : Finset J) (odd : Odd s.card) : 3 ≤ (exits w s).card := by
  have p := cancel w s (fun _ => 1) (fun _ => rfl)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,card_product,card_univ,Fintype.card_fin] at p
  have a : Odd (exits w s).card := by
    have mul := odd.mul (by decide : Odd (3 : ℕ))
    have no : ((s.card * 3 : ℕ) : F2) ≠ 0 :=
      fun z => (Nat.not_even_iff_odd.mpr mul)
        (even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp z))
    apply Nat.not_even_iff_odd.mp
    intro h
    exact no (p.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp h)))
  by_contra! h
  rw [Nat.odd_iff] at a
  obtain ⟨e,he⟩ := card_eq_one.mp (show (exits w s).card = 1 by omega)
  obtain ⟨d,x,same,closed⟩ := w.covered e
  have r := cancel w s d same
  rw [he,sum_singleton,x,sum_product] at r
  simp only [closed,sum_const_zero,one_ne_zero] at r

end
end FourColor.HexTurn.Net
