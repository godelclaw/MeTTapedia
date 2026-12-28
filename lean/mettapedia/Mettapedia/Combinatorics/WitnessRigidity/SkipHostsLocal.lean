import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsSwitch

/-!
# Bounding all internal port counts on one fixed vertex set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


variable [Fintype V] {σ : Wiring V} {U : Finset (Vertex V)} {s k : ℕ}

omit [Fintype V] in
theorem union_bound [DecidableEq A] {B : Type*} (X : Finset B) (f : B → Finset A)
    {d y : ℕ} (h : ∀ u ∈ X, (f u).card * d ≤ y) :
    (X.biUnion f).card * d ≤ X.card * y := by
  refine (Nat.mul_le_mul_right d card_biUnion_le).trans ?_
  rw [sum_mul]
  exact (sum_le_sum h).trans_eq (by simp)

def excess (s : ℕ) := s / 20000 + 1
def cutoff (s : ℕ) := s + excess s

def violates (U : Finset (Vertex V)) :=
  univ.filter fun σ : Wiring V => cutoff U.card ≤ (internal σ U).card

theorem violates_sub (U : Finset (Vertex V)) :
    violates U ⊆ ((slots U.toLeft).powersetCard (cutoff U.card)).biUnion
      fun S => insidePerms S (slots U.toRight) := by
  intro σ h
  obtain ⟨S,hs,hh⟩ := exists_subset_card_eq (mem_filter.mp h).2
  exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),hh⟩,
    mem_filter.mpr ⟨mem_univ _,fun _ hi => (mem_filter.mp (hs hi)).2⟩⟩

theorem estimate (S : Finset (Slot V)) (T : Finset V) {s : ℕ}
    (hl : 2 * S.card ≤ Fintype.card V * 100) (ht : T.card ≤ s) :
    (insidePerms S (slots T)).card * (Fintype.card V)^S.card ≤
      Fintype.card (Wiring V) * (2*s)^S.card := by
  have he : Fintype.card (Slot V) = Fintype.card V * 100 := by simp [Slot,Port]
  have hu := inside_estimate S (slots T) (by rw [he]; exact hl)
  rw [slot_count,he,show 2 * (100 * T.card) = (2 * T.card) * 100 by ring,
    mul_pow,mul_pow,← Nat.mul_assoc,← Nat.mul_assoc] at hu
  have hd := Nat.le_of_mul_le_mul_right hu (by positivity)
  exact hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem violates_bound (U : Finset (Vertex V)) (hs : 2 * U.card ≤ Fintype.card V) :
    (violates U).card * (Fintype.card V)^cutoff U.card ≤
      2^(100 * U.card) * (Fintype.card (Wiring V) * (2 * U.card)^cutoff U.card) := by
  let X := (slots U.toLeft).powersetCard (cutoff U.card)
  have hc : U.toLeft.card + U.toRight.card = U.card := card_toLeft_add_card_toRight
  have hh : X.card ≤ 2^(100 * U.card) := by
    rw [show X.card = _ from card_powersetCard _ _,slot_count]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Nat.mul_le_mul_right _ (card_le_card (violates_sub U))).trans ?_
  refine (union_bound X (fun S => insidePerms S (slots U.toRight))
    (y := Fintype.card (Wiring V) * (2 * U.card)^cutoff U.card) ?_).trans
    (Nat.mul_le_mul_right _ hh)
  intro S hS
  obtain ⟨hu,he⟩ := mem_powersetCard.mp hS
  have hl := card_le_card hu
  rw [slot_count] at hl
  rw [← he]
  exact estimate S U.toRight (by omega) (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
