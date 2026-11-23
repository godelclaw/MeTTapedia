import MettapediaFourColor.TwoTipOuterRuns
import MettapediaFourColor.TwoTipRimContactSeparation

/-!
# Distinct extras force a simple outer boundary

A shortest colliding arc cannot pair its inner neighbours. Its repeated
vertex is therefore an ordinary/extra collision with a one-turn corner
on the arc and paired outer neighbours. The arc has length three, four
or five. Its first or last corner is ordinary, with enough room for
the short-lobe argument even when the second extra is inside the arc.
In the length-five case
the paired outer neighbours are a second shortest collision and consume
the other extra. The actual short-lobe obstruction rules out each arc.
-/
namespace FourColor.TwoTipOuterSeparation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open TwoTipOuterIncidence (circuit slot kIndex tip extraAt)
open TwoTipOuterRuns (ordinary closing_corner ordinary_turn)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

local notation "P" => circuit N

private theorem short_arc : ∀ a b : Fin 12, a ≠ b → ∃ m : Fin 7, 0 < m.val ∧
    (b = a + (m.val : Fin 12) ∨ a = b + (m.val : Fin 12)) := by decide +kernel

private theorem nonzero_arc : ∀ a m : Fin 12, m ≠ 0 → a ≠ a + m := by decide +kernel

private theorem atThree : ∀ (k : Fin 5) (a : Fin 12),
    ¬ ((slot k a).isLeft = true ↔ (slot k (a + 3)).isLeft = true) →
    (slot k (a + 1)).isLeft = true ∨ (slot k (a + 2)).isLeft = true := by decide +kernel

private theorem atFour : ∀ (k : Fin 5) (a : Fin 12),
    ¬ ((slot k a).isLeft = true ↔ (slot k (a + 4)).isLeft = true) →
    (slot k (a + 1)).isLeft = true ∧ (slot k (a + 3)).isLeft = true := by decide +kernel

private theorem atFive : ∀ (k : Fin 5) (a : Fin 12),
    ¬ ((slot k a).isLeft = true ↔ (slot k (a + 5)).isLeft = true) →
    ¬ ((slot k (a + 6)).isLeft = true ↔ (slot k (a - 1)).isLeft = true) →
    (slot k (a + 1)).isLeft = true ∧ (slot k (a + 2)).isLeft = true ∧
    (slot k (a + 3)).isLeft = true ∧ (slot k (a + 4)).isLeft = true := by decide +kernel

private theorem minimal_arc (fails : ¬ Function.Injective P) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 6 ∧ (∃ a : Fin 12, P a = P (a + (m : Fin 12))) ∧
      ∀ t : ℕ, 0 < t → t < m → ∀ b : Fin 12, P b ≠ P (b + (t : Fin 12)) := by
  have existsArc : ∃ m : ℕ, 0 < m ∧ m ≤ 6 ∧ ∃ a : Fin 12, P a = P (a + (m : Fin 12)) := by
    obtain ⟨a,b,same,neq⟩ := Function.not_injective_iff.mp fails
    obtain ⟨m,pos,h⟩ := short_arc a b neq
    refine ⟨m.val,pos,by have := m.isLt; omega,?_⟩
    rcases h with h | h
    · exact ⟨a,by rwa [← h]⟩
    · exact ⟨b,by rw [← h]; exact same.symm⟩
  obtain ⟨pos,bound,⟨a,same⟩⟩ := Nat.find_spec existsArc
  have shorter (t : ℕ) (positive : 0 < t) (lt : t < Nat.find existsArc) (b : Fin 12) :
      P b ≠ P (b + (t : Fin 12)) := by
    intro atB
    exact Nat.find_min existsArc lt ⟨positive,by omega,b,atB⟩
  refine ⟨Nat.find existsArc,?_,bound,⟨a,same⟩,shorter⟩
  by_contra! small
  rcases (show Nat.find existsArc = 1 ∨ Nat.find existsArc = 2 by omega) with one | two
  · rw [one] at same
    exact (TwoTipOuterIncidence.circuit_edges N a).ne same
  · rw [two] at same
    have endPoint : (a + 1) + 1 = a + (2:Fin 12) :=
      (by decide +kernel : ∀ i : Fin 12, (i + 1) + 1 = i + 2) a
    exact TwoTipOuterRuns.no_return_two N (a + 1) (by
      rw [endPoint,add_sub_cancel_right]; exact same.symm)

private theorem inner_index (a : Fin 12) (m : ℕ) (lower : 3 ≤ m) (upper : m ≤ 6) :
    (a + 1) + ((m - 2 : ℕ) : Fin 12) = (a + (m : Fin 12)) - 1 := by
  rcases (show m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with rfl | rfl | rfl | rfl
  · exact (by decide +kernel : ∀ i : Fin 12, (i + 1) + 1 = (i + 3) - 1) a
  · exact (by decide +kernel : ∀ i : Fin 12, (i + 1) + 2 = (i + 4) - 1) a
  · exact (by decide +kernel : ∀ i : Fin 12, (i + 1) + 3 = (i + 5) - 1) a
  · exact (by decide +kernel : ∀ i : Fin 12, (i + 1) + 4 = (i + 6) - 1) a

private theorem arc_nonzero (m : ℕ) (lower : 3 ≤ m) (upper : m ≤ 6) :
    (m : Fin 12) ≠ 0 := by
  have small : m < 12 := by omega
  intro zero
  have value := congrArg Fin.val zero
  change m % 12 = 0 at value
  rw [Nat.mod_eq_of_lt small] at value
  omega

set_option maxHeartbeats 700000 in
-- The lobe endpoints retain the full original rotation and finite graph degrees.
theorem injective_of_distinct
    (distinct : extraAt N 0 ≠ extraAt N (tip N)) : Function.Injective P := by
  by_contra fails
  obtain ⟨m,lower,upper,⟨a,same⟩,shorter⟩ := minimal_arc N fails
  have inner : P (a + 1) ≠ P ((a + (m : Fin 12)) - 1) := by
    rw [← inner_index a m lower upper]
    exact shorter (m - 2) (by omega) (by omega) (a + 1)
  obtain ⟨outer,mixed,turn⟩ := closing_corner N a (a + (m : Fin 12))
    (nonzero_arc a (m : Fin 12) (arc_nonzero m lower upper)) same distinct inner
  have small : m ≤ 5 := by
    by_contra! large
    have six : m = 6 := by omega
    rw [six] at outer
    have inverse : ((a + 6) + 1) + 4 = a - 1 :=
      (by decide +kernel : ∀ i : Fin 12, ((i + 6) + 1) + 4 = i - 1) a
    exact shorter 4 (by decide) (by omega) ((a + 6) + 1) (inverse.symm ▸ outer.symm)
  have tri := TwoTipFourRecognition.triangular N
  have minimum (v : V) (off : v ≠ N.d.fst) : 5 ≤ G.degree v := by
    rcases N.profile v off with five | six <;> omega
  have lowerAt (i : Fin 12) : 5 ≤ G.degree (P i) := by
    rcases TwoTipOuterRuns.degree N i with five | six <;> omega
  have reads (j : Fin 12) (regular : ordinary N (a + j)) :
      ShortOuterLobe.Turn N.rotation 3 (P (a + j)) (P (a + (j + 1))) (P (a + (j - 1))) := by
    have step := ordinary_turn N (a + j) regular
    rwa [add_assoc,add_sub_assoc] at step
  rcases (show m = 3 ∨ m = 4 ∨ m = 5 by omega) with rfl | rfl | rfl
  · have last : (a + 3) - 1 = a + 2 :=
      (by decide +kernel : ∀ i : Fin 12, (i + 3) - 1 = i + 2) a
    change ShortOuterLobe.Turn N.rotation 1 (P a) (P ((a + 3) - 1)) (P (a + 1)) at turn
    rw [last] at turn
    rcases atThree (kIndex N) a mixed with regular | regular
    · have step := reads 1 regular
      change ShortOuterLobe.Turn N.rotation 3 (P (a + 1)) (P (a + 2)) (P (a + 0)) at step
      rw [add_zero] at step
      exact ShortOuterLobe.triangle N.rotation N.sphere.cyclic tri turn step (lowerAt (a + 1))
    · have step := reads 2 regular
      change ShortOuterLobe.Turn N.rotation 3 (P (a + 2)) (P (a + 3)) (P (a + 1)) at step
      change P a = P (a + 3) at same
      rw [← same] at step
      exact ShortOuterLobe.triangle_of_last N.rotation N.sphere.cyclic tri turn step
        (lowerAt (a + 2))
  · obtain ⟨regularA,regularC⟩ := atFour (kIndex N) a mixed
    have stepA := reads 1 regularA
    have stepB := TwoTipOuterRuns.turns N (a + 2)
    have middle : TwoTipOuterRuns.gap N (a + 2) ≤ 3 := by
      rcases TwoTipOuterRuns.gap_domain N (a + 2) with h | h <;> omega
    rw [add_assoc,add_sub_assoc] at stepB
    change ShortOuterLobe.Turn N.rotation _ (P (a + 2)) (P (a + 3)) (P (a + 1)) at stepB
    have stepC := reads 3 regularC
    change ShortOuterLobe.Turn N.rotation 3 (P (a + 1)) (P (a + 2)) (P (a + 0)) at stepA
    rw [add_zero] at stepA
    change ShortOuterLobe.Turn N.rotation 3 (P (a + 3)) (P (a + 4)) (P (a + 2)) at stepC
    change P a = P (a + 4) at same
    rw [← same] at stepC
    have last : (a + 4) - 1 = a + 3 := (by decide +kernel : ∀ i : Fin 12, (i + 4) - 1 = i + 3) a
    change ShortOuterLobe.Turn N.rotation 1 (P a) (P ((a + 4) - 1)) (P (a + 1)) at turn
    rw [last] at turn
    exact ShortOuterLobe.quadrilateral_of_middle N.rotation N.sphere.cyclic tri
      turn stepA stepB stepC middle minimum
      (fun _ edge => TwoTipOuterRuns.away N (a + 1) edge)
      (TwoTipOuterRuns.degree N _) (lowerAt (a + 2)) (TwoTipOuterRuns.degree N _)
  · have first : (a + 5) + 1 = a + 6 := (by decide +kernel : ∀ i : Fin 12, (i + 5) + 1 = i + 6) a
    have last : (a + 6) + 5 = a - 1 := (by decide +kernel : ∀ i : Fin 12, (i + 6) + 5 = i - 1) a
    have separated : a + 6 ≠ a - 1 := (by decide +kernel : ∀ i : Fin 12, i + 6 ≠ i - 1) a
    have inwards : P ((a + 6) + 1) ≠ P ((a - 1) - 1) := by
      have opp : ((a + 6) + 1) + 3 = ((a + 6) + 5) - 1 :=
        inner_index (a + 6) 5 (by decide) (by decide)
      rw [last] at opp
      rw [← opp]
      exact shorter 3 (by decide) (by decide) ((a + 6) + 1)
    change P (a - 1) = P ((a + 5) + 1) at outer
    rw [first] at outer
    have other := (closing_corner N (a + 6) (a - 1) separated outer.symm distinct inwards).2.1
    obtain ⟨regularA,regularB,regularC,regularD⟩ := atFive (kIndex N) a mixed other
    have stepA := reads 1 regularA
    have stepB := reads 2 regularB
    have stepC := reads 3 regularC
    have stepD := reads 4 regularD
    change ShortOuterLobe.Turn N.rotation 3 (P (a + 1)) (P (a + 2)) (P (a + 0)) at stepA
    rw [add_zero] at stepA
    change ShortOuterLobe.Turn N.rotation 3 (P (a + 4)) (P (a + 5)) (P (a + 3)) at stepD
    change P a = P (a + 5) at same
    rw [← same] at stepD
    have prev : (a + 5) - 1 = a + 4 := (by decide +kernel : ∀ i : Fin 12, (i + 5) - 1 = i + 4) a
    change ShortOuterLobe.Turn N.rotation 1 (P a) (P ((a + 5) - 1)) (P (a + 1)) at turn
    rw [prev] at turn
    have bc : P (a + 2) ≠ P (a + 3) := by
      have next : (a + 2) + 1 = a + 3 := (by decide +kernel : ∀ i : Fin 12, (i + 2) + 1 = i + 3) a
      rw [← next]
      exact (TwoTipOuterIncidence.circuit_edges N (a + 2)).ne
    have away (v : V) (edge : G.Adj (P (a + 1)) v ∨ G.Adj (P (a + 2)) v ∨
        G.Adj (P (a + 3)) v ∨ G.Adj (P (a + 4)) v) : v ≠ N.d.fst := by
      rcases edge with edge | edge | edge | edge
      all_goals exact TwoTipOuterRuns.away N _ edge
    exact ShortOuterLobe.pentagon N.rotation N.sphere.cyclic tri turn stepA stepB stepC stepD bc
      N.profile away (TwoTipOuterRuns.degree N _) (TwoTipOuterRuns.degree N _)
      (TwoTipOuterRuns.degree N _) (TwoTipOuterRuns.degree N _)

theorem injective (_positive : 1 ≤ N.k) (_proper : N.k ≤ 3)
    (distinct : extraAt N 0 ≠ extraAt N (tip N)) : Function.Injective P :=
  injective_of_distinct N distinct

theorem no_four_of_distinct
    (distinct : extraAt N 0 ≠ extraAt N (tip N)) : TwoTipHatChordSupply.NoFour N :=
  TwoTipRimContactSeparation.noFour_of_injective N (injective_of_distinct N distinct)

theorem no_four (_positive : 1 ≤ N.k) (_proper : N.k ≤ 3)
    (distinct : extraAt N 0 ≠ extraAt N (tip N)) : TwoTipHatChordSupply.NoFour N :=
  no_four_of_distinct N distinct

theorem distinct_of_adjacent (adjacent : N.k = 0 ∨ N.k = 4) :
    extraAt N 0 ≠ extraAt N (tip N) := by
  intro same
  have index : (kIndex N).val = 0 ∨ (kIndex N).val = 4 := adjacent
  have read₀ : P 0 = extraAt N 0 := by
    change TwoTipOuterIncidence.label N (slot (kIndex N) 0) = _
    simp [slot,TwoTipOuterIncidence.label]
  rcases index with first | last
  · have k : kIndex N = 0 := Fin.ext first
    have read₂ : P 2 = extraAt N (tip N) := by
      change TwoTipOuterIncidence.label N (slot (kIndex N) 2) = _
      rw [k]
      rfl
    exact TwoTipOuterRuns.no_return_two N 1 (read₂.trans (same.symm.trans read₀.symm))
  · have k : kIndex N = 4 := Fin.ext last
    have read₁₀ : P 10 = extraAt N (tip N) := by
      change TwoTipOuterIncidence.label N (slot (kIndex N) 10) = _
      rw [k]
      rfl
    exact TwoTipOuterRuns.no_return_two N 11 (read₀.trans (same.trans read₁₀.symm))

end
end FourColor.TwoTipOuterSeparation
