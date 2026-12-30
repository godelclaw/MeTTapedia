import MettapediaFourColor.LocalPortPulseSurplus

/-!
# A second parity from the order A, C, B, D
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Pulse
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e f : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}
  {X : W → Prop} {C : Set W} {E : Finset G.Dart}

variable [Fintype W]

def rank (a b c : Ink) (k : Ink) : ℕ :=
  if k = a then 0 else if k = c then 1 else if k = b then 2 else 3

def mark (a b c k : Ink) := rank a b c k % 2 = 1

def front (a b c : Ink) (p : W → Ink) (d : G.Dart) :=
  rank a b c (p d.snd) < rank a b c (p d.fst)

def score (E : Finset G.Dart) (x : W) (p : W → Ink) (a b c : Ink) :=
  (vertices (fun i => i ≠ x ∧ mark a b c (p i))).card +
  (E.filter (front a b c p)).card

omit [Fintype W] in
theorem exclusive {U : Type} (s : Finset U) (l r h : U → Prop)
    [DecidablePred l] [DecidablePred r] [DecidablePred h]
    (t : ∀ i ∈ s, h i ↔ ¬ (l i ↔ r i)) :
    ((s.filter l).card + (s.filter r).card) % 2 = (s.filter h).card % 2 := by
  have two : (s.filter l).card + (s.filter r).card =
      (s.filter h).card + 2 * (s.filter (fun i => l i ∧ r i)).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [t i hi]
    by_cases a : l i <;> by_cases b : r i <;> simp [a,b]
  omega

omit [Fintype W] in
theorem paired (m : Names a b c d) (pair : (e = a ∧ f = c) ∨ (e = b ∧ f = d)) :
    rank a b c f = rank a b c e + 1 := by
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [rank,m.ab.symm,m.ac.symm,m.ad.symm,m.bc,m.bd.symm,m.cd.symm]

omit [Fintype W] in
theorem increasing (m : Names a b c d) {u v : Ink} :
    rank a b c u = rank a b c v ↔ u = v := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  rcases m.cover u with e|e|e|e <;> rcases m.cover v with f|f|f|f <;>
    simp_all [rank,m.ab.symm,m.ac.symm,m.ad.symm,m.bc,m.bd.symm,m.cd.symm]

omit [Fintype W] in
theorem change_mark (m : Names a b c d) (pair : (e = a ∧ f = c) ∨ (e = b ∧ f = d))
    {u : Ink} (k : u = e ∨ u = f) :
    ¬ (mark a b c u ↔ mark a b c (Equiv.swap e f u)) := by
  have g := paired m pair
  unfold mark
  rcases k with rfl|rfl
  · rw [Equiv.swap_apply_left]
    omega
  rw [Equiv.swap_apply_right]
  omega

omit [Fintype W] in
theorem same_side (m : Names a b c d) (pair : (e = a ∧ f = c) ∨ (e = b ∧ f = d))
    {u v : Ink} (k : u = e ∨ u = f) (j : v ≠ e) (l : v ≠ f) :
    (rank a b c u < rank a b c v ↔ rank a b c (Equiv.swap e f u) < rank a b c v) ∧
    (rank a b c v < rank a b c u ↔ rank a b c v < rank a b c (Equiv.swap e f u)) := by
  have h := (increasing m).not.mpr j
  have r := (increasing m).not.mpr l
  have g := paired m pair
  rcases k with rfl|rfl
  · rw [Equiv.swap_apply_left]
    omega
  rw [Equiv.swap_apply_right]
  omega


end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
