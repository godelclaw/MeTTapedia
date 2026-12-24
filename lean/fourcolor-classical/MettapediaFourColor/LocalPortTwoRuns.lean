import MettapediaFourColor.LocalPortThread

/-!
# Colour paths with two fixed neighbours

An open interval carries an actual colour at every position, including
both endpoints. The join uses a single colour at the shared position.
Pairs of pentagons can separate any two different endpoints. One
hexagon between two such strings lets the two endpoints agree.
-/
namespace FourColor.Augment.Local.Port.Wheel.TwoRuns
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10

def Link (P : ℕ → Ink → Prop) (i j : ℕ) (u v : Ink) : Prop :=
  ∃ f : ℕ → Ink, f i = u ∧ f j = v ∧
    (∀ t, i ≤ t → t < j → f t ≠ f (t + 1)) ∧ ∀ t, i < t → t < j → P t (f t)

variable {P : ℕ → Ink → Prop} {i j k : ℕ} {a b c : Ink}

theorem Link.join (left : Link P i j a b) (right : Link P j k b c)
    (ij : i < j) (jk : j < k) (joint : P j b) : Link P i k a c := by
  obtain ⟨f,fi,fj,fe,fp⟩ := left
  obtain ⟨g,gj,gk,ge,gp⟩ := right
  let h (t) := if t ≤ j then f t else g t
  have l (t) (e : t ≤ j) : h t = f t := ite_eq_left e
  have r (t) (e : j ≤ t) : h t = g t := by
    rcases e.eq_or_lt with rfl|e
    · exact (l _ le_rfl).trans (fj.trans gj.symm)
    exact ite_eq_right e.not_ge
  refine ⟨h,(l _ ij.le).trans fi,(r _ jk.le).trans gk,?_,?_⟩
  · intro t it tk
    by_cases tj : t < j
    · rw [l _ tj.le, l _ tj]
      exact fe t it tj
    rw [r _ (by omega),r _ (by omega)]
    exact ge t (by omega) tk
  intro t it tk
  rcases lt_trichotomy t j with tj|rfl|jt
  · rw [l _ tj.le]
    exact fp t it tj
  · rw [l _ le_rfl,fj]
    exact joint
  rw [r _ jt.le]
  exact gp t jt tk

theorem pairs (r : ℕ) (w : ℕ → Ink) (hub : Ink)
    (stripe : ∀ t ≤ 2 * r, t % 2 = 0 → w t = hub) (diff : a ≠ b)
    (safe : ∀ t < 2 * r, ∀ x, x ≠ hub → x ≠ w t → x ≠ w (t + 1) → P (i + t + 1) x) :
    Link P i (i + 2 * r + 1) a b := by
  obtain ⟨f,z,last,edges⟩ := Thread.path (2 * r) w hub b a b stripe diff
    (fun _ => rfl) (fun h => by omega)
  let g (t : ℕ) := if t ≤ i + 2 * r then f (t-i) else b
  have L (t : ℕ) (h : t ≤ 2 * r) : g (i + t) = f t := by simp [g,h]
  have R : g (i + 2 * r + 1) = b := by simp [g]
  refine ⟨g,L 0 (Nat.zero_le _) |>.trans z,R,?_,?_⟩
  · intro t it tk
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le it
    by_cases hs : s = 2 * r
    · subst s
      rw [R,L _ le_rfl]
      exact last
    rw [add_assoc,L _ (by omega),L _ (by omega)]
    exact (edges s (by omega)).1
  intro t it tk
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ t from it)
  rw [show t = i + s + 1 by omega,add_assoc,L _ (by omega)]
  exact safe s (by omega) _ (edges s (by omega)).2.1 (edges s (by omega)).2.2.1
    (edges s (by omega)).2.2.2

theorem close {N : ℕ} (h : i < N) (f : ℕ → Ink)
    (fit : ∀ t ≤ i, P t (f t)) (apart : ∀ t < i, f t ≠ f (t + 1))
    (endpoints : Link P i N (f i) (f 0)) :
    ∃ x : ℕ → Ink, x N = x 0 ∧ ∀ t < N, P t (x t) ∧ x t ≠ x (t + 1) := by
  obtain ⟨g,gi,gn,ge,gp⟩ := endpoints
  let x (t) := if t ≤ i then f t else g t
  have l (t) (e : t ≤ i) : x t = f t := ite_eq_left e
  have r (t) (e : i ≤ t) : x t = g t := by
    rcases e.eq_or_lt with rfl|e
    · exact (l _ le_rfl).trans gi.symm
    exact ite_eq_right e.not_ge
  refine ⟨x,(r _ h.le).trans (gn.trans (l 0 (Nat.zero_le _)).symm),?_⟩
  intro t tn
  constructor
  · by_cases e : t ≤ i
    · rw [l _ e]
      exact fit t e
    rw [r _ (by omega)]
    exact gp t (by omega) tn
  by_cases e : t < i
  · rw [l _ e.le,l _ e]
    exact apart t e
  rw [r _ (by omega),r _ (by omega)]
  exact ge t (by omega) tn

end
end FourColor.Augment.Local.Port.Wheel.TwoRuns
