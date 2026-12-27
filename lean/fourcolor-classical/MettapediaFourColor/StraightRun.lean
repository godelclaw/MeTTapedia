import MettapediaFourColor.StraightStart

/-!
# Ruling out repeated flanks using only distances one and two
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

/-- Start at a five and follow a straight line of sixes to
another neighbour of the five. Require only short distance
tests on the cycle. An odd run continues straight at the end. -/
structure Run (G : SimpleGraph V) [G.LocallyFinite] (n : ℕ) (v : ℕ → V) : Prop where
  room : 4 ≤ n
  five : G.degree (v 0) = 5
  six : ∀ i < n, G.degree (v (i + 1)) = 6
  step : ∀ i < n, StraightAt G (v i) (v (i + 1)) (v (i + 2))
  close : G.Adj (v 0) (v (n + 1))
  simple : ∀ i j, i < j → j ≤ n + 1 → v i ≠ v j
  induced : ∀ i j, i + 1 < j → j ≤ n + 1 → j < i + n + 1 → ¬ G.Adj (v i) (v j)
  short : ∀ i j, i + 2 < j → j < i + n → j ≤ n + 1 →
    ∀ x, G.Adj (v i) x → G.Adj (v j) x → False
  endpt : n % 2 = 0 ∨ (G.degree (v (n + 1)) = 6 ∧
    StraightAt G (v 0) (v (n + 1)) (v n))

namespace Run
variable [G.LocallyFinite] {v : ℕ → V} (u : Run G n v)
include u

theorem inj {i j : ℕ} (a : i ≤ n + 1) (b : j ≤ n + 1) (e : v i = v j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (u.simple i j l b e).elim
  · exact l
  exact (u.simple j i l a e.symm).elim

theorem outside {i j : ℕ} (a : i ≤ n) (b : j ≤ n + 1)
    {x : V} (f : Flank G (v i) (v (i + 1)) x) : v j ≠ x := by
  have room := u.room
  rintro rfl
  rcases lt_trichotomy i j with l|l|l
  · by_cases s : j = i + 1
    · exact f.2.ne (congrArg v s.symm)
    by_cases t : j = i + n + 1
    · exact u.induced (i + 1) j (by omega) b (by omega) f.2
    exact u.induced i j (by omega) b (by omega) f.1
  · exact f.1.ne (congrArg v l)
  by_cases t : i + 1 = j + n + 1
  · exact u.induced j i (by omega) (by omega) (by omega) f.1.symm
  exact u.induced j (i + 1) (by omega) (by omega) (by omega) f.2.symm

theorem once {i j : ℕ} (_a : i ≤ n) (b : j ≤ n)
    {x : V} (f : Flank G (v i) (v (i + 1)) x)
    (g : Flank G (v j) (v (j + 1)) x) (lt : i < j) : False := by
  have room := u.room
  by_cases t : j = i + 1
  · subst j
    exact f.2.ne ((u.step i (by omega)).unique x f.1 g.2).symm
  by_cases h : j + 1 < i + n
  · exact u.short i (j + 1) (by omega) h (by omega) _ f.1 g.2
  by_cases d : j < i + n
  · exact u.short i j (by omega) d (by omega) _ f.1 g.1
  exact u.short (i + 1) j (by omega) (by omega) (by omega) _ f.2 g.1

theorem exclusive {i j : ℕ} (a : i ≤ n) (b : j ≤ n) {x : V}
    (f : x = v i ∨ Flank G (v i) (v (i + 1)) x)
    (g : x = v j ∨ Flank G (v j) (v (j + 1)) x) : i = j := by
  rcases f with p|p <;> rcases g with q|q
  · exact u.inj (by omega) (by omega) (p.symm.trans q)
  · exact (u.outside b (by omega : i ≤ n + 1) q p.symm).elim
  · exact (u.outside a (by omega : j ≤ n + 1) p q.symm).elim
  rcases lt_trichotomy i j with d|d|d
  · exact (u.once a b p q d).elim
  · exact d
  exact (u.once b a q p d).elim

end Run

end
end FourColor.Augment.Local.Straight
