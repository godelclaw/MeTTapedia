import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthBound

/-!
# Two separation properties that survive an exponential increase in the number of games
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
abbrev Letter (m : ℕ) := Fin m × Bool

structure Family (m d : ℕ) where
  play : Letter m → Game
  bound : ∀ i, Within d (play i)
  localTest : ∀ i p, (play i).guarantees p ↔ majority p
  /-- All other games are below some common upper bound that excludes this game. -/
  above : ∀ i, ∃ u, (¬ play i ≤ u) ∧ ∀ j, j ≠ i → play j ≤ u
  /-- Some pair of games has a common lower bound that escapes this game. -/
  below : ∀ i, ∃ l, (¬ l ≤ play i) ∧ ∃ j, ∀ b, l ≤ play (j,b)

namespace Family
variable (a : Family m d)

theorem avoid {I : Type} {h : Nonempty I} (w : I → Letter m) (i : Letter m)
    (hu : a.play i ≤ choose h (fun j => a.play (w j))) :
    ∃ j, w j = i := by
  by_contra hn
  obtain ⟨u,hx,he⟩ := a.above i
  exact hx (hu.trans (choose_le.mpr fun j => he _ (fun hh => hn ⟨j,hh⟩)))

def block (a : Family (m+1) d) (x : Fin (m+1) → Bool) : Game :=
  choose (I := Fin (m+1)) inferInstance (fun i => a.play (i,x i))

variable (b : Family (m+1) d)

theorem block_le {x y : Fin (m+1) → Bool} (h : b.block x ≤ b.block y) : x = y := by
  funext i
  have he := choose_le.mp h i
  obtain ⟨j,hj⟩ := b.avoid (h := inferInstance) (fun j => (j,y j)) (i,x i) he
  obtain ⟨rfl,he⟩ := Prod.mk.inj hj
  exact he.symm

theorem block_above (i : Fin (m+1)) (v : Bool) :
    ∃ u, (∀ x, x i = v → ¬b.block x ≤ u) ∧ ∀ x, x i ≠ v → b.block x ≤ u := by
  obtain ⟨u,hx,he⟩ := b.above (i,v)
  refine ⟨u,?_,?_⟩
  · intro x hi h
    have hh := choose_le.mp h i
    rw [hi] at hh
    exact hx hh
  intro x hi
  apply choose_le.mpr
  intro j
  apply he
  intro eq
  obtain ⟨rfl,hj⟩ := Prod.mk.inj eq
  exact hi hj

end Family

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
