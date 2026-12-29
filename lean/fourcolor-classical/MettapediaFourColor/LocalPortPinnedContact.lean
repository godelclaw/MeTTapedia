import MettapediaFourColor.LocalPortPinnedSquare

/-!
# A third connection is forced on both opposing paths at the same opening
-/
namespace FourColor.Augment.Local.Port.Vertex.Pinned
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

open Vertex.Exchange.Star.Double
variable {x : W}

theorem anchor_hue {i : Fin 6} (c : p x = ink 3) (word : p ∘ z = doubleWord)
    (r : (chains H p (ink 3)).Reachable (z i) x) :
    ∃ j, H.Adj x j ∧ p j = 0 := by
  rw [reachable_iff_reflTransGen] at r
  cases r with
  | refl =>
    have e : p (z i) = doubleWord i := congrFun word i
    exact ((show ∀ i, doubleWord i ≠ ink 3 by decide +kernel) i (e.symm.trans c)).elim
  | @tail j _ _ e =>
    have h := e.2
    rw [c] at h
    exact ⟨j,e.1.symm,(show ∀ v : Ink, v+ink 3 = ink 3 → v = 0 by decide +kernel) _ h⟩

/-- All five neighbours are in the original field on the actual exterior. -/
theorem counts (word : p ∘ z = doubleWord) (guard : Guard H p z x) :
    p x = ink 3 ∧ (∀ i, z i ≠ x) ∧ (∃ j, H.Adj x j ∧ p j = 0) ∧
    PairAt H p x (ink 1) ∧ PairAt H p x (ink 2) := by
  refine ⟨guard.1,?_,?_,guard.2.1⟩
  · intro j eq
    have e : p (z j) = doubleWord j := congrFun word j
    rw [eq,guard.1] at e
    exact (show ∀ i, ink 3 ≠ doubleWord i by decide +kernel) j e
  exact guard.2.2.elim (anchor_hue guard.1 word) (anchor_hue guard.1 word)

def Joint (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  Blocks H p z ∧ Cube.Linked H (mirror H p z) z ∧
  ∀ K L R S, Joins H p z 1 K → Joins H p z 2 L →
    Joins H (mirror H p z) z 1 R → Joins H (mirror H p z) z 2 S →
    Shared H p z K L ∨ Shared H p z R S ∨ Square H p z K L R S

theorem locked (disk : Divides H z) (ok : Vertex.Proper H p) (word : p ∘ z = doubleWord)
    (no : ¬ Escape H p z) : Joint H p z := by
  have b : Blocks H p z := by
    by_contra miss
    exact no (escape disk ok word miss)
  refine ⟨b,?_,fun _ _ _ _ => square disk word⟩
  by_contra miss
  obtain ⟨q,⟨a,nz,i,rfl⟩,done⟩ := Cube.direct (at_rim word) miss
  refine no ⟨_,⟨_,a,_,mirrored ok z,nz,Vertex.flip_proper (mirrored ok z).2.1,?_⟩,done⟩
  intro v
  unfold flip
  split <;> simp

theorem must (b : Blocks H p z) : ∃ v, Guard H p z v := by
  obtain ⟨v,_,hit⟩ := b.2 1 (.inl rfl) _ (join b.1 (.inl rfl))
  exact ⟨v,hit⟩

/-- In a two-round obstruction with at most one guard, there is a *single*
vertex on every path of either original colour pair. -/
theorem unique_barrier (b : Blocks H p z)
    (u : ∀ i j, Guard H p z i → Guard H p z j → i = j) :
    ∃ v, Guard H p z v ∧ ∀ i, i = 1 ∨ i = 2 →
      ∀ K, Joins H p z i K → K.Reachable (z i) v := by
  obtain ⟨v,hit⟩ := must b
  refine ⟨v,hit,?_⟩
  intro i pos K route
  obtain ⟨x,path,good⟩ := b.2 i pos _ route
  rwa [u v x hit good]

end
end FourColor.Augment.Local.Port.Vertex.Pinned
