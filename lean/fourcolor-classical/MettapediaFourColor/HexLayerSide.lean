import MettapediaFourColor.HexEarDetect

/-!
# Contacts on the first interior layer of a six-cycle
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation Region RimWord RingCut HexEar
variable {W : Type} {H : SimpleGraph W} {A B : Set W} {z y : Fin 6 → W} {v u : W}
  {ρ : Data H}

/-- Vertex y i is on the interior triangle just before z i. -/
structure Strip (H : SimpleGraph W) (A B : Set W) (z y : Fin 6 → W) : Prop where
  cut : Fence H A B z
  inside : ∀ i, y i ∈ A
  hits : ∀ i j, H.Adj (z j) (y i) ↔ j = i ∨ i = j + 1

/-- At most two neighbours on the chosen side of the rim. -/
def Thin (H : SimpleGraph W) (A : Set W) (v : W) :=
  ∀ ⦃a b c⦄, a ∈ near H A v → b ∈ near H A v → c ∈ near H A v →
    a ≠ b → c = a ∨ c = b

variable (s : Strip H A B z y)
include s

theorem Strip.left (i) : H.Adj (z i) (y i) := (s.hits i i).mpr (.inl rfl)

theorem Strip.right (i) : H.Adj (z i) (y (i + 1)) := (s.hits _ i).mpr (.inr rfl)

theorem Strip.across (i j) : z i ≠ y j :=
  fun h => (s.cut.outside i).1 (h.symm ▸ s.inside j)

theorem Strip.dist : Function.Injective y := by
  intro i j h
  have a := (s.hits j i).mp (h ▸ s.left i)
  have b := (s.hits i j).mp (h.symm ▸ s.left j)
  exact (show ∀ i j : Fin 6, (i = j ∨ j = i + 1) → (j = i ∨ i = j + 1) → i = j by
    decide +kernel) i j a b

theorem Strip.only {i} (t : Thin H A (z i)) (m : v ∈ A) (e : H.Adj (z i) v) :
    v = y i ∨ v = y (i + 1) :=
  t ⟨s.inside _,s.left i⟩ ⟨s.inside _,s.right i⟩ ⟨m,e⟩
    (s.dist.ne ((show ∀ i : Fin 6, i ≠ i + 1 by decide +kernel) i))

theorem Strip.join {i} (r : Ribbon H A z) (t : Thin H A (z i)) :
    H.Adj (y i) (y (i + 1)) := by
  obtain ⟨v,g,e⟩ := (r.arc i).edge ⟨s.inside i,s.left i⟩ ⟨s.inside _,s.right i⟩
    (s.dist.ne ((show ∀ i : Fin 6, i ≠ i + 1 by decide +kernel) i))
  rwa [(s.only t g.1 g.2).resolve_left e.ne.symm] at e

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
