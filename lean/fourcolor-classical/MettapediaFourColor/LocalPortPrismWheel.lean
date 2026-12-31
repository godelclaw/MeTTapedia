import MettapediaFourColor.LocalPortPrismLaw

/-!
# A wheel that needs both rounds

Take the hexagon with one centre on the exterior side, all six
spokes and no chords. Start with the hub at zero. Around the ring
use the three nonzero colours twice. For any one difference the
two occurrences of that difference are connected through the hub.
The other four vertices are connected in adjacent pairs.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}

namespace Wheel
abbrev Site := Option (Fin 6)

def adj : Site → Site → Prop
  | none, none => False
  | some _, none => True
  | none, some _ => True
  | some i, some j => i+1 = j ∨ j+1 = i

def graph : SimpleGraph Site where
  Adj := adj
  symm := by
    constructor
    rintro (_|i) (_|j) <;> simp [adj,or_comm]
  loopless := by
    constructor
    rintro (_|i)
    · exact id
    exact (by decide : ∀ i : Fin 6, ¬ (i+1 = i ∨ i+1 = i)) i

def p0 : Site → Ink
  | none => 0
  | some i => ![axis,test,axis+test,axis,test,axis+test] i

def ring : Fin 6 → Site := some

theorem ok : Vertex.Proper graph p0 := by
  rintro (_|i) (_|j)
  · exact False.elim
  · exact (by decide +kernel : ∀ i, True → (0 : Ink) ≠ p0 (some i)) j
  · exact (by decide +kernel : ∀ i, True → p0 (some i) ≠ (0 : Ink)) i
  exact (by decide +kernel : ∀ i j, (i+1 = j ∨ j+1 = i) →
    p0 (some i) ≠ p0 (some j)) i j

theorem rim (i : Fin 6) : graph.Adj (ring i) (ring (i+1)) := .inl rfl

abbrev all (_ : Fin 6) := true

def paired (a : Ink) (f : Fin 6 → F2) :=
  if a = axis then f 0 = f 3 ∧ f 1 = f 2 ∧ f 4 = f 5
  else if a = test then f 1 = f 4 ∧ f 2 = f 3 ∧ f 5 = f 0
  else f 2 = f 5 ∧ f 3 = f 4 ∧ f 0 = f 1

theorem pairs {f : Site → F2} (nz : a ≠ 0) (flat : Flat graph p0 a f) :
    paired a (f ∘ ring) := by
  have pair (i j) (h : i+1 = j ∨ j+1 = i)
      (e : bit a (p0 (some i)) = bit a (p0 (some j))) : f (some i) = f (some j) :=
    flat (x := some i) (y := some j) h e
  have hub (i) (e : bit a (p0 (some i)) = bit a (p0 none)) : f (some i) = f none :=
    flat (x := some i) (y := none) trivial e
  have cases : a = axis ∨ a = test ∨ a = axis+test :=
    (show ∀ x : Ink, x ≠ 0 → x = axis ∨ x = test ∨ x = axis+test by decide +kernel) _ nz
  rcases cases with rfl|rfl|rfl
  · exact ⟨(hub 0 (by decide +kernel)).trans (hub 3 (by decide +kernel)).symm,
      pair 1 2 (by decide) (by decide +kernel),pair 4 5 (by decide) (by decide +kernel)⟩
  · exact ⟨(hub 1 (by decide +kernel)).trans (hub 4 (by decide +kernel)).symm,
      pair 2 3 (by decide) (by decide +kernel),pair 5 0 (by decide) (by decide +kernel)⟩
  exact ⟨(hub 2 (by decide +kernel)).trans (hub 5 (by decide +kernel)).symm,
    pair 3 4 (by decide) (by decide +kernel),pair 0 1 (by decide) (by decide +kernel)⟩

theorem start : (labels all (p0 ∘ ring)).sum = 0 := by decide +kernel

end Wheel

end
end FourColor.Augment.Local.Port.Dual.Prism
