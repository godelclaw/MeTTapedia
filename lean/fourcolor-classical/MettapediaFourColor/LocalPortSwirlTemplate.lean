import MettapediaFourColor.LocalPortSwirlStrict

/-!
# Transferring the repair through an arbitrary continuation of the cap
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Port.Dual Binary.Restore
open Tally.Triad.Strand
namespace Fork

variable {W : Type} {G : SimpleGraph W} {x i j : W} {φ : W → Pt} {P : Time → W → Ink}

def repaint (φ : W → Pt) (v : W → Ink) (i : W) := Patch.fixed (φ i).val (v i)

def Reads (φ : W → Pt) (P : Time → W → Ink) (i : W) :=
  ∀ t : Time, t.val ≤ 2 → P t i = word t (φ i)

/-- The marked cap can sit in any exterior. Only the edges with an endpoint
in the inner part must map into the reference. -/
structure Fits (G : SimpleGraph W) (x : W) (φ : W → Pt) (P : Time → W → Ink) : Prop where
  centre : ∀ i, φ i = 0 ↔ i = x
  inside : ∀ ⦃i j⦄, G.Adj i j → ((φ i).val ≤ 30 ∨ (φ j).val ≤ 30) →
    source.Adj (φ i) (φ j) ∧ Reads φ P i ∧ Reads φ P j
  outer : Vertex.Proper (holeAt G x) (P 1)

theorem Fits.value (h : Fits G x φ P) (u : Reads φ P i) (v : Reads φ P j)
    (t : Time) (ht : t.val ≤ 2) :
    extend x (P t) i j = field t (φ i) (φ j) := by
  simp only [field,extend,h.centre,u t ht,v t ht,hue]

theorem Fits.transfer (h : Fits G x φ P) :
    Works G (shifts x (P 0)) (extend x (P 1)) (shifts x (P 2)) (west ∘ φ) (east ∘ φ)
      (repaint φ (P 1)) := by
  intro i j e
  by_cases act : (φ i).val ≤ 30 ∨ (φ j).val ≤ 30
  · obtain ⟨k,u,v⟩ := h.inside e act
    have d := works k
    unfold Strand.Match paint Strand.splice Strand.trim offset at d
    unfold Strand.Match repaint Strand.splice Strand.trim shifts offset
    simp only [Function.comp_apply,h.value u v 0 (by decide),h.value u v 1 (by decide),
      h.value u v 2 (by decide),u 1 (by decide),v 1 (by decide)]
    exact d
  push Not at act
  have off : ∀ k, 30 < (φ k).val → k ≠ x := by
    rintro u a rfl
    rw [(h.centre _).mpr rfl] at a
    exact (by decide : ¬ 30 < (0 : Pt).val) a
  obtain ⟨a,b,c⟩ := Patch.remote act.1 (P 1 i)
  obtain ⟨d,f,g⟩ := Patch.remote act.2 (P 1 j)
  exact Patch.quiet (a.trans d.symm) (b.trans f.symm) c g
    (by simp [extend,off i act.1,off j act.2]) (h.outer ⟨off i act.1,off j act.2,e⟩)

end Fork

end
end FourColor.Augment.Local.Port.Vertex.Swirl
