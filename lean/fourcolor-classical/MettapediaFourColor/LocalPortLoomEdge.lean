import MettapediaFourColor.LocalPortLoomLocked
import MettapediaFourColor.LocalPortLoomAperture
import MettapediaFourColor.LocalPortBinaryAttach

/-!
# One edge restored, and an endpoint released
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Hexagon

variable (n : Bool → ℕ)

/-- Restoring the disputed edge completes the graph. -/
def whole : SimpleGraph (W n) where
  Adj i j := (outside n).Adj i j ∨
    (i = left n ∧ j = right n) ∨ (i = right n ∧ j = left n)
  symm := ⟨by
    rintro i j (e|⟨a,b⟩|⟨a,b⟩)
    · exact .inl e.symm
    · exact .inr (.inr ⟨b,a⟩)
    · exact .inr (.inl ⟨b,a⟩)⟩
  loopless := ⟨by
    rintro i (e | ⟨a,b⟩ | ⟨a,b⟩)
    · exact e.ne rfl
    · exact (show left n ≠ right n from fun h =>
        (show (4 : Fin 21) ≠ 12 by decide) (Sum.inl.inj h)) (a.symm.trans b)
    · exact (show left n ≠ right n from fun h =>
        (show (4 : Fin 21) ≠ 12 by decide) (Sum.inl.inj h)) (b.symm.trans a)⟩

abbrev opened := Restore.holeAt (whole n) (left n)

theorem sub : outside n ≤ whole n := fun _ _ h => .inl h

theorem interior : opened n ≤ outside n := by
  rintro i j ⟨a,b,e|⟨e,_⟩|⟨_,e⟩⟩
  · exact e
  · exact (a e).elim
  · exact (b e).elim

theorem disputed : (whole n).Adj (left n) (right n) :=
  .inr (.inl ⟨rfl,rfl⟩)

theorem absent : ¬ (outside n).Adj (left n) (right n) :=
  fun adj => legal n adj rfl

theorem locked_forever {q : W n → Ink} (path : Vertex.Route (outside n) (initial n) q) :
    ¬ Vertex.Proper (whole n) q :=
  fun ok => ok (disputed n) (locked n path)

/-- Even allowing an arbitrary new colour at the freed site, a single
round, switching any union of components of a fixed direction, fails. -/
theorem one_impossible {q : W n → Ink} {s : Ink} (ok : Vertex.Proper (whole n) q) (nz : s ≠ 0)
    (step : ∀ i, i ≠ left n → Shift s (initial n i) (q i)) : False := by
  have good : Vertex.Proper (opened n) (initial n) :=
    fun ⦃_ _⦄ h => legal n (interior n h)
  obtain ⟨r,f,t⟩ := one_open (sub n) (legal n) ok (x := left n)
    (fun _ _ h u v => good ⟨u,v,h⟩) nz step
  exact locked_forever n (t.route (legal n)) f

theorem bare (n : Bool → ℕ) {i j : V} (ij : (i, j) ∈ body) :
    (outside n).Adj (.inl i) (.inl j) := by
  have sep : paint 0 i ≠ paint 0 j := (proper_rows 0).1 _ ij
  exact ⟨fun h => sep (congrArg (paint 0) (Sum.inl.inj h)),
    .inl (.inl (List.mem_map.mpr ⟨(i,j),ij,rfl⟩))⟩

theorem pin (n : Bool → ℕ) {i j : V} (ij : (i, j) ∈ body) (a : i ≠ 4) (b : j ≠ 4) :
    (opened n).Adj (.inl i) (.inl j) :=
  ⟨fun eq => a (Sum.inl.inj eq),fun eq => b (Sum.inl.inj eq),sub n (bare n ij)⟩

end Hexagon

end
end FourColor.Augment.Local.Port.Vertex.Loom
