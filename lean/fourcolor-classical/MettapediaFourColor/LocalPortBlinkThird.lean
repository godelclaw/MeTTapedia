import MettapediaFourColor.LocalPortBlinkOptions
import MettapediaFourColor.LocalPortMomentOpposite

/-!
# A third five and an opposite opening
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
variable {n : ℕ} {r : W → Ink}
variable {w : Fin 5 → W}
open Port.Dual.Moment
variable [G.LocallyFinite] {R : Data G} {h : W} {b6 : Fin 6 → W}
open RimWord Triangle
variable {v7 : Fin 7 → W} {P : (W → Ink) → Prop}

variable (geo : WheelGeometricDomain.Data R) (f : Moment.Triangle.Rows R x y h v7)
  (d₀ : Divides (holeAt G x) (Moment.Triangle.first y h v7))
  (d₁ : Divides (holeAt G y) (Moment.Triangle.second h x v7))

include geo f d₀ d₁

/-- If the next vertex is a five too, its equality forces zero
frequency at the opposite edge. A single opening there therefore
suffices to finish. -/
theorem finish_third [Finite W] (d₂ : Divides (holeAt G h) (Moment.Triangle.third x y v7))
    (endrow : RimAt R (v7 4) z) (u : z 0 = h) (v : z 1 = y)
    (last : Divides (holeAt G (v7 4)) z) (start : Defect G h (v7 6) p) :
    ∃ q, Vertex.Route (erase G (Moment.Triangle.fourCentres x y h (v7 4))) p q ∧
      Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  let H := erase G (Moment.Triangle.fourCentres x y h (v7 4))
  let P := Vertex.Route H p
  have st : Stable H P := Stable.orbit H p
  have tri : Stable (erase G (Moment.Triangle.inside x y h)) P :=
    st.larger fun _ _ adj => ⟨fun i => adj.1 (.inl i),fun j => adj.2.1 (.inl j),adj.2.2⟩
  have one : Stable (erase G (· = v7 4)) P :=
    st.larger fun _ _ adj => ⟨fun i => adj.1 (.inr i),fun j => adj.2.1 (.inr j),adj.2.2⟩
  have two := tri.larger (Moment.Triangle.alone (G := G)
    (show Moment.Triangle.inside x y h y from .inr (.inl rfl)))
  by_contra miss
  have no (q) (a : P q) (b : Vertex.Proper G q) := miss ⟨q,a,b⟩
  have right : Moment.count P G y (v7 4) = Moment.count P G y h :=
    (f.b'.add 4).five_counts geo.triangular (Height.Flood.shift_divides d₁ 4) two no
  have bot := endrow.five_counts geo.triangular last one no
  rw [u,v,Moment.symmetric _ _ _ h,Moment.symmetric _ _ _ y] at bot
  rw [Moment.symmetric _ _ y h] at right
  obtain ⟨a,c,-,-,-,-,-,-,y1,j,-,l,-⟩ := populations geo f d₀ d₁ d₂ tri no
  have need : 0 < Moment.count P G h (v7 6) := Moment.counted.mpr ⟨p,start,.refl⟩
  omega


end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
