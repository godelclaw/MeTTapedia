import MettapediaFourColor.LocalPortBlinkPrepare

/-!
# Using only the two pentagonal disks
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

theorem stalled [Finite W] (st : Stable (erase G (Moment.Triangle.inside x y h)) P)
    (no : ∀ q, P q → ¬ Vertex.Proper G q) (hp : P p) (ok : Vertex.Proper (holeAt G h) p)
    (l : p (v7 4) = p (v7 6)) (m : p (v7 5) = p (v7 0)) : False := by
  obtain ⟨q,hq,d,ne,ne'⟩ := alt_pair f st no hp ok l m
  have a := six geo.triangular f.c (turn_rows f.a geo d₀) (turn_rows f.b' geo d₁)
  obtain ⟨r,k,g⟩ := escape a (faulty d) ne ne'
  have path := common (smaller G x y h)
    (show Vertex.Proper (away2 G x y) q from fun _ _ e => (faulty d).left (pair_left G x y e)) k
  exact no r ((st (d.outside (.inl rfl) (fun _ _ => rfl)) path).mpr hq) g

/-- On the rim x,y,j,k,l,m of h, suppose j=l and k=m in colour.
Only the two pentagons need separation. The exchanges are executed
on the common exterior and produce a colouring of the original graph. -/
theorem alternating [Finite W] (ok : Vertex.Proper (holeAt G h) p)
    (l : p (v7 4) = p (v7 6)) (m : p (v7 5) = p (v7 0)) :
    ∃ q, Vertex.Route (erase G (Moment.Triangle.inside x y h)) p q ∧ Vertex.Proper G q := by
  by_contra e
  exact stalled geo f d₀ d₁ (Stable.orbit _ p) (fun q g v => e ⟨q,g,v⟩) .refl ok l m

end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
