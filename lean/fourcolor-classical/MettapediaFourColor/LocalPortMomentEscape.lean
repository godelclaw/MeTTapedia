import MettapediaFourColor.LocalPortMomentGrowth
import MettapediaFourColor.LocalPortMomentStar
import MettapediaFourColor.LocalPortMomentDistinct

/-!
# Both exits inside a single exterior class

All counts below use the same set of colourings, stable under
exchanges outside the triangle. Thus they also support exchanges
outside any one centre. The two pentagon equations and the two
hexagon equations can be combined with the triangle identity.
The result gives an exit of our choice from a specified start.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h : W} {k : ℕ} [NeZero k] {z : Fin k → W}

namespace Triangle
variable {b : Fin 7 → W}

structure Disks (G : SimpleGraph W) (x y h : W) (b : Fin 7 → W) : Prop where
  patch : Divides (erase G (inside x y h)) b
  first : Divides (erase G (· = x)) (Triangle.first y h b)
  second : Divides (erase G (· = y)) (Triangle.second h x b)
  third : Divides (erase G (· = h)) (Triangle.third x y b)
  other : Divides (erase G (· = h)) (fun i => Triangle.third x y b (i+2))

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  (f : Rows R x y h b) (disks : Disks G x y h b)

omit [G.LocallyFinite] in
theorem alone {t : W} (e : inside x y h t) :
    erase G (inside x y h) ≤ erase G (· = t) := by
  intro i j a
  exact ⟨fun l => a.1 (l.symm ▸ e),fun l => a.2.1 (l.symm ▸ e),a.2.2⟩

include geo f disks

theorem doubles [Fintype W] [DecidableEq W] {P : (W → Ink) → Prop}
    (st : Stable (erase G (inside x y h)) P) (no : ∀ p, P p → ¬ Vertex.Proper G p) :
    2 * count P G h (b 4) = 2 * count P G x y + count P G h (b 6) ∧
    2 * count P G h (b 0) = 2 * count P G x y + count P G h (b 5) := by
  have xs := st.larger (alone (G := G) (show inside x y h x from .inl rfl))
  have ys := st.larger (alone (G := G) (show inside x y h y from .inr (.inl rfl)))
  have hs := st.larger (alone (G := G) (show inside x y h h from .inr (.inr rfl)))
  have a : count P G x y = count P G x h :=
    f.a.five_counts geo.triangular disks.first xs no
  have c : count P G y h = count P G y x :=
    f.b'.five_counts geo.triangular disks.second ys no
  rw [symmetric _ _ x h] at a
  rw [symmetric _ _ y h,symmetric _ _ y x] at c
  have d : count P G h x - count P G h (b 5) = count P G h (b 4) - count P G h (b 0) :=
    f.c.six_counts geo.triangular disks.third hs no
  have e : count P G h (b 4) - count P G h (b 0) = count P G h (b 6) - count P G h y :=
    (f.c.add 2).six_counts geo.triangular disks.other hs no
  have g := (f.frame geo).class_identity disks.patch st no
  constructor <;> omega

/-- Only exchanges on the common exterior are required. The restored
colouring has its conflict on the requested side, unless it finishes. -/
theorem escape [Finite W] {p : W → Ink} (start : Defect G x y p)
    {t : W} (side : t = b 0 ∨ t = b 4) :
    ∃ q, Vertex.Route (erase G (inside x y h)) p q ∧ (Vertex.Proper G q ∨ Defect G h t q) := by
  classical
  let _ := Fintype.ofFinite W
  let H := erase G (inside x y h)
  let P := Vertex.Route H p
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · obtain ⟨q,r,c⟩ := done
    exact ⟨q,r,.inl c⟩
  have no : ∀ q, P q → ¬Vertex.Proper G q := fun q e a => done ⟨q,e,a⟩
  have base : 0 < count P G x y := counted.mpr ⟨p,start,.refl⟩
  obtain ⟨l,r⟩ := doubles geo f disks (Stable.orbit H p) no
  have exits : 0 < count P G h t := by
    have a : 0 ≤ count P G h (b 5) := nonneg
    have c : 0 ≤ count P G h (b 6) := nonneg
    change 2 * count P G h (b 4) = 2 * count P G x y + count P G h (b 6) at l
    change 2 * count P G h (b 0) = 2 * count P G x y + count P G h (b 5) at r
    rcases side with rfl|rfl <;> omega
  obtain ⟨q,a,e⟩ := counted.mp exits
  exact ⟨q,e,.inr a⟩

end Triangle
end
end FourColor.Augment.Local.Port.Dual.Moment
