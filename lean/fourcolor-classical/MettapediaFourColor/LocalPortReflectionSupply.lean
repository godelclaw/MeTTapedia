import MettapediaFourColor.LocalPortReflectionCount
import MettapediaFourColor.LocalPortMomentEscape

/-!
# Supply from one opposite opening by counting in a common class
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
  {x y h : W} {b : Fin 7 → W} {P : (W → Ink) → Prop}

namespace Triangle

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  (f : Rows R x y h b) (disks : Disks G x y h b)

include geo f disks

open Reflection

theorem sevenfold [Fintype W] [DecidableEq W]
    (st : Stable (erase G (inside x y h)) P) (no : ∀ p, P p → ¬ Vertex.Proper G p) :
    totalSix (fun i => count P G h (third x y b i)) = 7 * count P G h x := by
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
  obtain ⟨l,r⟩ := doubles geo f disks st no
  change count P G h x + count P G h y + count P G h (b 4) + count P G h (b 5) +
    count P G h (b 6) + count P G h (b 0) = _
  omega

/-- Two consecutive fives fix the total. Count all fields on the
punctured graph, including the four possible values at the isolated hub. -/
theorem sixfold [Fintype W] [DecidableEq W]
    (st : Stable (erase G (inside x y h)) P) (no : ∀ p, P p → ¬ Vertex.Proper G p) :
    6 * pairs (slice (erase G (· = h)) P) (third x y b) = 4 * count P G h (b 5) := by
  have hs := st.larger (alone (G := G) (show inside x y h h from .inr (.inr rfl)))
  have a := Reflection.six f.c geo.triangular disks.third hs no
  rw [sevenfold geo f disks st no] at a
  change 42 * _ + 4 * (7 * count P G h x) =
    28 * (count P G h x + count P G h (b 5)) at a
  omega

theorem reflect [Finite W] {p : W → Ink} (start : Defect G h (b 5) p) :
    ∃ q, Vertex.Route (erase G (inside x y h)) p q ∧
      (Vertex.Proper G q ∨ (Vertex.Proper (erase G (· = h)) q ∧
        q y = q (b 0) ∧ q (b 4) = q (b 6))) := by
  classical
  let _ := Fintype.ofFinite W
  let H := erase G (inside x y h)
  let C := Vertex.Route H p
  by_cases done : ∃ q, C q ∧ Vertex.Proper G q
  · obtain ⟨q,r,c⟩ := done
    exact ⟨q,r,.inl c⟩
  have no : ∀ q, C q → ¬Vertex.Proper G q := fun q r c => done ⟨q,r,c⟩
  have pos : 0 < count C G h (b 5) := counted.mpr ⟨p,start,.refl⟩
  have eq := sixfold geo f disks (Stable.orbit H p) no
  have good : 0 < pairs (slice (erase G (· = h)) C) (third x y b) := by
    change 6 * pairs (slice (erase G (· = h)) C) _ = 4 * count C G h (b 5) at eq
    omega
  obtain ⟨q,m,u,v⟩ := witness good
  obtain ⟨_,ok,r⟩ := Finset.mem_filter.mp m
  exact ⟨q,r,.inr ⟨ok,u,v⟩⟩

end Triangle

end
end FourColor.Augment.Local.Port.Dual.Moment
