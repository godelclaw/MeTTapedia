import MettapediaFourColor.LocalPortBinaryEdge

/-!
# Reading a monochromatic component from all complementary labels
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

variable {i j : W}

/-- The shift between any two completions is constant on a whole sector. -/
theorem Fits.same (y : Fits H X Y) (z : Fits H X Z)
    (h : (graph H X).Reachable i j) : Y i + Z i = Y j + Z j := by
  apply Trail.along_bit (v := Y+Z) h
  intro l r e d
  exact (show ∀ a b c d : F2, a ≠ b → c ≠ d → a+c = b+d by decide +kernel)
    _ _ _ _ (y e d) (z e d)

theorem Fits.shift (f : Fits H X Y) (g : ∀ ⦃i j⦄, (graph H X).Adj i j → Z i = Z j) :
    Fits H X (Y+Z) := by
  intro i j e a w
  rw [Pi.add_apply,Pi.add_apply,g ⟨e,a⟩] at w
  exact f e a (add_right_cancel w)

attribute [local instance] Classical.propDecidable

def sector (H : SimpleGraph W) (X : W → F2) (i j : W) : F2 :=
  if (graph H X).Reachable i j then 1 else 0

theorem sector_refl (i : W) : sector H X i i = 1 :=
  ite_eq_left .rfl

theorem sector_constant (u : W) (e : (graph H X).Adj i j) :
    sector H X u i = sector H X u j := by
  have t : (graph H X).Reachable u i ↔ (graph H X).Reachable u j :=
    ⟨fun h => h.trans e.reachable,fun h => h.trans e.symm.reachable⟩
  simp only [sector,t]

/-- Every pair of vertices in different sectors can be distinguished,
even if the first coordinate takes the same value at both vertices. -/
theorem Fits.sector_iff (y : Fits H X Y) :
    (graph H X).Reachable i j ↔ ∀ Z, Fits H X Z → Y i + Z i = Y j + Z j := by
  refine ⟨fun h _ z => y.same z h,fun h => ?_⟩
  by_contra n
  have a := h _ (y.shift (Z := sector H X i) (fun _ _ => sector_constant i))
  have b : sector H X i j = 0 := ite_eq_right n
  rw [Pi.add_apply,Pi.add_apply,sector_refl,b] at a
  exact (show ∀ x y : F2, x+(x+1) ≠ y+(y+0) by decide +kernel) _ _ a

variable {ι : Type} {z : ι → W}

/-- Membership of the image of the rim requires *one* contact for all
partners. Testing the partners at different contacts would lose information. -/
theorem Fits.at_rim (f : Fits H X Y) :
    (∃ k, (graph H X).Reachable i (z k)) ↔
      ∃ k, X i = X (z k) ∧ ∀ Z, Fits H X Z → Y i + Z i = Y (z k) + Z (z k) := by
  exact ⟨fun ⟨k,h⟩ => ⟨k,Chamber.Layer.mono h,f.sector_iff.mp h⟩,
    fun ⟨k,_,h⟩ => ⟨k,f.sector_iff.mpr h⟩⟩

end
end FourColor.Augment.Local.Port.Vertex.Binary
