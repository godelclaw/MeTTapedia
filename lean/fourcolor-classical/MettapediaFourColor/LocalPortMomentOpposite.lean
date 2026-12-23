import MettapediaFourColor.LocalPortMomentEscape

/-!
# An opposite opening forces a repair

Let a six be adjacent to three consecutive fives. Open the spoke
opposite the middle five. Even if only a single colouring at that
opening is available, a sequence of Kempe changes on the common
exterior followed by one joint filling colours the full graph.
The argument applies to the class of this one colouring.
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

def fourCentres (x y h t v : W) := inside x y h v ∨ v = t

theorem opposite [Finite W] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    (f : Rows R x y h b) (disks : Disks G x y h b)
    (corner : Divides (erase G (· = y)) (fun i => second h x b (i + 4)))
    {w : Fin 5 → W} (last : RimAt R (b 4) w) (a : w 0 = h) (e : w 1 = y)
    (disk : Divides (erase G (· = b 4)) w)
    {p : W → Ink} (start : Defect G h (b 6) p) :
    ∃ q, Vertex.Route (erase G (fourCentres x y h (b 4))) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  let H := erase G (fourCentres x y h (b 4))
  let P := Vertex.Route H p
  have st : Stable H P := Stable.orbit H p
  have tri : Stable (erase G (inside x y h)) P :=
    st.larger fun _ _ adj => ⟨fun i => adj.1 (.inl i),fun j => adj.2.1 (.inl j),adj.2.2⟩
  have one : Stable (erase G (· = b 4)) P :=
    st.larger fun _ _ adj => ⟨fun i => adj.1 (.inr i),fun j => adj.2.1 (.inr j),adj.2.2⟩
  have two := tri.larger (alone (G := G) (show inside x y h y from .inr (.inl rfl)))
  by_contra miss
  have no : ∀ q, P q → ¬Vertex.Proper G q := fun q v l => miss ⟨q,v,l⟩
  have a1 : count P G y h = count P G y x :=
    f.b'.five_counts geo.triangular disks.second two no
  have a2 : count P G y (b 4) = count P G y h :=
    (f.b'.add 4).five_counts geo.triangular corner two no
  have a3 := last.five_counts geo.triangular disk one no
  rw [a,e,symmetric _ _ _ h,symmetric _ _ _ y] at a3
  rw [symmetric _ _ y x] at a1
  have plus := (doubles geo f disks tri no).1
  have need : 0 < count P G h (b 6) := counted.mpr ⟨p,start,.refl⟩
  omega

end Triangle
end
end FourColor.Augment.Local.Port.Dual.Moment
