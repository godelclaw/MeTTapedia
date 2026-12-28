import MettapediaFourColor.StraightPoleTriangleDart

/-!
# The exact six sites around the actual triangle
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable


open Port.Wheel Parallel Ternary

open Port Port.Dual Fin.NatCast
open Port.Wheel.Parallel.Ternary.ThreeFives

variable {m : ℕ} [NeZero m] {L : Layout 0 m}
  (a : MultiArc.Align keep ThreeFives.shell L)
  (d : G.Dart) (num : G.degree d.fst = 0 + 5)
  (prof : ∀ i : Index 0, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => MultiArc.boundary a geo d num prof
local notation "H" => MultiArc.graph keep R d

/-- All six sites and the three omitted vertices are named in the input graph. -/
structure TriangleRim (R : Data G) (d : G.Dart) (w : Fin 6 → W) : Prop where
  distinct : Function.Injective w
  ring : ∀ i, (MultiArc.graph keep R d).Adj (w i) (w (i+1))
  left : ∀ j ∈ ([0,1,2] : List (Fin 6)), G.Adj (places R d (1 : Index 0)) (w j)
  right : ∀ j ∈ ([2,3,4] : List (Fin 6)), G.Adj (places R d (2 : Index 0)) (w j)
  centre : ∀ j ∈ ([4,5,0] : List (Fin 6)), G.Adj d.fst (w j)

theorem triangle_rim : TriangleRim R d z := by
  have b0 : z 0 = places R d (0 : Index 0) :=
    MultiArc.at_pin a geo d num prof (i := 0) (by rfl)
  have b4 : z 4 = places R d (3 : Index 0) :=
    MultiArc.at_pin a geo d num prof (i := 3) (by rfl)
  have b5 : z 5 = places R d (4 : Index 0) :=
    MultiArc.at_pin a geo d num prof (i := 4) (by rfl)
  have mid (i) (h : keep i = false) (one : ThreeFives.shell.width i = 1) :
      G.Adj (places R d i) (z (ThreeFives.shell.slot i 0)) ∧
      G.Adj (places R d i) (z (ThreeFives.shell.slot i 1)) := by
    have c := MultiArc.step_turn a geo d num prof i 0 (by rw [a.same i h,one]; decide)
    rw [MultiArc.read a geo d num prof h (Nat.zero_le _),
        MultiArc.read a geo d num prof h (le_of_eq one.symm),Layout.step]
    exact ⟨c.2.1,c.1⟩
  have l := mid 1 rfl rfl
  have r := mid 2 rfl rfl
  refine ⟨MultiArc.distinct a geo d num prof,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨_,_,c⟩ := MultiArc.forward a geo d num prof j
    exact ⟨MultiArc.off a geo d num prof _, MultiArc.off a geo d num prof _,
      (Corner.rotate R geo.triangular c).1.symm⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,b0]
    exact ⟨(MultiArc.hub_turn geo d num 0 |> Corner.rotate R geo.triangular).1,l.1,l.2⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,b4]
    exact ⟨r.1,r.2,(MultiArc.hub_turn geo d num 2 |> Corner.rotate R geo.triangular).1.symm⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,b4,b5,b0]
  exact ⟨petal_adjacent R d _,petal_adjacent R d _,petal_adjacent R d _⟩

end
end FourColor.Augment.Local.Straight.Surround
