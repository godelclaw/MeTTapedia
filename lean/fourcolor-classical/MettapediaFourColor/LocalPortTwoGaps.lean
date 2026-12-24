import MettapediaFourColor.LocalPortArcCentral
import MettapediaFourColor.LocalPortSixHubs

/-!
# Two pairs of fives separated by two gaps

The gaps have lengths one and two. The two sixes may occupy any
two gap positions. Retain the remaining petal in the exterior.
The order determines the joint repair before reading a colouring.
-/

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance twoGapRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance twoGapRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance twoGapRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance twoGapRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt

local notation "R" => rotation (original A small pt) (native A small pt)
open Arc.Seven


theorem two_gaps (d : (G).Dart) (deg : (G).degree d.fst = 7)
    (pairs : let p := Tile.degrees (n := 2) R d
             p 1 = 5 ∧ p 2 = 5 ∧ p 5 = 5 ∧ p 6 = 5)
    (sixes : let p := Tile.degrees (n := 2) R d
             (p 3 = 6 ∧ p 4 = 6) ∨ (p 0 = 6 ∧ (p 3 = 6 ∨ p 4 = 6))) : False := by
  obtain ⟨a,b,c,f⟩ := pairs
  have move (j : Index 2) {k : ℕ} [NeZero k] {O : Layout 2 k}
      (h : ∀ i, i ≠ Arc.last 2 → Tile.degrees R d (-(i+j)) = O.width i + 4) :
      ∃ e : (G).Dart, (G).degree e.fst = 7 ∧
        ∀ i, i ≠ Arc.last 2 → (G).degree (petal R e (-i)) = O.width i + 4 := by
    refine ⟨WheelNeighborhood.around R d (-j).val,?_,?_⟩
    · rw [WheelNeighborhood.around_fst]
      exact deg
    intro i ne
    rw [shift R (MinimalExceptionalEmbedding.cyclic _ _) d deg]
    exact h i ne
  rcases sixes with ⟨u,v⟩ | ⟨g,u|v⟩
  · obtain ⟨e,size,read⟩ := move 1 (O := Run556655.shell) (order a b u v c f)
    exact open_rule A small pt Run556655.shell Run556655.span Run556655.allowed
      Run556655.solve (by decide +kernel) e size read
  · have row : ∀ i, i ≠ Arc.last 2 →
        Tile.degrees R d (-(i+4)) = Run655655.shell.width i + 4 := by
      intro i
      fin_cases i
      exacts [fun _ => u,fun _ => b,fun _ => a,fun _ => g,fun _ => f,fun _ => c,
        fun h => (h rfl).elim]
    obtain ⟨e,size,read⟩ := move 4 row
    exact open_rule A small pt Run655655.shell Run655655.span Run655655.allowed
      Run655655.solve (by decide +kernel) e size read
  · have row : ∀ i, i ≠ Arc.last 2 →
        Tile.degrees R d (-(i+5)) = Run556556.shell.width i + 4 := by
      intro i
      fin_cases i
      exacts [fun _ => b,fun _ => a,fun _ => g,fun _ => f,fun _ => c,fun _ => v,
        fun h => (h rfl).elim]
    obtain ⟨e,size,read⟩ := move 5 row
    exact open_rule A small pt Run556556.shell Run556556.span Run556556.allowed
      Run556556.solve (by decide +kernel) e size read

end
end FourColor.Augment.Local.Port.Wheel
