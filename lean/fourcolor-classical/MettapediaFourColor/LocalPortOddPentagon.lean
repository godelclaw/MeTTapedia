import MettapediaFourColor.LocalPortOddReturn
import MettapediaFourColor.LocalContactSupply

/-!
# Five consecutive different neighbours force an isolated occurrence

At a pentagon away from the original opening, every edge value
is nonzero and consecutive values differ. One value occurs once.
Adding it around this pentagon creates exactly one additional gap.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

def halo (D : Data G) (m : G.Dart) : Finset (Face D) :=
  {left D m,outer D m,outer D (advance D m),outer D (advance D m.symm)}

include sphere g in
theorem third (l : G.Dart) : outer D (advance D (spoke D l).symm) = left D l := by
  have eq : advance D (spoke D l).symm = l.symm := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact (Dual.ends _).1
    rw [(Dual.ends _).2]
    exact ((around_rho D sphere g).three g l.adj.symm).2.2
  rw [eq]
  rfl

theorem clear_rim (away : u ∉ halo D m) (e : left D n = u) : n.edge ≠ m.edge := by
  intro eq
  apply away
  rw [← e]
  rcases (dart_edge_eq_iff n m).mp eq with rfl|rfl <;> simp [halo,outer]

include sphere g in
theorem clear_spoke (away : u ∉ halo D m) (e : left D n = u) : (spoke D n).edge ≠ m.edge := by
  intro eq
  apply away
  rw [← e,← third sphere g n]
  rcases (dart_edge_eq_iff _ _).mp eq with l|l <;> simp [l,halo]

theorem lone {α : Type} (w : Fin 5 → α) (h : ∀ i, w i ≠ w (i + 1)) :
    ∃ i, ∀ j, w j = w i → j = i := by
  have ab : w 0 ≠ w 1 := h 0
  have bc : w 1 ≠ w 2 := h 1
  have cd : w 2 ≠ w 3 := h 2
  have de : w 3 ≠ w 4 := h 3
  have ea : w 4 ≠ w 0 := h 4
  by_cases ac : w 0 = w 2
  · by_cases bd : w 1 = w 3
    · exact ⟨4,fun j e => by fin_cases j <;> simp at e ⊢ <;> grind⟩
    by_cases be : w 1 = w 4
    · exact ⟨3,fun j e => by fin_cases j <;> simp at e ⊢ <;> grind⟩
    exact ⟨1,fun j e => by fin_cases j <;> simp at e ⊢ <;> grind⟩
  by_cases ad : w 0 = w 3
  · by_cases ce : w 2 = w 4
    · exact ⟨1,fun j e => by fin_cases j <;> simp at e ⊢ <;> grind⟩
    exact ⟨2,fun j e => by fin_cases j <;> simp at e ⊢ <;> grind⟩
  exact ⟨0,fun j e => by fin_cases j <;> simp at e ⊢ <;> grind⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
