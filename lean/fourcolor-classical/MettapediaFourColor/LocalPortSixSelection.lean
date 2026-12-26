import MettapediaFourColor.LocalPortSixMixed

/-!
# Where an exchange on six positions can fail

Any one rectangle supplies the two neighbours of each of two
opposite positions as an exposed pair. If either middle position
is exposed elsewhere, every such choice gives a path exchange.
The only remaining test for its matching is a mixed odd circuit.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Moment.Phase.Region.Splice Moment.Phase.Region.Splice.Barrier
variable {V : Type} [Fintype V] [DecidableEq V] {G M N Q : SimpleGraph V}
  {w : Fin 6 ↪ V} {i j k l : Fin 6} {r : V → F2} {W : Finset V}

namespace Clean

theorem rev (a : Clean G M w i j) : Clean G M w j i := by
  refine ⟨?_,a.free,a.clear⟩
  rw [Finset.pair_comm]
  exact a.toOutsidePair

def Supported (G : SimpleGraph V) (w : Fin 6 ↪ V) (i j : Fin 6) : Prop :=
  ∃ M, Clean G M w i j

def Idle (G : SimpleGraph V) (w : Fin 6 ↪ V) (j : Fin 6) : Prop :=
  ∀ i, i ≠ j → ¬Supported G w i j

theorem opposite {t : Fin 3} (a : ∀ i j,
    Supported G w (Moment.Six.left t i) (Moment.Six.right t j)) :
    ∃ j, Supported G w j (j + 2) ∧ Supported G w (j + 3) (j + 3 + 2) := by
  refine ⟨Moment.Six.left t 1,?_,?_⟩
  · rw [(show ∀ x, Moment.Six.left x 1 + 2 = Moment.Six.right x 0 by decide) t]
    exact a 1 0
  rw [(show ∀ x, Moment.Six.left x 1 + 3 + 2 = Moment.Six.left x 0 by decide) t]
  obtain ⟨m,h⟩ := a 0 1
  exact ⟨m,h.rev⟩

variable [DecidableRel G.Adj]

def Crossed (G : SimpleGraph V) (w : Fin 6 ↪ V) (j : Fin 6) : Prop :=
  ∃ i M N, i ≠ j ∧ i ≠ j + 1 ∧ i ≠ j + 2 ∧ Clean G M w i (j + 1) ∧
    Clean G N w j (j + 2) ∧ Mixed G M N w (w i)

theorem position (g : Geometry G) (state : Narrow G r W)
    (side : ∀ t, G.Adj (w t) (w (t + 1))) (no : ¬∃ r', Better G r r')
    (a : Supported G w j (j + 2)) : Idle G w (j + 1) ∨ Crossed G w j := by
  by_cases idle : Idle G w (j + 1)
  · exact .inl idle
  unfold Idle at idle
  push Not at idle
  obtain ⟨i,ne,M,h⟩ := idle
  obtain ⟨N,t⟩ := a
  have x : i ≠ j := by
    rintro rfl
    exact no (h.gain g side state)
  have y : i ≠ j + 2 := by
    rintro rfl
    have e : j + 1 + 1 = j + 2 := (by decide : ∀ k : Fin 6, k + 1 + 1 = k + 2) j
    exact no ((show Clean G M w (j + 1) (j + 1 + 1) by rw [e]; exact h.rev).gain g side state)
  exact .inr ⟨i,M,N,x,ne,y,h,t,(fork_gain g state side h t ⟨x,ne,y⟩).resolve_left no⟩

theorem selection (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
    (g : Geometry G) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) :
    (∃ r', Better G r r') ∨ NoSix D ∨
      ∃ (w : Fin 6 ↪ V) (j : Fin 6), (∀ t, G.Adj (w t) (w (t + 1))) ∧
        Supported G w j (j + 2) ∧ Supported G w (j + 3) (j + 3 + 2) ∧
        (Idle G w (j + 1) ∨ Crossed G w j) ∧
        (Idle G w (j + 3 + 1) ∨ Crossed G w (j + 3)) := by
  by_cases win : ∃ r', Better G r r'
  · exact .inl win
  rcases (six_alternative sphere g all state).resolve_left win with none|⟨w,side,_,k,cells⟩
  · exact .inr (.inl none)
  obtain ⟨j,a,b⟩ := opposite (G := G) (w := w) (t := k) cells
  exact .inr (.inr ⟨w,j,side,a,b,position g state side win a,position g state side win b⟩)

end Clean

end
end FourColor.Augment.Local.Port.Dual
