import MettapediaFourColor.LocalPortMeshBoth

/-!
# Every perfect matching supplies the two palettes

Take a bit that changes precisely off the matching. At any
matched edge the third face at each end has the opposite bit.
This construction uses the matching alone.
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

variable {E T : Finset (Sym2 V)}

def Mirrors (D : Data G) (A : Face D → Prop) (F : SimpleGraph V) :=
  ∀ l : G.Dart, (A (left D l) ↔ A (outer D l)) ↔ F.Adj l.fst l.snd

include sphere g in
theorem palettes (h : Local.Full G F) : ∃ A, Mirrors D A F := by
  obtain ⟨p,w⟩ := FaceCut.integrate D sphere g (h.off g unitBit)
  refine ⟨markedSide p,fun l => ?_⟩
  have eq := w l
  simp only [inkOff,mem_edgeSet] at eq
  by_cases e : F.Adj l.fst l.snd
  · rw [ite_eq_left e] at eq
    exact iff_of_true (by
      have e₀ : p (left D l) = p (outer D l) := (ink_zero _ _).mp eq
      exact (congrArg (fun x : Ink => x.2 = 1) e₀).to_iff) e
  rw [ite_eq_right e] at eq
  exact iff_of_false ((show ∀ x y : Ink, x+y = unitBit → ¬(x.2 = 1 ↔ y.2 = 1)
    by decide +kernel) _ _ eq) e

include sphere g in
theorem both_tips (h : Local.Full G F) (p : Mirrors D A F) : Straddles D A := by
  intro l eq
  have mat := (p l).mp eq
  have ne : ¬ F.Adj (advance D l).fst (advance D l).snd := by
    rw [(Dual.ends l).1,(Dual.ends l).2]
    exact fun a => ((around_rho D sphere g).away l.adj.symm) (h.unique a mat.symm)
  have diff := mt (p (advance D l)).mp ne
  rw [advance_left] at diff
  unfold tipAt
  tauto

include sphere g in
theorem matching_choice (h : Local.Full G F) (a : Face D → F2) :
    ∃ A k, Mirrors D A F ∧ Straddles D A ∧ MinimalMarks D A k ∧
      (∀ l, Marked D A k l → Marked D A a l) ∧
      ∀ d : Sym2 V → F2, ∃ b, Stays D A k b ∧
        ∀ l, Marked D A k l → tips D b l = d l.edge := by
  obtain ⟨A,p⟩ := palettes sphere g h
  have t := both_tips sphere g h p
  obtain ⟨k,u,o⟩ := minimize D A a
  exact ⟨A,k,p,t,u,o,joint_choice sphere g u t⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
