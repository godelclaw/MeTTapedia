import MettapediaFourColor.StraightPoleDoubleMove
import MettapediaFourColor.StraightPolePentagonLeaf

/-!
# No four turned pentagons in a short link
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary Window

def StepRun (n : ℕ) : Prop :=
  ∀ i j k : Index n, j ≠ 0 → i ≠ k →
    (i = 0 + 1 ∨ 0 = i + 1) → (j = i + 1 ∨ i = j + 1) →
    (k = j + 1 ∨ j = k + 1) →
    ∃ b : Index n, ∀ l : Index n, 1 ≤ l.val → l.val ≤ 4 →
      -(b+l) = 0 ∨ -(b+l) = i ∨ -(b+l) = j ∨ -(b+l) = k

theorem six_steps : StepRun 1 := by unfold StepRun; decide +kernel
theorem seven_steps : StepRun 2 := by unfold StepRun; decide +kernel

include geo in
theorem FiveChecks.linked_four (h : FiveChecks R) (size : 6 ≤ G.degree a) (limit : G.degree a ≤ 7)
    (ax : G.Adj a x) (ay : G.Adj a y) (az : G.Adj a z) (at' : G.Adj a t)
    (dx : G.degree x = 5) (dy : G.degree y = 5) (dz : G.degree z = 5) (dt : G.degree t = 5)
    (xy : G.Adj x y) (yz : G.Adj y z) (zt : G.Adj z t) (xz : z ≠ x) (yt : y ≠ t) :
    False := by
  let d : G.Dart := ⟨(a,x),ax⟩
  have move {n : ℕ} (num : G.degree d.fst = n + 5) (test : StepRun n) :
      ∃ b : Index n, ∀ i : Index n, 1 ≤ i.val → i.val ≤ 4 →
        G.degree (petal R d (-(b+i))) = 5 := by
    have read := petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial
    obtain ⟨i,ei⟩ := WheelNeighborhood.covers R d geo.cyclic num ay
    obtain ⟨j,ej⟩ := WheelNeighborhood.covers R d geo.cyclic num az
    obtain ⟨k,ek⟩ := WheelNeighborhood.covers R d geo.cyclic num at'
    change petal R d i = y at ei
    change petal R d j = z at ej
    change petal R d k = t at ek
    have start : petal R d (0 : Index n) = x := rfl
    obtain ⟨b,hb⟩ := test i j k
      (by rintro rfl; exact xz (ej.symm.trans start))
      (by rintro rfl; exact yt (ei.symm.trans ek))
      ((read 0 i).mp (by rwa [start,ei])) ((read i j).mp (by rwa [ei,ej]))
      ((read j k).mp (by rwa [ej,ek]))
    refine ⟨b,fun l lo hi => ?_⟩
    rcases hb l lo hi with e|e|e|e
    · rwa [e,start]
    · rwa [e,ei]
    · rwa [e,ej]
    rwa [e,ek]
  rcases (show G.degree d.fst = 6 ∨ G.degree d.fst = 7 from
    show G.degree a = 6 ∨ G.degree a = 7 by omega) with six|seven
  · obtain ⟨b,hb⟩ := move six six_steps
    apply h.stop d six shortFan shortFan_works rfl b
    intro i
    fin_cases i <;> first | exact .inl rfl | exact .inr (hb _ (by decide) (by decide))
  obtain ⟨b,hb⟩ := move seven seven_steps
  apply h.stop d seven fourFan fourFan_works rfl b
  intro i
  fin_cases i <;> first | exact .inl rfl | exact .inr (hb _ (by decide) (by decide))

include geo in
theorem linked_four (h : Guards R) (size : 6 ≤ G.degree a) (limit : G.degree a ≤ 7)
    (ax : G.Adj a x) (ay : G.Adj a y) (az : G.Adj a z) (at' : G.Adj a t)
    (dx : G.degree x = 5) (dy : G.degree y = 5) (dz : G.degree z = 5) (dt : G.degree t = 5)
    (xy : G.Adj x y) (yz : G.Adj y z) (zt : G.Adj z t) (xz : z ≠ x) (yt : y ≠ t) :
    False :=
  FiveChecks.linked_four geo (h.checks geo) size limit ax ay az at' dx dy dz dt xy yz zt xz yt

end
end FourColor.Augment.Local.Straight.Surround
