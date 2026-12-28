import MettapediaFourColor.StraightPoleDecagonWords

/-!
# Choosing the start of a four-run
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


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

include geo

theorem anchor_four {n : ℕ} (num : G.degree a = n+5) (run : runFour G a) :
    ∃ d : G.Dart, d.fst = a ∧ ∀ i : Index n, i ∈ ({0,1,2,3} : Finset (Index n)) →
      G.degree (petal R d i) = 5 := by
  obtain ⟨x,y,z,t,ax,ay,az,at',xy,yz,zt,xz,yt,dx,dy,dz,dt⟩ := run
  let d : G.Dart := ⟨(a,x),ax⟩
  have deg : G.degree d.fst = n+5 := num
  have read := petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial
  obtain ⟨i,ei⟩ := WheelNeighborhood.covers R d geo.cyclic deg ay
  obtain ⟨j,ej⟩ := WheelNeighborhood.covers R d geo.cyclic deg az
  obtain ⟨k,ek⟩ := WheelNeighborhood.covers R d geo.cyclic deg at'
  let s : Index n → W := petal R d
  change s i = y at ei
  change s j = z at ej
  change s k = t at ek
  have e0 : s 0 = x := rfl
  have fst := (read 0 i).mp (show G.Adj (s 0) (s i) by rwa [e0,ei])
  have snd := (read i j).mp (show G.Adj (s i) (s j) by rwa [ei,ej])
  have trd := (read j k).mp (show G.Adj (s j) (s k) by rwa [ej,ek])
  have jj : j ≠ 0 := by rintro rfl; exact xz (e0.symm.trans ej)
  have ik : i ≠ k := by rintro rfl; exact yt (ei.symm.trans ek)
  have fire (l : Index n) (hl : l = 0 ∨ l = i ∨ l = j ∨ l = k) :
      G.degree (petal R d l) = 5 := by
    change G.degree (s l) = 5
    rcases hl with rfl|rfl|rfl|rfl
    · exact dx
    · rwa [ei]
    · rwa [ej]
    rwa [ek]
  rcases fst with a1 | a1
  · have a2 : j = i+1 := snd.resolve_right (fun v => jj (add_right_cancel (v.symm.trans a1)))
    have a3 : k = j+1 := trd.resolve_right (fun v => ik (add_right_cancel (a2.symm.trans v)))
    refine ⟨d,rfl,?_⟩
    intro l mem
    apply fire
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl (by rw [a1,zero_add]))
    · exact .inr (.inr (.inl (by rw [a2,a1]; abel)))
    exact .inr (.inr (.inr (by rw [a3,a2,a1]; abel)))
  have a2 : i = j+1 := snd.resolve_left (fun v => jj (v.trans a1.symm))
  have a3 : j = k+1 := trd.resolve_left (fun v => ik (a2.trans v.symm))
  refine ⟨WheelNeighborhood.around R d k.val,WheelNeighborhood.around_fst R d _,?_⟩
  intro l mem
  rw [petal_turn geo d deg]
  apply fire
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact .inr (.inr (.inr (add_zero _)))
  · exact .inr (.inr (.inl a3.symm))
  · exact .inr (.inl (by rw [a2,a3]; abel))
  exact .inl (by rw [a1,a2,a3]; abel)

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
