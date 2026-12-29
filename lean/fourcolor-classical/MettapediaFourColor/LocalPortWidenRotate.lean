import MettapediaFourColor.LocalPortWidenCap

/-!
# Gluing a wheel into a common exterior
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

def touches {k : ℕ} [NeZero k] (z : Fin k → W) (i : Fin k) (v : W) : Prop :=
  v = z i ∨ v = z (i+1)

theorem advances (n : ℕ) (i : Fin (2 * n + 3)) : i+1 ≠ i := by
  intro e
  have t := congrArg Fin.val e
  rw [Fin.val_add_one] at t
  split at t
  · rename_i h
    rw [h,Fin.val_last] at t
    omega
  omega

theorem attach {n : ℕ} {h : Ink} (k : H.Coloring Ink) (z : Fin (2 * n + 3) → W)
    (pat : OneGap n (k ∘ z) h) :
    ∃ full : (WheelColouring.graph H (·+1) (touches z) (advances n)).Coloring Ink,
      (∀ v, full (.inl v) = k v) ∧ full (.inr none) = h := by
  obtain ⟨r,g⟩ := cap pat
  let w : WheelColouring.Witness (·+1) (touches z) (k : W → Ink) :=
    ⟨h,r,fun i => (g i).1,fun i => (g i).2.2.2,by
      rintro i v (rfl|rfl)
      · exact (g i).2.1
      · exact (g i).2.2.1⟩
  exact ⟨WheelColouring.extend H _ _ (advances n) k w,fun _ => rfl,rfl⟩

theorem turn {g : Fin 7 → Ink} {h : Ink} (j : Fin 7)
    (f : OneGap 2 (fun i => g (i + j)) h) :
    ∃ r, Cap g h r := by
  obtain ⟨r,t⟩ := cap f
  refine ⟨fun i => r (i-j),fun i => ?_⟩
  have a := t (i-j)
  simp only [sub_add_cancel,show i - j + 1 = i + 1 - j by abel] at a
  exact a

theorem seven {g : Fin 7 → Ink} (j : Fin 7)
    (ok : ∀ i, g i ≠ g (i + 1))
    (step : g (2 + j) = g j) (again : g (4 + j) = g j) :
    ∃ h r, Cap g h r := by
  apply Exists.intro (g j)
  apply turn j
  have s (i : Fin 7) : g (i + j) ≠ g ((i+1) + j) := by
    rw [add_right_comm]
    exact ok _
  have x := s 4
  have y := s 6
  rw [again] at x
  rw [show (6:Fin 7)+1 = 0 by decide,zero_add] at y
  refine ⟨?_,x,y.symm,s 5⟩
  intro i b u k
  change g (u+j) = g j
  interval_cases i
  · rw [show u = 0 from Fin.ext k,zero_add]
  · rw [show u = 2 from Fin.ext k,step]
  rw [show u = 4 from Fin.ext k,again]

end
end FourColor.Augment.Local.Port.Vertex.Widen
