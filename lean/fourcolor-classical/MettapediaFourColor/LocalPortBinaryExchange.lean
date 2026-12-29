import MettapediaFourColor.LocalPortBinaryFiber

/-!
# Choose a whole binary component cut from its two end gaps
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

open Trail
variable {z : Fin 6 → W} {x y u v : Bits} {i j : Fin 6}

def changeAt (y : Bits) (i j : Fin 6) : Bits :=
  fun k => y k + if between i j k then 1 else 0

def Along (x y : Bits) (i j : Fin 6) :=
  x i = x (j+1) ∧ x (i+1) = x j ∧ ¬ Chamber.Fill (pair x (changeAt y i j))

instance (x y : Bits) (i j : Fin 6) : Decidable (Along x y i j) := by
  unfold Along
  infer_instance

theorem adjusted {v : W → F2} (f : Fits H X Y) (flat : Barrier.respects H X v) :
    Fits H X (Y+v) := by
  intro r s e d
  simp only [Pi.add_apply,flat e d]
  exact fun h => f e d (add_right_cancel h)

theorem take (disk : Divides H z) (h : Offer H z X y)
    (s : Trail.Sides H z X i j) : Offer H z X (changeAt y i j) := by
  obtain ⟨v,f,k⟩ := s.divide disk s.apart
  obtain ⟨Y,g,rfl⟩ := h
  refine ⟨Y+v,adjusted g f,?_⟩
  funext t
  change Y (z t) + v (z t) = Y (z t) + if between i j t then 1 else 0
  by_cases a : between i j t
  · rw [ite_eq_left a, (show ∀ x : F2, x ≠ 0 → x = 1 by decide +kernel) _ ((k t).mpr a)]
  rw [ite_eq_right a,show v (z t) = 0 from Classical.byContradiction fun d => a ((k t).mp d)]

theorem Tight.rules (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = x)
    (h : Offer H z X y) (s : Trail.Sides H z X i j) : Along x y i j := by
  obtain ⟨Y,g,r⟩ := take d.divides h s
  rw [← e]
  refine ⟨Chamber.Layer.mono (H := H) (b := X) s.2.1,Chamber.Layer.mono (H := H) (b := X) s.2.2,?_⟩
  rw [← r]
  exact t _ g

theorem Tight.step (d : PlanarCuts H z) (t : Tight H z X) (e : X ∘ z = x)
    (h : Offer H z X y) (move : x i ≠ x (i + 1)) :
    ∃ j, Trail.Sides H z X i j ∧ Along x y i j := by
  have b : X (z i) ≠ X (z (i+1)) := by rwa [← e] at move
  obtain ⟨j,s⟩ := has_partner d b
  exact ⟨j,s,t.rules d e h s⟩

def Yields (x y : Bits) (i j : Fin 6) (u : Bits) :=
  changeAt y i j = u ∨ x + changeAt y i j = u

instance (x y : Bits) (i j : Fin 6) (u : Bits) : Decidable (Yields x y i j u) := by
  unfold Yields
  infer_instance

theorem accept (d : PlanarCuts H z) (e : X ∘ z = x) (h : Offer H z X y)
    (s : Trail.Sides H z X i j) (v : Yields x y i j u) : Offer H z X u := by
  have w := take d.divides h s
  exact v.elim (fun eq => eq ▸ w) (fun eq => eq ▸ w.third e)

end
end FourColor.Augment.Local.Port.Vertex.Binary
