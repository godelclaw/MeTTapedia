import MettapediaFourColor.HexTurnWings

/-!
# One selected opposite edge in every hexagon
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {I A B : Type} {a : I → Fin 3 → A} {b : I → Fin 3 → B}
  {flip : Side I → Side I}

theorem lit (dist : ∀ i, Function.Injective (a i)) (t : Port I) :
    ∃ x, flux a x t = 1 := by
  classical
  have side (i : I) (k : Fin 3) : ∃ x, eval a x i (step k) = 1 := by
    refine ⟨fun u => if u = a i (step k) then 1 else 0,?_⟩
    have d : a i (step (step k)) ≠ a i (step k) :=
      fun h => (by decide : ∀ k, step (step k) ≠ step k) k (dist i h)
    simp [eval,gap,d]
  rcases t with ⟨⟨i,_|k⟩,r⟩
  · exact side i r
  fin_cases r
  · exact side i k
  · exact ⟨fun _ => 1,rfl⟩
  exact ⟨fun _ => 1,rfl⟩

def Pulse.wiring (h : Pulse b a flip) (dist : ∀ i, Function.Injective (a i)) :
    Wiring (Cell I) where
  mate := join flip
  twice := h.back
  apart := h.apart dist
  covered := by
    intro t
    obtain ⟨x,u⟩ := lit dist t
    exact ⟨flux a x,u,h.same _,flux_even a x⟩

/-- Zero at the chosen port and one at each of its two companions. -/
def active (k : Cell I → Fin 3) (t : Port I) : F2 :=
  if k t.1 = t.2 then 0 else 1

theorem active_sum (k : Cell I → Fin 3) (t : Cell I) :
    active k (t,0) + active k (t,1) + active k (t,2) = 0 := by
  exact (by decide : ∀ r : Fin 3,
    (if r = 0 then (0 : F2) else 1) + (if r = 1 then 0 else 1) +
      (if r = 2 then 0 else 1) = 0) (k t)

theorem Pulse.pick [Finite I] (h : Pulse b a flip)
    (dist : ∀ i, Function.Injective (a i)) :
    ∃ k, ∀ t, active k (join flip t) = active k t := by
  obtain ⟨k,matchAt⟩ := select (h.wiring dist)
  have carry (t : Port I) (eq : k t.1 = t.2) : k (join flip t).1 = (join flip t).2 := by
    rcases t with ⟨i,r⟩
    change k i = r at eq
    obtain ⟨j,e⟩ := matchAt i
    change join flip (i,k i) = (j,k j) at e
    rw [← eq,e]
  refine ⟨k,fun t => ?_⟩
  have equ : k (join flip t).1 = (join flip t).2 ↔ k t.1 = t.2 := by
    refine ⟨fun e => ?_,carry t⟩
    simpa only [h.back t] using carry _ e
  simp only [active,equ]

end
end FourColor.HexTurn.Net
