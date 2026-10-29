import MettapediaFourColor.FacialComponentBoundary

/-!
# Reflecting a supplied order of actual Kempe components

Complementary component separation is supplied by a spherical collar.
It is unchanged by reversing the cyclic order of eight boundary ports,
even when the chosen linear interval does not include the closing turn
at the collar centre. The reflection acts on port names, retaining the
same whole exterior graph, colouring and actual connected components.
-/

namespace FourColor.KempeBoundaryOrder

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

variable {W α : Type*} {H : SimpleGraph W} {n : ℕ}

/-- The actual complementary component relation, at every whole field. -/
def Separation (port : Fin n → W) : Prop :=
  ∀ (C : H.Coloring α) (a b c d : α),
    (∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False) →
    ∀ (K : (C.bicoloredSubgraph a b).ConnectedComponent)
      (L : (C.bicoloredSubgraph c d).ConnectedComponent)
      (u x v y : Fin n), u < x → x < v → v < y →
      port u ∈ C.kempeComponentSet a b K →
      port v ∈ C.kempeComponentSet a b K →
      port x ∈ C.kempeComponentSet c d L →
      port y ∉ C.kempeComponentSet c d L

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {data : Data G}

theorem of_collar (s : FacialComponentBoundary.Collar H data n)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar) :
    Separation (H := H) (α := α) s.port :=
  s.complementary cyclic connected planar

def reflect : Fin 8 ≃ Fin 8 where
  toFun := ![2,1,0,7,6,5,4,3]
  invFun := ![2,1,0,7,6,5,4,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Classification of port order only; there is no colouring enumeration. -/
theorem reflect_order (u x v y : Fin 8) (ux : u < x) (xv : x < v) (vy : v < y) :
    (reflect u < reflect y ∧ reflect y < reflect v ∧ reflect v < reflect x) ∨
    (reflect x < reflect u ∧ reflect u < reflect y ∧ reflect y < reflect v) ∨
    (reflect v < reflect x ∧ reflect x < reflect u ∧ reflect u < reflect y) ∨
    (reflect y < reflect v ∧ reflect v < reflect x ∧ reflect x < reflect u) := by
  exact (by decide +kernel : ∀ u x v y : Fin 8, u < x → x < v → v < y →
    (reflect u < reflect y ∧ reflect y < reflect v ∧ reflect v < reflect x) ∨
    (reflect x < reflect u ∧ reflect u < reflect y ∧ reflect y < reflect v) ∨
    (reflect v < reflect x ∧ reflect x < reflect u ∧ reflect u < reflect y) ∨
    (reflect y < reflect v ∧ reflect v < reflect x ∧ reflect x < reflect u)) u x v y ux xv vy

theorem reflected {port : Fin 8 → W} (separate : Separation (H := H) (α := α) port) :
    Separation (H := H) (α := α) (port ∘ reflect) := by
  intro C a b c d apart K L u x v y ux xv vy mu mv mx my
  have reverse : ∀ e, (e = c ∨ e = d) → (e = a ∨ e = b) → False :=
    fun e hcd hab => apart e hab hcd
  rcases reflect_order u x v y ux xv vy with h | h | h | h
  · exact separate C a b c d apart K L (reflect u) (reflect y) (reflect v) (reflect x)
      h.1 h.2.1 h.2.2 mu mv my mx
  · exact separate C c d a b reverse L K (reflect x) (reflect u) (reflect y) (reflect v)
      h.1 h.2.1 h.2.2 mx my mu mv
  · exact separate C a b c d apart K L (reflect v) (reflect x) (reflect u) (reflect y)
      h.1 h.2.1 h.2.2 mv mu mx my
  · exact separate C c d a b reverse L K (reflect y) (reflect v) (reflect x) (reflect u)
      h.1 h.2.1 h.2.2 my mx mv mu

theorem reflect_next (i : Fin 8) : reflect (i+1) + 1 = reflect i := by
  exact (by decide +kernel : ∀ i : Fin 8, reflect (i+1) + 1 = reflect i) i

theorem reflected_edges {port : Fin 8 → W}
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1))) :
    ∀ i : Fin 8, H.Adj ((port ∘ reflect) i) ((port ∘ reflect) (i+1)) := by
  intro i
  simpa only [Function.comp_apply,reflect_next] using (edges (reflect (i+1))).symm

end FourColor.KempeBoundaryOrder
