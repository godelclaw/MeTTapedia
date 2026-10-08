import MettapediaFourColor.FacialComponentBoundary
import Mettapedia.GraphTheory.Kempe.BoundaryProfile

/-!
# Interpreting joint finite boundary profiles in spherical geometry

Finite labels read whole actual current components. The spherical collar
derives noncrossing for these labels, including the joint constraint on
complementary pairs. No favourable profile or successful repair is assumed.
-/

namespace FourColor.FacialBoundaryProfile

open SimpleGraph KempeBoundaryProfile Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

variable {V : Type} {W α : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
  {data : Data G} {n : ℕ}

variable (s : FacialComponentBoundary.Collar H data n)
  (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
  (planar : (SimpleGraphBridge.rotationHypermap data).Planar)

include cyclic connected planar in
/-- Alternating connections for one pair must belong to the same
component. Distinct labelled blocks cannot cross. -/
theorem same_pair (C : H.Coloring α) (a b : α)
    (u x v y : Fin n) (ux : u < x) (xv : x < v) (vy : v < y)
    (au : C (s.port u) = a ∨ C (s.port u) = b)
    (ax : C (s.port x) = a ∨ C (s.port x) = b)
    (av : C (s.port v) = a ∨ C (s.port v) = b)
    (ay : C (s.port y) = a ∨ C (s.port y) = b)
    (uv : label C a b s.port u = label C a b s.port v)
    (xy : label C a b s.port x = label C a b s.port y) :
    label C a b s.port u = label C a b s.port x := by
  classical
  let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨s.port u,au⟩
  let L := (C.bicoloredSubgraph a b).connectedComponentMk ⟨s.port x,ax⟩
  have mu : s.port u ∈ C.kempeComponentSet a b K := C.mem_kempeComponentSet_self au
  have mx : s.port x ∈ C.kempeComponentSet a b L := C.mem_kempeComponentSet_self ax
  have mv := (connected_iff C a b s.port u v au av).mp uv
  have my := (connected_iff C a b s.port x y ax ay).mp xy
  by_contra different
  have apart : K ≠ L := by
    intro same
    exact different ((label_exact C a b s.port u x K L mu mx).mpr same)
  exact s.same_pair cyclic connected planar C a b K L apart u x v y ux xv vy mu mv mx my

include cyclic connected planar in
/-- Complementary profiles constrain each other in the same colouring;
two independent marginal choices would lose this implication. -/
theorem complementary (C : H.Coloring α) (a b c d : α)
    (apart : ∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False)
    (u x v y : Fin n) (ux : u < x) (xv : x < v) (vy : v < y)
    (au : C (s.port u) = a ∨ C (s.port u) = b)
    (ax : C (s.port x) = c ∨ C (s.port x) = d)
    (av : C (s.port v) = a ∨ C (s.port v) = b)
    (ay : C (s.port y) = c ∨ C (s.port y) = d)
    (uv : label C a b s.port u = label C a b s.port v)
    (xy : label C c d s.port x = label C c d s.port y) : False := by
  let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨s.port u,au⟩
  let L := (C.bicoloredSubgraph c d).connectedComponentMk ⟨s.port x,ax⟩
  exact s.complementary cyclic connected planar C a b c d apart K L
    u x v y ux xv vy (C.mem_kempeComponentSet_self au)
      ((connected_iff C a b s.port u v au av).mp uv)
      (C.mem_kempeComponentSet_self ax)
      ((connected_iff C c d s.port x y ax ay).mp xy)

end FourColor.FacialBoundaryProfile
