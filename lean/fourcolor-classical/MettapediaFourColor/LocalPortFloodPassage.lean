import MettapediaFourColor.LocalPortFloodGuard
import MettapediaFourColor.LocalPortFloodShort
import MettapediaFourColor.ExceptionalCoreCollision
import MettapediaFourColor.WheelGeometricDomain

/-!
# Skipping a contiguous part of a link
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y X : Finset W} {a b d v i j w : W}

/-- Each edge has room for at most two common neighbours. -/
def Sides (H : SimpleGraph W) :=
  ∀ ⦃u v t x y⦄, H.Adj u v → H.Adj u t → H.Adj v t →
    H.Adj u x → H.Adj v x → H.Adj u y → H.Adj v y → x ≠ t → y ≠ t → x = y

open SimpleGraphDartRotation ExceptionalCoreCollision

theorem sides [H.LocallyFinite] {R : Data H}
    (geo : WheelGeometricDomain.Data R) : Sides H := by
  intro u v t x y uv ut vt ux vx uy vy xt yt
  rcases geo.triangle_facial _ _ _ uv vt ut.symm with r|r <;>
    rcases geo.triangle_facial _ _ _ uv vx ux.symm with p|p <;>
    rcases geo.triangle_facial _ _ _ uv vy uy.symm with q|q
  all_goals first
    | exact corner_right_unique p q
    | exact corner_left_unique p q
    | exact (xt (corner_right_unique p r)).elim
    | exact (xt (corner_left_unique p r)).elim
    | exact (yt (corner_right_unique q r)).elim
    | exact (yt (corner_left_unique q r)).elim

def Passage (H : SimpleGraph W) (u : W) (S : Set W) :=
  ∀ (P : W → Prop),
    (∀ i j, H.Adj u i → H.Adj u j → i ∉ S → j ∉ S → H.Adj i j → P i → P j) →
    ∀ i j, H.Adj u i → H.Adj u j → i ∉ S → j ∉ S → P i → P j

theorem Around.first (row : Around H) (u a : W) :
    Passage H u {a} := row u a

/-- After skipping t, its neighbour v has at most one neighbour left
in the link of u. It cannot be needed to connect two other sites. -/
theorem Passage.add {u t} (p : Passage H u S) (side : Sides H)
    (ut : H.Adj u t) (tv : H.Adj t v) (gone : t ∈ S) :
    Passage H u (insert v S) := by
  intro P step i j ui uj xi xj start
  let Q := fun x => x = v → ∀ y, H.Adj u y → H.Adj v y → y ∉ S → P y
  let R := fun x => (x ≠ v → P x) ∧ Q x
  have move (x y) (ux : H.Adj u x) (uy : H.Adj u y)
      (nx : x ∉ S) (ny : y ∉ S) (edge : H.Adj x y) (r : R x) : R y := by
    constructor
    · intro hy
      by_cases eq : x = v
      · exact r.2 eq y uy (eq ▸ edge) ny
      exact step x y ux uy (fun h => h.elim eq nx) (fun h => h.elim hy ny) edge (r.1 eq)
    intro eq z uz vz nz
    subst y
    have same := side uy ut tv.symm ux edge.symm uz vz
      (fun h => nx (h ▸ gone)) (fun h => nz (h ▸ gone))
    exact same ▸ r.1 edge.ne
  have a : i ≠ v := fun h => xi (.inl h)
  exact (p R move i j ui uj (fun h => xi (.inr h)) (fun h => xj (.inr h))
    ⟨fun _ => start,fun h => (a h).elim⟩).1 (fun h => xj (.inl h))

end Flood

end
end FourColor.Augment.Local.Port.Height
