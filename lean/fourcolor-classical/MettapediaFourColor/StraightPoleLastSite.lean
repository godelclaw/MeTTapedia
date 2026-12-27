import MettapediaFourColor.StraightPoleSingleSite

/-!
# A large vertex counts the last site of each two-step contact
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Fin.NatCast

def LastSite (G : SimpleGraph W) [G.LocallyFinite] (z t : W) :=
  ∃ p, BareFive G p ∧ G.Adj z p ∧ ¬G.Adj t p

include geo
variable {n : ℕ} (d : G.Dart) (deg : G.degree d.fst = n + 5)
    (cov : Covered G) (free : NoTriangle G) (high : 7 ≤ G.degree d.fst)
local notation "z" => (petal R d : Index n → W)

include deg cov free

/-- After a marked site, a second mark must be a singleton. -/
theorem single_after (i : Index n)
    (prev : LastSite G (z (i - 1)) (z i))
    (now : LastSite G (z i) (z (i + 1))) : SingleSite G d.fst (z i) := by
  obtain ⟨p,hp,e,miss⟩ := prev
  obtain ⟨q,hq,f,off⟩ := now
  refine ⟨_,hq,f,?_⟩
  intro y zy ya yq
  obtain ⟨j,eq⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n + 5) deg ya.symm
  have t : z j = y := eq
  subst y
  have edge := petal_edge_iff R d geo.cyclic (n := n) deg geo.triangular geo.triangle_facial
  rcases (edge i j).mp zy with a|b
  · exact off (by rwa [← a])
  have eq : j = i - 1 := by rw [b]; abel
  have both : G.Adj (z (i - 1)) q := eq ▸ yq
  have same := one_bare geo cov free hp hq e both
  exact miss (same.symm ▸ f)

include high in
theorem no_three_last (i : Index n)
    (l : LastSite G (z (i - 1)) (z (i - 1 + 1)))
    (m : LastSite G (z i) (z (i + 1)))
    (r : LastSite G (z (i + 1)) (z (i + 1 + 1))) : False := by
  rw [sub_add_cancel] at l
  have first := single_after geo d deg cov free i l m
  have second := single_after geo d deg cov free (i + 1) (by rwa [show i + 1 - 1 = i by abel]) r
  have edge := petal_edge_iff R d geo.cyclic (n := n) deg geo.triangular geo.triangle_facial
  exact no_next_single geo cov free high (petal_adjacent R d i)
    (petal_adjacent R d (i + 1)) ((edge _ _).mpr (.inl rfl)) first second

end
end FourColor.Augment.Local.Straight.Surround
