import MettapediaFourColor.StraightPoleStairColour

/-!
# Distinct visits around a large vertex leave a gap between end marks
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

open Fin.NatCast

def NoStair (R : Data G) : Prop :=
  ∀ ⦃a z t⦄, 7 ≤ G.degree a → Corner R a z t → LastSite G z t → SingleSite G a t → False

include geo
variable {n : ℕ} (d : G.Dart) (deg : G.degree d.fst = n + 5)
    (alone : ApartBare G) (high : 7 ≤ G.degree d.fst)
local notation "z" => (petal R d : Index n → W)

include deg alone

/-- After a marked site, a second mark must be a singleton. -/
theorem single_after_alone (i : Index n)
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
  have same : p = q := by
    by_contra n
    exact alone ⟨hp,hq,n,_,e.symm,both.symm⟩
  exact miss (same.symm ▸ f)

include high in
theorem last_spaced (shut : NoStair R) (i : Index n)
    (l : LastSite G (z i) (z (i + 1)))
    (r : LastSite G (z (i + 1)) (z (i + 1 + 1))) : False := by
  have one := single_after_alone geo d deg alone (i + 1) (by rwa [add_sub_cancel_right]) r
  have step : WheelNeighborhood.next (NeZero.pos (n + 5)) i = i + 1 := by
    apply Fin.ext
    simp [WheelNeighborhood.next, Fin.val_add]
  have c := WheelNeighborhood.corner R d geo.cyclic deg (NeZero.pos _) i
  rw [step] at c
  exact shut high c l one

end
end FourColor.Augment.Local.Straight.Surround
