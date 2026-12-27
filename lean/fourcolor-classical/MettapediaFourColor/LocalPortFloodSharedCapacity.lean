import MettapediaFourColor.LocalPortFloodBeltGain

/-!
# At most one outside site per oriented edge of a link
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) {v p : W}

/-- The two triangles incident with the same edge have opposite sides. -/
def Seat (R : Data H) (v p s : W) :=
  ∃ y, Corner R v s y ∧ Corner R s p y

include geo in
theorem seat_of_shared (m : SharedSite H v p) : ∃ s, Seat R v p s := by
  obtain ⟨far,s,y,d,a,b,l,r⟩ := m
  have adj := (square geo a l r.symm b.symm (fun h => far (.inl h.symm)) d).resolve_left
    (fun h => far (.inr h))
  have side {s y} (e : H.Adj p s) (f : H.Adj p y) (t : H.Adj s y)
      (u : Corner R v s y) : Seat R v p s := by
    refine ⟨y,u,?_⟩
    exact (geo.triangle_facial _ _ _ e.symm f t.symm).resolve_right (fun k =>
      far (.inl (corner_right_unique (Corner.rotate R geo.triangular u) k)))
  rcases geo.triangle_facial v s y l.symm adj r with t|t
  · exact ⟨s,side a b adj t⟩
  exact ⟨y,side b a adj.symm t⟩

omit [H.LocallyFinite] in
theorem Seat.unique {p' s} (a : Seat R v p s) (b : Seat R v p' s) : p = p' := by
  obtain ⟨y,e,f⟩ := a
  obtain ⟨z,l,r⟩ := b
  obtain rfl := corner_right_unique e l
  exact corner_left_unique f r

include geo in
theorem shared_capacity (A : Finset W) (all : ∀ p ∈ A, SharedSite H v p) :
    A.card ≤ H.degree v := by
  classical
  choose t u using fun p h => seat_of_shared geo (all p h)
  rw [← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn (fun p => if h : p ∈ A then t p h else v)
  · intro p h
    have m : p ∈ A := h
    simp only [SetLike.mem_coe,m,↓reduceDIte,mem_neighborFinset]
    obtain ⟨_,e,_⟩ := u p m
    exact e.1
  intro p h q k eq
  have i : p ∈ A := h
  have j : q ∈ A := k
  simp only [i,j,↓reduceDIte] at eq
  exact (u p i).unique (eq.symm ▸ u q j)

end Flood

end
end FourColor.Augment.Local.Port.Height
