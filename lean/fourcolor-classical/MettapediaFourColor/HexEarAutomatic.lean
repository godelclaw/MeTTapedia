import MettapediaFourColor.HexEarArcs
import MettapediaFourColor.HexEarExclude

/-!
# Neighbour counts supply the whole reduction
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W} {ρ : Data H}

variable [H.LocallyFinite] (e : Seam H A B z z')

theorem spare (x a b c d : W) (n : 5 ≤ H.degree x) :
    ∃ i, H.Adj x i ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  classical
  by_contra no
  have sub : H.neighborFinset x ⊆ {a,b,c,d} := by
    intro i h
    have m := (mem_neighborFinset H x i).mp h
    by_contra k
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at k
    exact no ⟨i,m,k⟩
  have tiny : ({a,b,c,d} : Finset W).card ≤ 4 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    simp
  have low := (Finset.card_le_card sub).trans tiny
  rw [card_neighborFinset_eq_degree] at low
  omega

include e
omit [H.LocallyFinite] in
theorem Seam.locate (a : H.Adj (z 0) x) (t : x ≠ z' 0)
    (l : x ≠ z 1) (r : x ≠ z 5) : x ∈ A := by
  by_contra n
  have out : x ∈ kept B z' := fun h =>
    t ((show x = z' 0 ∨ x ∈ B from h).resolve_right (fun k =>
      e.second.cut (.inl rfl) k a))
  obtain ⟨j,rfl⟩ := e.first.all x out n
  rcases e.first.chord _ _ a with p|p
  · exact l (congrArg z p)
  · exact r (congrArg z ((show ∀ j : Fin 6, 0 = j+1 → j = 5 by decide +kernel) j p))

theorem Seam.wide (n : 5 ≤ H.degree (z 0)) : Wide H A z 0 := by
  obtain ⟨i,g,t,l,r,_⟩ := spare (z 0) (z' 0) (z 1) (z 5) (z 0) n
  obtain ⟨j,h,u,m,q,d⟩ := spare (z 0) (z' 0) (z 1) (z 5) i n
  exact ⟨i,⟨e.locate g t l r,g⟩,j,⟨e.locate h u m q,h⟩,d.symm⟩

theorem Seam.deep [Finite W] (geo : WheelGeometricDomain.Data ρ)
    (conn : H.Connected) (n : 3 ≤ A.ncard) (op : Wide H A z 3) : Deep H A z := by
  have u := e.wide (geo.minimum_degree _)
  apply deep_of_wide geo e.first.symm u op conn n 0
  obtain ⟨v,h,_⟩ := u
  exact ⟨⟨v,h.1,h.2⟩,z' 0,.inl rfl,e.join⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
