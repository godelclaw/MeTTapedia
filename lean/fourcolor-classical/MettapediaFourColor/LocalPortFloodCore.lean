import MettapediaFourColor.LocalPortFloodRestore

/-!
# A residual set after exhausting all four-position deletions
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y : Finset W} {x y a b : W}

/-- The anchors alone must be independent. No order of deletions is supplied. -/
theorem core (pl : Disks H) (link : Linked H S)
    (base : ∀ i ∈ Y, ∀ j ∈ Y, i ∈ S → j ∈ S → ¬H.Adj i j)
    (no : ¬∃ p, Holds H S Y p) :
    ∃ U ⊆ Y, (∀ i ∈ Y, i ∈ S → i ∈ U) ∧ (∃ i ∈ U, i ∉ S) ∧
      ∀ i ∈ U, i ∉ S → ¬Exits H S U i := by
  classical
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases h : ∃ i ∈ Y, i ∉ S ∧ Exits H S Y i
    · obtain ⟨i,m,e,t⟩ := h
      have sub := Finset.erase_subset i Y
      obtain ⟨U,u,pin,w,z⟩ := ih _ (Finset.erase_ssubset m)
        (fun j a k b => base j (sub a) k (sub b)) (by
          rintro ⟨p,hp⟩
          exact no (restore pl link e t hp))
      exact ⟨U,u.trans sub,fun j n r => pin _ (Finset.mem_erase.mpr
        ⟨fun eq => e (eq ▸ r),n⟩) r,w,z⟩
    refine ⟨Y,Finset.Subset.refl _,fun _ n _ => n,?_,fun i m off t => h ⟨i,m,off,t⟩⟩
    by_contra! empty
    exact no ⟨fun _ => 0,fun _ _ e l r => (base _ l _ r (empty _ l) (empty _ r) e).elim,
      fun _ _ _ _ => rfl⟩

variable [H.LocallyFinite]

theorem one (small : H.degree y ≤ 5) (d : x ∉ U) (e : H.Adj y x) : Exits H S U y := by
  classical
  refine ⟨(H.neighborFinset y).erase x,?_,fun _ m =>
    (mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp m).2,fun i m t => .inl ?_⟩
  · rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr e),card_neighborFinset_eq_degree]
    omega
  exact Finset.mem_erase.mpr ⟨fun k => d (k ▸ m),(mem_neighborFinset _ _ _).mpr t⟩

theorem two (small : H.degree y ≤ 6) (d : x ∉ U) (e : H.Adj y x)
    (u : a ≠ x) (t : H.Adj y a) (spare : a ∉ U ∨ a ∈ S ∧ ∃ i ∈ S,
      H.Adj y i ∧ i ≠ x ∧ i ≠ a) : Exits H S U y := by
  classical
  let T := (H.neighborFinset y).erase x
  have v : a ∈ T := Finset.mem_erase.mpr ⟨u,(mem_neighborFinset _ _ _).mpr t⟩
  refine ⟨T.erase a,?_,fun _ m =>
    (mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp m).2).2,?_⟩
  · rw [Finset.card_erase_of_mem v]
    unfold T
    rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr e),card_neighborFinset_eq_degree]
    omega
  intro i m r
  by_cases f : i = a
  · subst i
    obtain ⟨s,j,l,k,b,c⟩ := spare.resolve_left fun z => z m
    exact .inr ⟨s,j,Finset.mem_erase.mpr ⟨c,Finset.mem_erase.mpr
      ⟨b,(mem_neighborFinset _ _ _).mpr k⟩⟩,l⟩
  exact .inl (Finset.mem_erase.mpr ⟨f,Finset.mem_erase.mpr
    ⟨fun k => d (k ▸ m),(mem_neighborFinset _ _ _).mpr r⟩⟩)

end Flood

end
end FourColor.Augment.Local.Port.Height
