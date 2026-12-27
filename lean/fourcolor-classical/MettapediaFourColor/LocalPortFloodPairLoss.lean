import MettapediaFourColor.LocalPortFloodSplitGain

/-!
# A seven with two losses has no room for a third or for a repeated anchor
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] {S : Set W} {U : Finset W} {x y a b v : W}

theorem three (small : H.degree y ≤ 7) (d : x ∉ U) (e : H.Adj y x)
    (u : a ≠ x) (t : H.Adj y a) (l : a ∉ U) (r : b ≠ x) (s : b ≠ a)
    (k : H.Adj y b) (spare : b ∉ U ∨ b ∈ S ∧ ∃ i ∈ S,
      H.Adj y i ∧ i ≠ x ∧ i ≠ a ∧ i ≠ b) : Exits H S U y := by
  classical
  let T := (H.neighborFinset y).erase x
  have m : a ∈ T := Finset.mem_erase.mpr ⟨u,(mem_neighborFinset _ _ _).mpr t⟩
  have n : b ∈ T.erase a := Finset.mem_erase.mpr ⟨s,
    Finset.mem_erase.mpr ⟨r,(mem_neighborFinset _ _ _).mpr k⟩⟩
  refine ⟨(T.erase a).erase b,?_,fun _ i => (mem_neighborFinset _ _ _).mp
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp i).2).2).2,?_⟩
  · rw [Finset.card_erase_of_mem n,Finset.card_erase_of_mem m]
    unfold T
    rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr e),card_neighborFinset_eq_degree]
    omega
  intro i p q
  by_cases f : i = b
  · subst i
    obtain ⟨h,j,w,g,c,o,z⟩ := spare.resolve_left fun l => l p
    exact .inr ⟨h,j,Finset.mem_erase.mpr ⟨z,Finset.mem_erase.mpr ⟨o,Finset.mem_erase.mpr
      ⟨c,(mem_neighborFinset _ _ _).mpr g⟩⟩⟩,w⟩
  exact .inl (Finset.mem_erase.mpr ⟨f,Finset.mem_erase.mpr ⟨fun h => l (h ▸ p),
    Finset.mem_erase.mpr ⟨fun h => d (h ▸ p),(mem_neighborFinset _ _ _).mpr q⟩⟩⟩)

def PairLoss (H : SimpleGraph W) (U : Finset W) (v x y : W) :=
  x ≠ y ∧ H.Adj v x ∧ H.Adj v y ∧ x ∉ U ∧ y ∉ U

theorem PairLoss.fixed (p : PairLoss H U v x y) (h : Stalled H S U) (m : v ∈ U)
    (off : v ∉ S) (low : H.degree v ≤ 7) (e : H.Adj v a) (l : a ∉ U) :
    a = x ∨ a = y := by
  by_contra! no
  obtain ⟨n,t,r,d,f⟩ := p
  exact h v m off (three low d t n.symm r f no.1 no.2 e (.inl l))

theorem PairLoss.one_anchor (p : PairLoss H U v x y) (h : Stalled H S U) (m : v ∈ U)
    (off : v ∉ S) (low : H.degree v ≤ 7) (l : Pin S U a) (r : Pin S U b)
    (e : H.Adj v a) (f : H.Adj v b) : a = b := by
  by_contra ne
  obtain ⟨n,t,g,d,k⟩ := p
  exact h v m off (three low d t n.symm g k (fun j => d (j ▸ l.1)) (fun j => k (j ▸ l.1))
    e (.inr ⟨l.2,b,r.2,f,fun j => d (j ▸ r.1),fun j => k (j ▸ r.1),Ne.symm ne⟩))

end Flood

end
end FourColor.Augment.Local.Port.Height
