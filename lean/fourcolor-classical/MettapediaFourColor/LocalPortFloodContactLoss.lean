import MettapediaFourColor.LocalPortFloodPairLoss

/-!
# Locating the two losses at an exposed end
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U : Finset W} {a b i v : W}

theorem Reach.contacts (row : Around H) (r : Reach H U i) (e : OpenAt H S U i)
    (pin : Pin S U a) (one : ∀ b, AtRisk H S U b → H.Adj i b → b = a) :
    ∃ w x, w ∈ U ∧ w ∉ S ∧ PairLoss H U w i x ∧ H.Adj i x := by
  obtain ⟨dead,w,m,f⟩ := r
  obtain ⟨v,g,n,d⟩ := e
  by_contra absent
  let P := fun i => i ∈ U → i ∈ S
  suffices P v from d (this n)
  refine row i a P ?_ w v f g (fun h => m (h.symm ▸ pin.1)) (fun h => d (h.symm ▸ pin.2))
    (fun p => (m p).elim)
  intro x y ix iy off _ xy p l
  by_contra no
  by_cases live : x ∈ U
  · exact off (one x ⟨⟨live,p live⟩,y,xy,l,no⟩ ix)
  exact absent ⟨y,x,l,no,⟨ix.ne,iy.symm,xy.symm,dead,live⟩,ix⟩

/-- Two lost neighbours either both touch the anchor, or consist
of the free flank and another deletion touching that flank. -/
def Bill (H : SimpleGraph W) (U : Finset W) (v a i : W) :=
  (H.Adj v a ∧ ∃ x y, PairLoss H U v x y ∧ H.Adj a x ∧ H.Adj a y) ∨
    ∃ x, PairLoss H U v i x ∧ H.Adj i x

variable [H.LocallyFinite]

theorem PairLoss.high (p : PairLoss H U v a b)
    (h : Stalled H S U) (m : v ∈ U) (t : v ∉ S) : 7 ≤ H.degree v := by
  obtain ⟨n,e,f,l,r⟩ := p
  by_contra! no
  exact h v m t (two (Nat.le_of_lt_succ no) l e n.symm f (.inl r))

def Solo (H : SimpleGraph W) [H.LocallyFinite] {k : ℕ} (z : Fin k → W) (v : W) :=
  H.degree v ≤ 7 ∧ ∀ i w, H.Adj (z i) w → 7 ≤ H.degree w → w = v

theorem Solo.exposed {k : ℕ} {z : Fin k → W} {a : Fin k}
    (solo : Solo H z v) (h : Stalled H S U) (dual : Twice H) (apart : Apart H S U)
    (risk : AtRisk H S U (z a)) (stop : ¬OpenAt H (watch H S U) U (z a)) :
    v ∈ U ∧ v ∉ S ∧ H.Adj v (z a) ∧ ∃ x y, PairLoss H U v x y ∧
      H.Adj (z a) x ∧ H.Adj (z a) y := by
  have one (w) (e : H.Adj (z a) w) (m : w ∈ U) : w = v := by
    have q : w ∉ S := fun p => apart risk.1 ⟨m,p⟩ e
    have b : w ∈ watch H S U :=
      Classical.byContradiction fun t => stop ⟨w,e,m,t⟩
    obtain ⟨_,_,x,y,r⟩ := (show _ ∨ Block H S U w from b).resolve_left q
    exact solo.2 a w e (PairLoss.high (v := w) (a := x) (b := y) r h m q)
  obtain ⟨w,e,m,t⟩ := risk.2
  obtain rfl := one w e m
  obtain ⟨x,y,n,f,l,g,r⟩ := dual e
  exact ⟨m,t,e.symm,x,y,⟨n,l,r,fun u => l.ne (one x f u).symm,
    fun u => r.ne (one y g u).symm⟩,f,g⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
