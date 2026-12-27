import MettapediaFourColor.LocalPortFloodRisk

/-!
# A live vertex beyond the front exposes a protected vertex
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U : Finset W} {x a : W}

def Apart (H : SimpleGraph W) (S : Set W) (U : Finset W) :=
  ∀ ⦃i j⦄, Pin S U i → Pin S U j → ¬H.Adj i j

theorem first_risk (con : H.Connected) (row : Around H) (dual : Twice H)
    (apart : Apart H S U) (single : Single H S U)
    (seed : Reach H U x) (live : ∃ t ∈ U, t ∉ S) : ∃ a, AtRisk H S U a := by
  by_contra! h
  have quiet {i j} (s : Pin S U i) (e : H.Adj i j) : j ∉ U := by
    intro m
    by_cases q : j ∈ S
    · exact apart s ⟨m,q⟩ e
    exact h i ⟨s,j,e,m,q⟩
  let P := fun i => Reach H U i ∨ Pin S U i
  have move (i j) (e : H.Adj i j) (p : P i) : P j := by
    rcases p with z|s
    · by_cases m : j ∈ U
      · right
        refine ⟨m,?_⟩
        by_contra no
        obtain ⟨b,t⟩ := z.risk row single ⟨j,e,m,no⟩
        exact h b t
      exact .inl ⟨m,i,z.1,e.symm⟩
    obtain ⟨w,_,_,iw,jw,_⟩ := dual e
    exact .inl ⟨quiet s e,w,quiet s iw,jw⟩
  obtain ⟨t,u,v⟩ := live
  have walk := con x t
  rw [reachable_iff_reflTransGen] at walk
  suffices P t from this.elim (fun r => r.1 u) (fun s => v s.2)
  clear u v
  induction walk with
  | refl => exact .inl seed
  | tail _ e ih => exact move _ _ e ih

end Flood

end
end FourColor.Augment.Local.Port.Height
