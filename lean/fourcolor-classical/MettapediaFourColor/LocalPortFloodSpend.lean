import MettapediaFourColor.LocalPortFloodOrdinarySide

/-!
# A closed flank leaves just one further neighbour
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {K : Set W} {z : Fin k → W} {T : Fin k → Prop}
  {a b i j o : Fin k} {r s t v w : W} {U Y : Finset W} {S : Set W}


def OutsideEdge (H : SimpleGraph W) (K : Set W) (z : Fin k → W) :=
  ∀ a i, Near a i → ∃ t ∉ K, H.Adj (z a) t ∧ H.Adj (z i) t

variable [H.LocallyFinite] [Fintype W]

theorem Band.spend (g : Band H K z) (sub : U ⊆ Ports K) (ind : OutsideEdge H K z)
    (low : H.degree (z a) ≤ 6) (contact : Double H K (z a))
    (flank : Near a i) (other : Near a j) (ne : i ≠ j) (off : z i ∉ U)
    (quiet : ¬OpenAt H (Support K z T) U (z i))
    (no : ∀ t, H.Adj (z a) t → H.Adj (z i) t → t ∉ Set.range z) :
    OneOther H U (z a) (z j) := by
  obtain ⟨b,h,c,m,d,f,l⟩ := contact
  obtain ⟨t,out,u,v⟩ := ind _ _ flank
  have far (w) (sw : w ∈ K) (q) : z q ≠ w := fun e => g.outer q (e.symm ▸ sw)
  have bi := far b h i
  have ci := far c m i
  have tb : t ≠ b := fun e => out (e.symm ▸ h)
  have tc : t ≠ c := fun e => out (e.symm ▸ m)
  have it : z i ≠ t := v.ne
  have gone : t ∉ U := by
    intro w
    apply quiet
    refine ⟨_,v,w,fun a => ?_⟩
    obtain ⟨q,_,e⟩ := a.resolve_left out
    exact no _ u v ⟨q,e⟩
  let L : Fin 4 → W := ![b,c,z i,t]
  have inj : Function.Injective L := by
    intro x y eq
    fin_cases x <;> fin_cases y <;> simp [L] at eq ⊢ <;> grind
  refine four_spent low L inj ?_ ?_ (g.edge other) ?_
  · intro q
    fin_cases q
    · exact f.symm
    · exact l.symm
    · exact g.edge flank
    exact u
  · intro q
    fin_cases q
    · exact fun x => port_iff.mp (sub x) h
    · exact fun x => port_iff.mp (sub x) m
    · exact off
    exact gone
  intro q
  fin_cases q
  · exact (far b h j).symm
  · exact (far c m j).symm
  · exact g.inj.ne ne
  exact fun e => no _ u v ⟨j,e.symm⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
