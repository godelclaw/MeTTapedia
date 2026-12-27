import MettapediaFourColor.LocalPortFloodBank

/-!
# At a blocker the link has an exit outside any one designated site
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

def Many (H : SimpleGraph W) (U : Finset W) (a : W) :=
  ∀ d, ∃ v ∈ U, H.Adj a v ∧ v ≠ d

/-- An erased site and a surviving site that meet on the link of a. -/
def Change (H : SimpleGraph W) (U : Finset W) (a i j : W) :=
  H.Adj a i ∧ H.Adj a j ∧ H.Adj i j ∧ i ∉ U ∧ j ∈ U

theorem Block.change (t : Block H S U a) (row : Around H) (many : Many H U a) (d : W) :
    ∃ i j, Change H U a i j ∧ i ≠ d ∧ j ≠ d := by
  obtain ⟨u,w,n,au,aw,x,y⟩ := t.2.2
  obtain ⟨z,az,dead,diff⟩ : ∃ z, H.Adj a z ∧ z ∉ U ∧ z ≠ d := by
    by_cases h : u = d
    · exact ⟨w,aw,y,h ▸ n.symm⟩
    exact ⟨u,au,x,h⟩
  obtain ⟨v,m,e,q⟩ := many d
  by_contra fail
  suffices v ∉ U from this m
  refine row a d (fun i => i ∉ U) ?_ z v az e diff q dead
  intro i j ai aj off skip ij erased kept
  exact fail ⟨i,j,⟨ai,aj,ij,erased,kept⟩,off,skip⟩

variable [Fintype W] [H.LocallyFinite]

theorem Block.bank_large (t : Block H S (bank H U) a) (hard : Stalled H S U) :
    7 ≤ H.degree a ∧ Many H (bank H U) a := by
  classical
  obtain ⟨i,j,n,f,g,x,y⟩ := t.2.2
  have m := under_bank f t.1 x
  have test := hard a m t.2.1
  constructor
  · by_contra! h
    exact test (two (by omega) (off_bank.mp x).1 f n.symm g (.inl (off_bank.mp y).1))
  intro d
  by_contra! fail
  by_cases l : H.Adj a d
  · refine test ⟨{d}, by simp,by simpa using l,?_⟩
    exact fun i w e => .inl (Finset.mem_singleton.mpr (fail i (on_bank w) e))
  exact test ⟨∅,by simp,by simp, fun i w e =>
    False.elim (l ((fail i (on_bank w) e) ▸ e))⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
