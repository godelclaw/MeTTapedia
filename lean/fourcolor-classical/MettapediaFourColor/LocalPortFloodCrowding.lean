import MettapediaFourColor.LocalPortFloodHexBridge

/-!
# A shared vertex across four alternating rim positions needs seven neighbours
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
open Fin.NatCast
set_option synthInstance.maxSize 4096

variable {h : W} {z : Fin 10 → W}
def Induced (H : SimpleGraph W) (z : Fin 10 → W) :=
  ∀ i j, H.Adj (z i) (z j) → Near i j

theorem crowding [H.LocallyFinite] (g : Band H (Wheel.core H h) z)
    (sq : Square H) (ind : Induced H z) {v : W}
    (a : H.Adj (z 1) v) (b : H.Adj (z 3) v) (c : H.Adj (z 5) v)
    (d : H.Adj (z 7) v) : 7 ≤ H.degree v := by
  have chord {i j l r : Fin 10} (f : H.Adj (z i) v) (p : H.Adj (z l) v)
      (w : H.Adj (z r) v) (ij : Near i j) (jl : Near j l)
      (far : ¬Near i l) (miss : ¬Near r j) (diff : i ≠ l) : H.Adj (z j) v :=
    (sq (g.edge ij.flip) f p.symm (g.edge jl.flip)
      (fun e => miss (ind _ _ (e.symm ▸ w))) (g.inj.ne diff)).resolve_right
        (fun e => far (ind _ _ e))
  have u := chord (j := 2) a b c
    (by unfold Near; decide) (by unfold Near; decide)
    (by unfold Near; decide) (by unfold Near; decide) (by decide)
  have t := chord (j := 4) b c a
    (by unfold Near; decide) (by unfold Near; decide)
    (by unfold Near; decide) (by unfold Near; decide) (by decide)
  have w := chord (j := 6) c d a
    (by unfold Near; decide) (by unfold Near; decide)
    (by unfold Near; decide) (by unfold Near; decide) (by decide)
  classical
  let S : Finset (Fin 10) := {1,2,3,4,5,6,7}
  have sub : S.image z ⊆ H.neighborFinset v := by
    intro x e
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp e
    apply (mem_neighborFinset _ _ _).mpr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a.symm
    · exact u.symm
    · exact b.symm
    · exact t.symm
    · exact c.symm
    · exact w.symm
    exact d.symm
  have k := Finset.card_le_card sub
  rw [Finset.card_image_of_injective S g.inj,card_neighborFinset_eq_degree] at k
  rw [show S.card = 7 by unfold S; decide +kernel] at k
  exact k

theorem two_jumps [H.LocallyFinite] (g : Band H (Wheel.core H h) z)
    (sq : Square H) (ind : Induced H z) (pl : PlanarCuts (Wheel.puncture H h) z)
    (low : ∀ i, H.degree i ≤ 6) (one : Bridge H (Wheel.core H h) z 1 5)
    (two : Bridge H (Wheel.core H h) z 3 7) : False := by
  obtain ⟨v,m,a,c⟩ := one
  obtain ⟨w,n,b,d⟩ := two
  obtain rfl := crossing_contacts g pl (by decide : (1 : Fin 10) < 3)
    (by decide : (3 : Fin 10) < 5) (by decide : (5 : Fin 10) < 7)
    m a c n b d (fun e => (show ¬ Near (1 : Fin 10) 7 by unfold Near; decide) (ind _ _ e))
      (fun e => (show ¬ Near (3 : Fin 10) 5 by unfold Near; decide) (ind _ _ e))
  exact Nat.not_succ_le_self 6 ((crowding g sq ind a b c d).trans (low v))

end Flood

end
end FourColor.Augment.Local.Port.Height
