import MettapediaFourColor.LocalPortFloodRayGain

/-!
# An adjacent pair of hot sites cannot block both reflected choices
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


variable {k : ℕ} [NeZero k] [H.LocallyFinite] {z : Fin k → W} {A B : Set (Fin k)}

def HotClique (H : SimpleGraph W) [H.LocallyFinite] (z : Fin k → W) :=
  ∀ i j, Hot H z i → Hot H z j → i ≠ j → Near i j

theorem BlockedEnds.gap (block : BlockedEnds H z (· ∈ A))
    (space : Layout.Spaced A) (clique : HotClique H z) :
    ∃ i j, i ∉ A ∧ j ∉ A ∧ Near i j ∧ i ≠ j ∧ Hot H z i ∧ Hot H z j := by
  obtain ⟨a,b,i,j,f,g,x,y,n,m,_,_,l,r,h|h,s|s⟩ := block
  · rcases clique _ _ h s n with t|t
    · exact (space a f (t.symm ▸ g)).elim
    exact (space b g (t.symm ▸ f)).elim
  · exact (r (clique _ _ h s (fun t => y (t ▸ f)))).elim
  · exact (l (clique _ _ s h (fun t => x (t ▸ g)))).elim
  exact ⟨i,j,x,y,clique _ _ h s m,m,h,s⟩

theorem HotClique.choose (c : HotClique H z) (long : 4 ≤ k)
    (a : Layout.Spaced A) (b : Layout.Spaced B) (sep : DisjointGaps A B) :
    ¬BlockedEnds H z (· ∈ A) ∨ ¬BlockedEnds H z (· ∈ B) := by
  by_contra! h
  obtain ⟨i,j,xi,yj,e,n,ai,aj⟩ := h.1.gap a c
  obtain ⟨u,v,xu,yv,f,m,bu,bv⟩ := h.2.gap b c
  have triangle {r s t : Fin k} (edge : Near s t) (hot : Hot H z r)
      (left : Hot H z s) (right : Hot H z t) (ne : s ≠ t)
      (x : r ≠ s) (y : r ≠ t) : False := by
    have q := c r s hot left x
    have w := c r t hot right y
    have inc (i j : Fin k) (v : Near i j) :
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val + 1 = k ∧ j.val = 0) ∨ (j.val + 1 = k ∧ i.val = 0) := by
      have one : (1 : Fin k).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      have step (i : Fin k) : i.val + 1 = (i + 1).val ∨
          i.val + 1 = k ∧ (i + 1).val = 0 := by
        rw [Fin.val_add,one]
        rcases lt_or_eq_of_le (show i.val + 1 ≤ k by omega) with t|t
        · exact .inl (Nat.mod_eq_of_lt t).symm
        exact .inr ⟨t,by rw [t,Nat.mod_self]⟩
      rcases v with rfl|rfl
      · rcases step i with a|a
        · exact .inl a
        exact .inr (.inr (.inl a))
      rcases step j with a|a
      · exact .inr (.inl a)
      exact .inr (.inr (.inr a))
    have := inc _ _ edge
    have := inc _ _ q
    have := inc _ _ w
    omega
  rcases sep i j xi yj e u v xu yv f with ((⟨_,x,y⟩|⟨_,x,y⟩)|(⟨_,x,y⟩|⟨_,x,y⟩))
  · exact triangle f ai bu bv m x y
  · exact triangle f aj bu bv m x y
  · exact triangle e bu ai aj n x y
  exact triangle e bv ai aj n x y

end Flood

end
end FourColor.Augment.Local.Port.Height
