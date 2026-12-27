import MettapediaFourColor.LocalPortFloodProfiles
import MettapediaFourColor.LocalPortMomentRim

/-!
# The two sides of an edge and the link after skipping one neighbour
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Fin.NatCast Moment
variable {R : Data H}

theorem line [H.LocallyFinite] {k : ℕ} [NeZero k] {u t : W} {z : Fin k → W}
    (rim : RimAt R u z) (tri : Triangular R)
    (P : W → Prop)
    (step : ∀ i j, H.Adj u i → H.Adj u j → i ≠ t → j ≠ t → H.Adj i j → P i → P j)
    (i j : Fin k) (s : i ≤ j) (avoid : ∀ r, i ≤ r → r ≤ j → z r ≠ t) :
    P (z i) → P (z j) := by
  intro p
  have move : ∀ n : ℕ, ∀ h : n < k, i.val ≤ n → n ≤ j.val → P (z ⟨n,h⟩) := by
    intro n
    induction n with
    | zero =>
      intro d e _
      rwa [show (⟨0,d⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
    | succ n ih =>
      intro d e f
      by_cases a : n < i.val
      · rwa [show (⟨n+1,d⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
      let r : Fin k := ⟨n,by omega⟩
      have l : r + 1 = ⟨n+1,d⟩ := Fin.ext (by
        change (n + 1 % k) % k = n+1
        rw [Nat.mod_eq_of_lt (by omega : 1 < k),Nat.mod_eq_of_lt d])
      refine step _ _ (rim.spoke r) (rim.spoke _) (avoid r (by exact le_of_not_gt a)
        (by change n ≤ j.val; omega)) (avoid _ e f) (l ▸ rim.edge tri r) ?_
      exact ih r.isLt (le_of_not_gt a) (by omega)
  exact move j j.isLt s le_rfl

variable [Finite W] [H.LocallyFinite] (geo : WheelGeometricDomain.Data R)
include geo

theorem around : Around H := by
  intro u t P step i j ui uj a b p
  have len := geo.minimum_degree u
  let _ : NeZero (H.degree u) := ⟨by omega⟩
  let v := if H.Adj u t then t else i
  have q : H.Adj u v := by unfold v; split <;> assumption
  obtain ⟨z,f,e⟩ := RimAt.around geo rfl q
  obtain ⟨l,rfl⟩ := f.covers ui
  obtain ⟨r,rfl⟩ := f.covers uj
  have off (c d x) (h : z c ≠ t) (s : c ≤ x) (_ : x ≤ d) : z x ≠ t := by
    intro eq
    have pos : H.Adj u t := eq ▸ f.spoke x
    have w : x = 0 := f.dist (eq.trans (e.trans (ite_eq_left pos)).symm)
    have : c = x := le_antisymm s (w.symm ▸ (Fin.zero_le c))
    exact h (this ▸ eq)
  rcases le_total l r with m|m
  · exact line f geo.triangular P step l r m (off l r · a) p
  by_contra no
  apply line f geo.triangular (fun x => ¬P x)
    (fun x y h k t s e' w g => w (step _ _ k h s t e'.symm g)) r l m
    (off r l · b) no p

theorem twice : Twice H := by
  intro i j e
  have len := geo.minimum_degree i
  let _ : NeZero (H.degree i) := ⟨by omega⟩
  obtain ⟨z,f,rfl⟩ := RimAt.around geo rfl e
  let t : Fin (H.degree i) := ⟨H.degree i-1,by omega⟩
  have a : t+1 = 0 := by
    apply Fin.ext
    change (H.degree i - 1 + 1 % H.degree i) % H.degree i = 0
    rw [Nat.mod_eq_of_lt (by omega : 1 < H.degree i),Nat.sub_add_cancel (by omega),Nat.mod_self]
  have b := f.edge geo.triangular t
  rw [a] at b
  refine ⟨z (0+1),z t,f.dist.ne ?_,f.spoke _,f.edge geo.triangular 0,f.spoke _,b.symm⟩
  intro eq
  have h := congrArg Fin.val eq
  change (0 + 1 % H.degree i) % H.degree i = H.degree i - 1 at h
  rw [zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 1 < H.degree i)] at h
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
