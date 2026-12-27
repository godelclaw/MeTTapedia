import MettapediaFourColor.LocalPortFloodStartEnds

/-!
# Two distinct contacts in the second layer around the hub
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

def ContactSite (H : SimpleGraph W) [H.LocallyFinite] (x u : W) :=
  u ∉ Wheel.core H x ∧ (∃ i, H.Adj x i ∧ H.Adj i u) ∧
    ∃ v, H.Adj u v ∧ 7 ≤ H.degree v

def TwoSites (H : SimpleGraph W) [H.LocallyFinite] (x : W) :=
  ∃ a b, a ≠ b ∧ ContactSite H x a ∧ ContactSite H x b

def Light (H : SimpleGraph W) [H.LocallyFinite] (x : W) :=
  SmallBall H 3 x ∨ (WheelFields H ∧ SmallBall H 2 x ∧ ¬TwoSites H x)

variable [H.LocallyFinite] {x : W}

theorem Light.low (w : Light H x) : SmallBall H 2 x :=
  w.elim SmallBall.down fun s => s.2.1

theorem Light.of_one (f : WheelFields H) (low : SmallBall H 2 x)
    (one : ¬TwoSites H x) : Light H x := .inr ⟨f,low,one⟩

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {n k : ℕ} [NeZero k] {L : Layout n k}
  [Finite W] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = n + 5)
  (s : ∀ i : Index n, H.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

local notation "ring" => L.z geo d deg s ord

theorem low_two (b : SmallBall H 2 d.fst) (i) : H.degree (ring i) ≤ 6 := by
  obtain ⟨_,v,e,f⟩ := L.outermost geo d deg s ord i
  exact ((b.step e).step f).here

theorem two_sites {T : Fin k → Prop} (b : SmallBall H 2 d.fst)
    (stop : BlockedEnds H ring T) : TwoSites H d.fst := by
  have site (i) (p : Hot H ring i) : ContactSite H d.fst (ring i) := by
    obtain ⟨w,v,e,f⟩ := L.outermost geo d deg s ord i
    rcases p with t|⟨l,r,_,h⟩
    · exact (Nat.not_lt_of_ge (low_two geo d deg s ord b i) t).elim
    exact ⟨w,⟨_,e,f⟩,l,r,h⟩
  obtain ⟨i,j,n,t,u⟩ := stop.two
  exact ⟨_,_,(L.separate geo d deg s ord).ne n,site i t,site j u⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
