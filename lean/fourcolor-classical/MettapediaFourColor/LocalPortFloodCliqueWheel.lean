import MettapediaFourColor.LocalPortFloodHotClique

/-!
# One of the two reflected colourings works for a clique of contacts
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
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {n k : ℕ} [NeZero k] {L : Layout n k}
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = n + 5)
  (s : ∀ i : Index n, H.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)
variable {B : Set (Index n)} {T : Fin k → Prop}


open PhysicalKempeBoundary

variable {A : Set (Fin k)}


local notation "ring" => L.z geo d deg s ord
local notation "hole" => Wheel.core H d.fst


def SpreadSites (H : SimpleGraph W) [H.LocallyFinite] (x : W) :=
  ∃ a b, a ≠ b ∧ ¬H.Adj a b ∧ ContactSite H x a ∧ ContactSite H x b

theorem hot_clique (low : SmallBall H 2 d.fst) (close : ¬SpreadSites H d.fst) :
    HotClique H ring := by
  have site (i) (p : Hot H ring i) : ContactSite H d.fst (ring i) := by
    obtain ⟨w,v,e,f⟩ := L.outermost geo d deg s ord i
    rcases p with t|⟨l,r,_,h⟩
    · exact (Nat.not_lt_of_ge (low_two geo d deg s ord low i) t).elim
    exact ⟨w,⟨_,e,f⟩,l,r,h⟩
  intro i j h t ne
  have contact : H.Adj (ring i) (ring j) := by
    by_contra miss
    exact close ⟨_,_,(L.separate geo d deg s ord).ne ne,miss,site i h,site j t⟩
  rcases L.consecutive geo d deg s ord i j contact with u|u
  · exact .inr u.symm
  exact .inl u.symm

theorem clique_wheel (surf : Surface H) (fields : WheelFields H)
    (low : SmallBall H 2 d.fst) (close : ¬SpreadSites H d.fst)
    (long : 4 ≤ k) (t : OptionAt L A) (mirror : Flip L)
    (gap : DisjointGaps A (flipSet A)) (dv : Divides (Wheel.puncture H d.fst) ring) :
    Nonempty (H.Coloring Color) := by
  let _ := Fintype.ofFinite W
  have go {B : Set (Fin k)} (test : OptionAt L B)
      (free : ¬BlockedEnds H ring (· ∈ B)) : Nonempty (H.Coloring Color) := by
    obtain ⟨_,f⟩ := test.test.order
    have start := start_ends geo d deg s ord surf
      (fun i _ => low_two geo d deg s ord low i) fields free test.test.gap test.test.early
      test.pins test.sides f
    obtain ⟨col,_⟩ := finish_ties geo d deg s ord start test.test test.strategy dv
    exact ⟨col⟩
  have alt := t.reverse mirror
  exact ((hot_clique geo d deg s ord low close).choose long t.test.gap alt.test.gap gap).elim
    (go t) (go alt)

end Flood

end
end FourColor.Augment.Local.Port.Height
