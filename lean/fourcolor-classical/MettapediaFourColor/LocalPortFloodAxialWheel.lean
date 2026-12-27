import MettapediaFourColor.LocalPortFloodAxialStrategy

/-!
# Using a private contact at any petal, including the opposite petal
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

variable {k : ℕ} [NeZero k] {L : Layout 1 k}
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 1 + 5)
  (s : ∀ i : Index 1, H.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)
variable {B : Set (Index 1)} {T : Fin k → Prop}


open PhysicalKempeBoundary

variable {A : Set (Fin k)}


local notation "ring" => L.z geo d deg s ord

/-- At the private position the large face itself blocks any cold-site obligation. -/
structure FlankTest (L : Layout 1 k) (A : Set (Fin k)) (r : Index 1) : Prop where
  gap : Layout.Spaced A
  early : First L (· ∈ A)
  order : ∃ h, Order (· ∈ A) h
  sides : Flanks (· ∈ A)
  mark : ∀ j, L.Joined r j → (∀ i, L.Joined i j → i = r) →
    j ∈ A ∧ ∀ i ∈ A, i = j ∨ Twin L i

theorem private_wheel {v : W} {r : Index 1} (surf : Surface H) (fields : WheelFields H)
    (small : ExceptBall H v 3 d.fst) (high : 7 ≤ H.degree v)
    (ray : Ray H v (petal R d (-r)) d.fst) (test : FlankTest L A r)
    (play : Accepts L A) (dv : Divides (Wheel.puncture H d.fst) ring) :
    Nonempty (H.Coloring Color) := by
  let _ := Fintype.ofFinite W
  obtain ⟨t,hit⟩ := L.seen geo d deg s ord r ray.edge ray.far
  let j := L.slot r t.val
  have found : ring j = v := hit
  have axis (i) (a : L.Joined i j) : i = r := by
    have e := joined geo d deg s ord a
    rw [found] at e
    exact neg_injective (petal_injective R d geo.cyclic (n := 1) deg
      (ray.one _ (petal_adjacent R d (-i)) e.symm))
  obtain ⟨atPin,other⟩ := test.mark _ ⟨t,rfl⟩ axis
  have only (i : Fin k) (h : Hot H ring i) : i = j := by
    obtain ⟨_,u,e,f⟩ := L.outermost geo d deg s ord i
    have ball := (small.step e).step f
    rcases h with t|⟨w,l,ext,t⟩
    · exact L.separate geo d deg s ord ((ball.here t).trans found.symm)
    exact (ext ⟨j,found.trans ((ball.step l).here t).symm⟩).elim
  have low (i : Fin k) (h : i ∉ A) : H.degree (ring i) ≤ 6 := by
    apply Nat.le_of_not_gt
    intro hi
    exact h ((only i (.inl hi)).symm ▸ atPin)
  have clear : ¬BlockedEnds H ring (· ∈ A) := by
    intro h
    obtain ⟨i,k,ne,a,b⟩ := h.two
    exact ne ((only i a).trans (only k b).symm)
  obtain ⟨_,f⟩ := test.order
  have pins (i) (m : i ∈ A) (cold : ¬Hot H ring i) : Twin L i := by
    rcases other i m with rfl|e
    · exact (cold (.inl (by rwa [found]))).elim
    exact e
  have start := start_ends_of_cold geo d deg s ord surf low fields clear
    test.gap test.early pins test.sides f
  obtain ⟨p,ok⟩ := start
  let B := band geo d deg s ord
  have name (i) (t : i ∈ A) : (p ∘ ring) i = p d.fst :=
    ok.2 (B.pinned.mpr t) (.inl (.inl rfl))
  have proper : Vertex.Proper (Wheel.puncture H d.fst) p :=
    fun {_ _} g => ok.1 g.2.2 (port_iff.mpr g.1) (port_iff.mpr g.2.1)
  obtain ⟨q,m,u⟩ := play _ (L.proper geo d deg s ord proper) _ name dv p proper rfl
  obtain ⟨col,_⟩ := L.restore geo d deg s ord (Vertex.route_proper proper m) u
  exact ⟨col⟩

theorem axial_wheel {v : W} (surf : Surface H) (fields : WheelFields H)
    (small : ExceptBall H v 3 d.fst) (high : 7 ≤ H.degree v)
    (ray : Ray H v (petal R d (-(3 : Index 1))) d.fst) (test : AxialTest L A)
    (play : L.Strategy A) (dv : Divides (Wheel.puncture H d.fst) ring) :
    Nonempty (H.Coloring Color) := by
  refine private_wheel geo d deg s ord (A := A) (r := 3) surf fields small high ray
    ⟨test.test.gap,test.test.early,test.test.order,test.sides,
      fun i m n => test.mark _ ⟨m,n⟩⟩ ?_ dv
  intro w ok a pin
  apply play w ok a
  refine fun i => ⟨fun h => ?_,pin i⟩
  by_contra x
  obtain ⟨j,t,r⟩ := test.test.touch i x
  have eq := h.trans (pin j t).symm
  rcases r with rfl|rfl
  · exact (ok _) eq
  exact (ok _) eq.symm

end Flood

end
end FourColor.Augment.Local.Port.Height
