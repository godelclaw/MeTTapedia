import MettapediaFourColor.LocalPortBarrierChoices

/-!
# The same alternative at every short contact

A pentagon next to a hexagon uses the hexagon. At two incident
pentagons use their outer octagon. Both cases supply an actual
matching outside the boundary. If no gain is possible, every such
matching at every short contact has one of two explicit obstructions.
The count concerns directed contacts, which can overlap.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
variable {n : ℕ} {u : Fin n ↪ V} {s t : Fin n → Fin n} {M X Y : SimpleGraph V}
  {p q : Fin n → Fin 3} {r l : Fin n}
variable {z : V → F2} {U : Finset V}

def Resists (K : SimpleGraph V) (u : Fin n ↪ V)
    (s t : Fin n → Fin n) (p q : Fin n → Fin 3) :=
  ∀ M, OutsidePair K M (rimSet u) → FailsBoth K M u s t p q

def AtContact (D : Data K) (m : K.Dart) :=
  ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem m) = 5 ∧
  ((ShortFaces.across D.toRotationSystem m = 5 ∧
    ∃ v : Fin 8 ↪ V, v 0 = m.snd ∧ v 4 = m.fst ∧ Joined K (around D) v ∧
      Choices K v even8 odd8 left8 right8) ∨
   (ShortFaces.across D.toRotationSystem m = 6 ∧
    ∃ w, Ordered D m.symm w ∧ Marked D w ∧ Choices K w even6 odd6 left6 right6))

include sphere g in
theorem at_contact (internal : CubicDualInternallySixConnected K) (m : K.Dart)
    (five : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem m) = 5)
    (hi : ShortFaces.across D.toRotationSystem m ≤ 6) : AtContact D m := by
  let R := D.toRotationSystem
  refine ⟨five,?_⟩
  change ShortFaces.across R m ≤ 6 at hi
  have low : 5 ≤ ShortFaces.across R m := Contact.girth D sphere g _
  rcases low.eq_or_lt with e|e
  · obtain ⟨v,a,b,h⟩ := octagon g sphere m five e.symm
    have c := h.choices g sphere internal
    exact .inl ⟨e.symm,v,a,b,h,c⟩
  have six : ShortFaces.across R m = 6 := by omega
  obtain ⟨w,r,h⟩ := frame g sphere m.symm six
  have c := h.choices g sphere internal
  exact .inr ⟨six,w,r,h,c⟩

include sphere g in
theorem geometry (internal : CubicDualInternallySixConnected K) :
    47 ≤ (Finset.univ.filter (fun m : K.Dart => AtContact D m)).card := by
  apply le_trans (ShortFaces.short_darts D.toRotationSystem sphere (Contact.girth D sphere g))
  apply Finset.card_le_card
  intro m hm
  obtain ⟨_,five,hi⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,at_contact g sphere internal m five hi⟩

include sphere g in
theorem alternative (internal : CubicDualInternallySixConnected K) (state : Narrow K z U) :
    (∃ f, Better K z f) ∨
    ((∀ w, Marked D w → Resists K w even6 odd6 left6 right6) ∧
     (∀ v, Joined K (around D) v → Resists K v even8 odd8 left8 right8)) := by
  by_cases ok : ∃ f, Better K z f
  · exact .inl ok
  have stop {k : ℕ} {a : Fin k ↪ V} {s t : Fin k → Fin k} {p q : Fin k → Fin 3}
      (c : Choices K a s t p q) : Resists K a s t p q := by
    intro M h
    exact Classical.byContradiction fun clear => ok (c.gain g state h clear)
  exact .inr ⟨fun _ h => stop (h.choices g sphere internal),
    fun _ h => stop (h.choices g sphere internal)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
