import MettapediaFourColor.LocalPortRollingDistant

/-!
# Three geometric inequalities and repair on at most two walks
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {geo : WheelGeometricDomain.Data R} {t u v : Flag G}

open Current
namespace Flag

/-- Three tests on the graph before choosing any colouring.
A position in a walk is counted even when it repeats a site. -/
structure Room (geo : WheelGeometricDomain.Data R) : Prop where
  receivers : Packed G
  total : ∀ [Fintype (Starts G)],
    (∑ s : Starts G, (length geo s - 4)) ≤ Nat.card {v // G.degree v = 6}
  distant : ∀ h, Nat.card (Distant geo h) * 2 ≤ Nat.card (Neighbours G h)

theorem room (ends : EndsHigh geo) (pass : Passed) (plane : Plane R) (cuts : Slope.Disks R)
    (atlas : Triple.Atlas R) (safe : ∀ a b, ¬Opportunity G (Common geo a b)) :
    Room geo ∧ Separated geo := by
  have sep : Separated geo := by
    intro a b cross
    obtain ⟨i,j,e,si,_,fix⟩ := cross.repair pass geo plane
    exact safe a b ⟨i,j,e,si,fix⟩
  exact ⟨⟨packed ends pass plane cuts atlas safe,
    fun {_} => length_sum geo sep,distant_bound geo sep⟩,sep⟩

theorem overfull (geo : WheelGeometricDomain.Data R) (pass : Tests) (test : Passed)
    (plane : Plane R) (cuts : Slope.Disks R) (atlas : Triple.Atlas R)
    (few : ¬Room geo) : ∃ a b, Opportunity G (Common geo a b) := by
  by_cases ends : EndsHigh geo
  · by_contra! no
    exact few (room ends test plane cuts atlas no).1
  unfold EndsHigh at ends
  push Not at ends
  obtain ⟨t,u,l,w,ne,lt⟩ := ends
  have min := geo.minimum_degree u.z
  have five : G.degree u.z = 5 := by omega
  let a : Starts G := ⟨t,l⟩
  have eq : Common geo a a = visited geo t := by
    funext x
    exact or_self _
  refine ⟨a,a,?_⟩
  rw [eq]
  exact ⟨_,_,u.yz,⟨u,w,.inr (.inl rfl)⟩,fun _ start =>
    w.repair plane pass l.1 l.2.1 l.2.2 five start⟩

end Flag

end
end FourColor.Augment.Local.Port.Dual.Rolling
