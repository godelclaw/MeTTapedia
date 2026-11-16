import MettapediaFourColor.CoreWheelRemote

/-!
# Upper degree bounds outside one contracted core

A noncore vertex has a singleton fibre. Its old neighbours map onto all
its new neighbours, so its degree cannot increase, including next to the
core. The actual wheel quotient of a five/six source consequently keeps
every noncore degree at most six.
-/
namespace FourColor.CoreQuotientUpperDegree

open SimpleGraph

noncomputable section
attribute [local instance] Classical.propDecidable

section General
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]
  (q : V → W) (core : V) (H : SimpleGraph W) [DecidableRel H.Adj] [H.LocallyFinite]
  (mapped : H = G.map q)

include mapped in
theorem degree_le (single : CoreRemoteQuotient.SingleCore q core) {u : V}
    (away : q u ≠ q core) : H.degree (q u) ≤ G.degree u := by
  let f : G.neighborSet u → H.neighborSet (q u) := fun v => ⟨q v,by
    rw [mapped]
    exact map_adj_apply' v.property (fun same => v.property.ne
      (CoreRemoteQuotient.singleton q core single away same))⟩
  have onto : Function.Surjective f := by
    rintro ⟨w,edge⟩
    rw [mapped] at edge
    obtain ⟨_,a,b,adjacent,ha,hb⟩ := edge
    have same : u = a := CoreRemoteQuotient.singleton q core single away ha.symm
    subst a
    exact ⟨⟨b,adjacent⟩,Subtype.ext hb⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree,← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_le_of_surjective f onto

include mapped in
theorem upper (single : CoreRemoteQuotient.SingleCore q core) (onto : Function.Surjective q)
    (bound : ℕ) (old : ∀ u, u ≠ core → G.degree u ≤ bound) :
    ∀ w, w ≠ q core → H.degree w ≤ bound := by
  intro w away
  obtain ⟨u,rfl⟩ := onto w
  have different : u ≠ core := fun same => away (congrArg q same)
  exact (degree_le G q core H mapped single away).trans (old u different)

end General

section Wheel
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (P : MatchedWheelOccurrence.Data G)

local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _
local instance : DecidableRel (CoreWheelRemote.graph P).Adj := fun _ _ => Classical.propDecidable _

theorem wheel (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    ∀ w, w ≠ CoreWheelRemote.quotient P P.hub → (CoreWheelRemote.graph P).degree w ≤ 6 := by
  apply upper G (CoreWheelRemote.quotient P) P.hub (CoreWheelRemote.graph P) rfl
    (CoreWheelRemote.single_core P)
    (JointWheelQuotient.quotient_surjective (CoreWheelRemote.family P) (CoreWheelRemote.separated P)) 6
  intro v _
  rcases degrees v with five | six <;> omega

end Wheel
end
end FourColor.CoreQuotientUpperDegree
