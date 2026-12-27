import MettapediaFourColor.LocalPortOppositeCount

/-!
# A geometric escape from a matching with many unavoidable gaps

The input uses only the sphere, cubic geometry, cyclic
five-connectivity and the opposite-face test. The gap lower
bound, freedom at those gaps and complete repair refer to
the same physical map. No starting witness is required.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace Opposite

include sphere g in
theorem some_odd : ∃ x, ¬ Even (Dual.rim D x).card := by
  obtain ⟨x,h⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 12)
    (twelve_odd sphere g))
  exact ⟨x,(Finset.mem_filter.mp h).2⟩

def Room (D : Data G) (x : Face D) :=
  ∀ y, Even (Dual.rim D y).card → 8 ≤ (Dual.rim D y).card → (jumps D).Reachable x y

theorem short_of_room (a : Cover D ((jumps D).Reachable x)) (h : Room D x) :
    ShortRest D ((jumps D).Reachable x) := by
  intro y off
  exact Nat.le_of_not_gt (fun e => off (h y (even_outside a off) e))

include sphere g in
theorem escape (five : CyclicallyFiveEdgeConnected G)
    (sep : ¬ (jumps D).Preconnected) (odd : ¬ Even (Dual.rim D x).card) (h : Room D x) :
    ∃ F f w, Local.Full G F ∧ Boundary G f 0 ∧ HoldsMatching (G := G) F f ∧
      StableZeros G f ∧ Control D f ∧
      (∀ k, Phase.Layer G stepBit f k → 6 ≤ (holes G k).card) ∧
      Phase.Sound G w ∧ ¬HoldsMatching (G := G) F w ∧
      ∀ k, Boundary G k 0 →
        Phase.Layer G stepBit k (combine k w) ∧ Phase.Layer G unitBit (combine k w) w := by
  have a := odd_component sphere g odd sep
  have m := middle_full sphere g a
  obtain ⟨f,z,p,u,freedom⟩ := every_matching sphere g m
  obtain ⟨w,ok,change,play⟩ := change_matching sphere g five a (short_of_room a h) odd
  refine ⟨_,f,w,m,z,p,u,freedom,fun k ch => ?_,ok,change,play⟩
  exact (count_marks sphere g a ch.1 ((supported_phase p ch.1).mp ch)).2

include sphere g in
theorem gain (five : CyclicallyFiveEdgeConnected G) (state : Narrow G r W)
    (sep : ¬ (jumps D).Preconnected) (odd : ¬ Even (Dual.rim D x).card) (h : Room D x) :
    ∃ q, Better G r q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,good,_⟩ := escape sphere g five sep odd h
  exact sound_gain g state good

include sphere g in
theorem obstruction (five : CyclicallyFiveEdgeConnected G) (state : Narrow G r W)
    (stall : ¬∃ q, Better G r q) :
    (jumps D).Preconnected ∨
      ∃ y, Even (Dual.rim D y).card ∧ 8 ≤ (Dual.rim D y).card ∧
        ∀ x, ¬ Even (Dual.rim D x).card → ¬ (jumps D).Reachable x y := by
  by_cases sep : (jumps D).Preconnected
  · exact .inl sep
  obtain ⟨x,odd⟩ := some_odd sphere g
  have b : ¬ Room D x := fun t => stall (gain sphere g five state sep odd t)
  unfold Room at b
  push Not at b
  obtain ⟨y,e,large,off⟩ := b
  have s := odd_component sphere g odd sep
  exact .inr ⟨y,e,large,fun z u path => off ((odd_forced s u).trans path)⟩

include sphere g in
theorem seven (five : CyclicallyFiveEdgeConnected G)
    (max : ∀ x, (Dual.rim D x).card ≤ 7) (sep : ¬ (jumps D).Preconnected) :
    TaitColorable G := by
  obtain ⟨x,odd⟩ := some_odd sphere g
  exact from_cover sphere g five (odd_component sphere g odd sep) (fun y _ => max y)

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
