import MettapediaFourColor.StraightTriadOutlet

/-!
# All twelve excess units in one overloaded set of requests
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W} {S T U : Finset W} {F : W → W}

namespace Flower

def value (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (S : Finset W) :=
  ∑ h ∈ active G F S, (G.degree h - 6)

theorem is_active : h ∈ active G F T ↔ 7 ≤ G.degree h ∧ ∃ p ∈ T, send G F p h := by
  simp [active, LargeFaces, Finset.Nonempty, atHead]

theorem active_subset (sub : U ⊆ T) : active G F U ⊆ active G F T := by
  intro v m
  obtain ⟨d, p, mp, e⟩ := is_active.mp m
  exact is_active.mpr ⟨d, p, sub mp, e⟩

theorem value_subset (sub : U ⊆ T) : value G F U ≤ value G F T :=
  Finset.sum_le_sum_of_subset (active_subset sub)

theorem initial (balance : (Fives G).card + 6 * (LargeFaces G).card =
    (Directions G).card + 12) (route : Routed G F) :
    value G F (Fives G) + 12 ≤ (Fives G).card := by
  have sub : active G F (Fives G) ⊆ accounts G (Fives G) := by
    intro v m
    obtain ⟨d, p, mp, e⟩ := is_active.mp m
    exact member.mpr ⟨d, p, mp, route.path (Finset.mem_filter.mp mp).2 e⟩
  have le : value G F (Fives G) ≤ budget G (Fives G) := Finset.sum_le_sum_of_subset sub
  exact (Nat.add_le_add_right le 12).trans (limit balance _)

structure Tight (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W) : Prop where
  low : Tested G T
  exactSize : T.card = value G F T + 12
  proper : ∀ U ⊆ T, U.card < T.card → U.card ≤ value G F U + 11

theorem trim (balance : (Fives G).card + 6 * (LargeFaces G).card =
    (Directions G).card + 12) (route : Routed G F) : ∃ T, Tight G F T := by
  classical
  let Z := (Fives G).powerset.filter fun U => value G F U + 12 ≤ U.card
  have start : Fives G ∈ Z :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), initial balance route⟩
  obtain ⟨T, hit, least⟩ := Finset.exists_min_image Z Finset.card ⟨_, start⟩
  obtain ⟨h, paying⟩ := Finset.mem_filter.mp hit
  have sub := Finset.mem_powerset.mp h
  have proper (U : Finset W) (sm : U ⊆ T) (lt : U.card < T.card) :
      U.card ≤ value G F U + 11 := by
    by_contra! fail
    exact lt.not_ge (least U (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (sm.trans sub), by omega⟩))
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have cut := proper (T.erase p) (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem hp)
  have le : value G F (T.erase p) ≤ value G F T := value_subset (Finset.erase_subset _ _)
  rw [Finset.card_erase_of_mem hp] at cut
  exact ⟨T, fun _ m => (Finset.mem_filter.mp (sub m)).2, by omega, proper⟩

theorem Tight.loaded (s : Tight G F T) : FullRows G F T := by
  classical
  intro h m
  let B := atHead G F T h
  let A := T \ B
  have sub : B ⊆ T := Finset.filter_subset _ _
  have split : A.card + B.card = T.card := Finset.card_sdiff_add_card_eq_card sub
  have pos : 0 < B.card := Finset.card_pos.mpr (Finset.mem_filter.mp m).2
  have inside : A ⊆ T := Finset.sdiff_subset
  have away : h ∉ active G F A := by
    intro a
    obtain ⟨_, v, j, d⟩ := is_active.mp a
    exact (Finset.mem_sdiff.mp j).2 (Finset.mem_filter.mpr ⟨inside j, d⟩)
  have inc : insert h (active G F A) ⊆ active G F T :=
    Finset.insert_subset_iff.mpr ⟨m, active_subset inside⟩
  have pay : (G.degree h - 6) + value G F A ≤ value G F T := by
    unfold value
    rw [← Finset.sum_insert (f := fun x => G.degree x - 6) away]
    exact Finset.sum_le_sum_of_subset inc
  have := s.proper A inside (by omega)
  have := s.exactSize
  change _ < B.card
  omega

end Flower
end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
