import MettapediaFourColor.StraightThreeChoice

/-!
# An inclusion-minimal shortfall in the high neighbours

Each distinct high vertex offers its degree minus six units, counted
exactly once in the union. A smallest shortfall is connected through
these neighbours. Every one of them faces more requests than it
can meet, even if all the other requests in the map are dropped.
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
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}
  {S T U : Finset W}

/-- Direct contacts take priority. A pentagon with none may use two steps. -/
def ReachHigh (G : SimpleGraph W) [G.LocallyFinite] (p h : W) :=
  G.Adj p h ∨ (¬ Touch G p ∧ ∃ x, G.Adj p x ∧ G.Adj x h)

def accounts (G : SimpleGraph W) [G.LocallyFinite] (S : Finset W) :=
  (LargeFaces G).filter fun h => ∃ p ∈ S, ReachHigh G p h

def budget (G : SimpleGraph W) [G.LocallyFinite] (S : Finset W) :=
  ∑ h ∈ accounts G S, (G.degree h - 6)

def requests (G : SimpleGraph W) [G.LocallyFinite] (S : Finset W) (h : W) :=
  S.filter (fun p => ReachHigh G p h)

structure Least (G : SimpleGraph W) [G.LocallyFinite] (T : Finset W) : Prop where
  shortfall : budget G T < T.card
  minimum : ∀ U ⊆ T, U.card < T.card → U.card ≤ budget G U

theorem member : h ∈ accounts G T ↔ 7 ≤ G.degree h ∧ ∃ p ∈ T, ReachHigh G p h := by
  simp [accounts,LargeFaces]

theorem accounts_mono (sub : U ⊆ T) : accounts G U ⊆ accounts G T := by
  intro v m
  obtain ⟨d,p,mp,e⟩ := member.mp m
  exact member.mpr ⟨d,p,sub mp,e⟩

theorem least_exists (shortfall : budget G S < S.card) :
    ∃ T ⊆ S, Least G T := by
  let Z := S.powerset.filter fun U => budget G U < U.card
  have start : S ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),shortfall⟩
  obtain ⟨T,hit,low⟩ := Finset.exists_min_image Z Finset.card ⟨_,start⟩
  obtain ⟨h,lt⟩ := Finset.mem_filter.mp hit
  have sub := Finset.mem_powerset.mp h
  refine ⟨T,sub,lt,?_⟩
  intro U small card
  by_contra! fail
  exact card.not_ge (low U (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (small.trans sub),fail⟩))

theorem Least.one (s : Least G T) : T.card = budget G T + 1 := by
  classical
  have ne : T.Nonempty := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt s.shortfall)
  obtain ⟨p,hp⟩ := ne
  have small := s.minimum (T.erase p) (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem hp)
  have le : budget G (T.erase p) ≤ budget G T :=
    Finset.sum_le_sum_of_subset (accounts_mono (Finset.erase_subset _ _))
  rw [Finset.card_erase_of_mem hp] at small
  have := s.shortfall
  omega

theorem Least.over (s : Least G T) (m : h ∈ accounts G T) :
    G.degree h - 6 < (requests G T h).card := by
  classical
  let B := requests G T h
  let A := T \ B
  have sub : B ⊆ T := Finset.filter_subset _ _
  have split : A.card + B.card = T.card := Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨_,p,mp,e⟩ := member.mp m
  have pos : 0 < B.card := Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨mp,e⟩⟩
  have inside : A ⊆ T := Finset.sdiff_subset
  have away : h ∉ accounts G A := by
    intro w
    obtain ⟨_,v,j,d⟩ := member.mp w
    exact (Finset.mem_sdiff.mp j).2 (Finset.mem_filter.mpr ⟨inside j,d⟩)
  have inc : insert h (accounts G A) ⊆ accounts G T :=
    Finset.insert_subset_iff.mpr ⟨m,accounts_mono inside⟩
  have pay : (G.degree h - 6) + budget G A ≤ budget G T := by
    unfold budget
    rw [← Finset.sum_insert (f := fun x => G.degree x - 6) away]
    exact Finset.sum_le_sum_of_subset inc
  have := s.minimum A inside (by omega)
  have := s.shortfall
  change _ < B.card
  omega

/-- A nonempty proper part has a high neighbour in common with its complement. -/
theorem Least.crossing (s : Least G T) (inc : U ⊆ T) (ne : U.Nonempty) (lt : U.card < T.card) :
    ∃ h, h ∈ accounts G U ∧ h ∈ accounts G (T \ U) := by
  classical
  by_contra! separate
  have split := Finset.card_sdiff_add_card_eq_card inc
  have pos := Finset.card_pos.mpr ne
  have pay := s.minimum U inc lt
  have pay' := s.minimum (T \ U) Finset.sdiff_subset (by omega)
  have apart : Disjoint (accounts G U) (accounts G (T \ U)) :=
    Finset.disjoint_left.mpr separate
  have cost : budget G U + budget G (T \ U) ≤ budget G T := by
    unfold budget
    rw [← Finset.sum_union apart]
    exact Finset.sum_le_sum_of_subset
      (Finset.union_subset (accounts_mono inc) (accounts_mono Finset.sdiff_subset))
  have := s.shortfall
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
