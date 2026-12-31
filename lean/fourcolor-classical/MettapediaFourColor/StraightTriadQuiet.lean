import MettapediaFourColor.StraightTriadReserve

/-!
# Branches force a separated contact and quiet requests fit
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

def quiet (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W) :=
  T.filter fun p => ¬ Sends G F T p

def Thin (G : SimpleGraph W) (U : Finset W) :=
  ∀ p ∈ U, (U.filter fun y => G.Adj p y).card ≤ 2

include geo
theorem no_triangle (s : Tight G F T) (safe : PairChecks R)
    (win : CornerSupply G) (mp : p ∈ quiet G F T) (ma : a ∈ quiet G F T)
    (mb : b ∈ quiet G F T) (pa : G.Adj p a) (pb : G.Adj p b) : ¬ G.Adj a b := by
  obtain ⟨pT, np⟩ := Finset.mem_filter.mp mp
  obtain ⟨aT, na⟩ := Finset.mem_filter.mp ma
  obtain ⟨bT, nb⟩ := Finset.mem_filter.mp mb
  intro ab
  rcases outgoing geo safe s.low s.loaded win pT aT bT pa pb ab with g | g | g
  · exact np g
  · exact na g
  exact nb g

/-- Two consecutive positions cannot both be marked. The translation
by one injects the marked positions into their complement. -/
theorem thin (s : Tight G F T) (safe : PairChecks R)
    (win : CornerSupply G) : Thin G (quiet G F T) := by
  classical
  intro p mp
  let Q := quiet G F T
  let N := Q.filter (fun y => G.Adj p y)
  let d := s.low p (Finset.mem_filter.mp mp).1
  by_cases ne : N.Nonempty
  swap
  · change N.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    simp
  obtain ⟨a, ha⟩ := ne
  obtain ⟨r, row, r0⟩ := RimAt.around geo d (Finset.mem_filter.mp ha).2
  let I := Finset.univ.filter fun i : Fin 5 => r i ∈ Q
  let J := I.image (fun i => i + 1)
  have size : J.card = I.card :=
    Finset.card_image_of_injective I (fun _ _ h => add_right_cancel h)
  have sep : Disjoint I J := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j, onJ, rfl⟩ := Finset.mem_image.mp hj
    exact no_triangle geo s safe win mp (Finset.mem_filter.mp onJ).2
      (Finset.mem_filter.mp hi).2 (row.spoke j) (row.spoke _) (row.edge geo.triangular j)
  have bound : I.card + J.card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint sep]
    exact (Finset.card_le_univ _).trans (by simp)
  have sub : N ⊆ I.image r := by
    intro x h
    obtain ⟨hx, px⟩ := Finset.mem_filter.mp h
    obtain ⟨i, rfl⟩ := row.covers px
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by omega))

theorem quiet_fit (s : Tight G F T) (safe : PairChecks R)
    (one : Unique G) (select : Selection G) (route : Routed G F)
    (sub : S ⊆ quiet G F T) : S.card ≤ value G F S := by
  classical
  have inc : S ⊆ T := sub.trans (Finset.filter_subset _ _)
  have test : Tested G S := fun p m => s.low p (inc m)
  have none : ¬ DirectClash G F S := by
    rintro ⟨h, d, full, a, ma, b, mb, ah, bh, ne, far⟩
    have le : atHead G F S h ⊆ atHead G F T h := Finset.filter_subset_filter _ inc
    exact (Finset.mem_filter.mp (sub ma)).2
      ⟨h, ⟨ah, d⟩, full.trans_le (Finset.card_le_card le), b, inc mb, bh, ne, far⟩
  let U := S \ arrived G F S
  have part : U ⊆ S := Finset.sdiff_subset
  have out (p) (m : p ∈ U) : p ∉ arrived G F S := (Finset.mem_sdiff.mp m).2
  have touch (p) (m : p ∈ U) : Touch G p := route.direct test part out m
  have direct : accounts G U ⊆ active G F S := by
    intro h m
    obtain ⟨d, p, mp, e⟩ := member.mp m
    exact is_active.mpr ⟨d, p, part mp, .inl (gets_edge (touch _ mp) e)⟩
  have bare : hubs G F S ⊆ active G F S := by
    intro h m
    obtain ⟨hi, p, hp, no, eq⟩ := Finset.mem_filter.mp m
    exact is_active.mpr ⟨(Finset.mem_filter.mp hi).2, p, hp, .inr ⟨no, eq⟩⟩
  have no : ¬ Conflict G U := fun hit => none (direct_part part touch hit F)
  have pay := feasible geo safe one select (fun p m => test p (part m)) no
  have sum : S.card ≤ U.card + (arrived G F S).card := Finset.card_le_card_sdiff_add_card
  refine sum.trans ((Nat.add_le_add pay (route.arrivals_fit safe.cov test none)).trans ?_)
  unfold budget
  rw [← Finset.sum_union (route.disjoint test part out).symm]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset direct bare)

end Flower
end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
