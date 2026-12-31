import MettapediaFourColor.StraightRouteLoad

/-!
# An adjacent pentagon in the separated pair

Group together the destinations of the bare pentagons and all their
requesters. A shortage there has a direct witness. The other group
retains only direct requests and uses disjoint capacity.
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
open Port.Wheel Parallel Ternary Surround.Incidence

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}
  {S T U : Finset W}

variable {F : W → W}

def arrived (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (S : Finset W) :=
  (hubs G F S).biUnion (atHead G F S)

theorem Routed.direct (s : Routed G F) (test : Tested G S) (sub : T ⊆ S)
    (out : ∀ p ∈ T, p ∉ arrived G F S) (mp : p ∈ T) : Touch G p := by
  by_contra no
  have b := s.go p ⟨test _ (sub mp),no⟩
  apply out p mp
  exact Finset.mem_biUnion.mpr ⟨F p,Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp b).1,p,sub mp,no,rfl⟩,
    Finset.mem_filter.mpr ⟨sub mp,.inr ⟨no,rfl⟩⟩⟩

omit [Fintype W] in
theorem gets_edge (touch : Touch G p) (e : ReachHigh G p h) : G.Adj p h :=
  e.resolve_right (fun k => k.1 touch)

theorem Routed.disjoint (s : Routed G F) (test : Tested G S) (sub : T ⊆ S)
    (out : ∀ p ∈ T, p ∉ arrived G F S) : Disjoint (hubs G F S) (accounts G T) := by
  apply Finset.disjoint_left.mpr
  intro h m b
  obtain ⟨_,p,mp,r⟩ := member.mp b
  have ph := gets_edge (s.direct test sub out mp) r
  exact out p mp (Finset.mem_biUnion.mpr ⟨h,m,Finset.mem_filter.mpr ⟨sub mp,.inl ph⟩⟩)

omit [Fintype W] in
theorem direct_part (sub : T ⊆ S) (toward : ∀ p ∈ T, Touch G p)
    (hit : Conflict G T) (F : W → W) : DirectClash G F S := by
  obtain ⟨h,hi,full,a,ma,b,mb,ah,bh,ne,far⟩ := hit
  refine ⟨h,hi,full.trans_le (Finset.card_le_card ?_),a,sub ma,b,sub mb,
    gets_edge (toward a ma) ah,.inl (gets_edge (toward b mb) bh),ne,far⟩
  intro p m
  obtain ⟨mp,ph⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨sub mp,.inl (gets_edge (toward _ mp) ph)⟩

theorem Routed.arrivals_fit (s : Routed G F) (safe : Covered G) (test : Tested G S)
    (none : ¬DirectClash G F S) :
    (arrived G F S).card ≤ ∑ h ∈ hubs G F S, (G.degree h - 6) := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
  intro h m
  exact le_of_not_gt fun full => none (s.mixed safe test m full)

include geo in
theorem Routed.within (s : Routed G F) (safe : PairChecks R)
    (one : Unique G) (select : Selection G) (test : Tested G S)
    (none : ¬DirectClash G F S) : S.card ≤ budget G S := by
  classical
  let T := S \ arrived G F S
  have sub : T ⊆ S := Finset.sdiff_subset
  have out (p) (m : p ∈ T) : p ∉ arrived G F S := (Finset.mem_sdiff.mp m).2
  have no : ¬Conflict G T :=
    fun hit => none (direct_part sub (fun _ m => s.direct test sub out m) hit F)
  have pay := feasible geo safe one select (fun p m => test p (sub m)) no
  have part : S.card ≤ T.card + (arrived G F S).card := Finset.card_le_card_sdiff_add_card
  refine part.trans ((Nat.add_le_add pay (s.arrivals_fit safe.cov test none)).trans ?_)
  unfold budget
  rw [← Finset.sum_union (s.disjoint test sub out).symm]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset (accounts_mono sub) (s.inside test))

def Supplied (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) :=
  ∀ S : Finset W, Tested G S → (Fives G).card < S.card + 12 → DirectClash G F S

include geo in
theorem Routed.supplied (s : Routed G F) (safe : PairChecks R) (one : Unique G)
    (select : Selection G)
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    Supplied G F := by
  intro S test many
  by_contra none
  have := s.within geo safe one select test none
  have := limit euler S
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
