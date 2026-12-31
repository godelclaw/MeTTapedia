import MettapediaFourColor.StraightRoutePlan

/-!
# Six short pairs with distinct hubs for the indirect arms

All six choices use the same routing. The second pentagon can be
reached through a six at most once at any hub.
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

variable {F : W → W} {l : List (W × W × W)}

def Places (G : SimpleGraph W) [G.LocallyFinite] (F : W → W)
    (l : List (W × W × W)) :=
  ∀ ⦃h a b⦄, (h, a, b) ∈ l → LocalPair G F h a b ∧ quota G h ≤ 1

def Different (G : SimpleGraph W) [G.LocallyFinite] (l : List (W × W × W)) :=
  ∀ ⦃h a b c e⦄, (h, a, b) ∈ l → (h, c, e) ∈ l → BareFive G b → BareFive G e → b = e

omit [Fintype W] in
theorem LocalPair.at_hub (hit : LocalPair G F h a b)
    (high : 7 ≤ G.degree h) (bare : BareFive G b) : F b = h := by
  rcases hit with direct|via
  · exact (bare.2 ⟨_,direct.2.1.symm,high⟩).elim
  exact via.2.2.1

theorem Routed.unique_head (route : Routed G F) (size : quota G h ≤ 1)
    (left : BareFive G b) (right : BareFive G e) (l : F b = h) (r : F e = h) :
    b = e :=
  Finset.card_le_one.mp ((route.reserve h).trans size) b
    (Finset.mem_filter.mpr ⟨mem_holes.mpr left,l⟩) e
    (Finset.mem_filter.mpr ⟨mem_holes.mpr right,r⟩)

variable [DecidableEq W]

theorem Picks.high (s : Picks G S l) (m : (h, a, b) ∈ l) : 7 ≤ G.degree h := by
  induction s with
  | nil => simp at m
  | take d _ _ _ _ _ _ _ _ ih =>
    simp only [List.mem_cons,Prod.mk.injEq] at m
    rcases m with ⟨rfl,_,_⟩|r
    · exact d
    exact ih r

theorem Places.different (s : Picks G S l) (part : Places G F l) (route : Routed G F) :
    Different G l := by
  intro h a b c e first second left right
  have high := s.high first
  exact route.unique_head (part first).2 left right ((part first).1.at_hub high left)
    ((part second).1.at_hub high right)

theorem Plan.choose_pairs (safe : Covered G) (s : Plan G F)
    (n : ℕ) (B : Finset W) (room : B.card + 2 * n ≤ 12) :
    ∃ l, Picks G B l ∧ Places G F l ∧ l.length = n := by
  induction n generalizing B with
  | zero => exact ⟨[],.nil B,by simp [Places],rfl⟩
  | succ n ih =>
    have left : Tested G (Fives G \ B) := fun _ m =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp m).1).2
    have split : (Fives G).card ≤ (Fives G \ B).card + B.card :=
      Finset.card_le_card_sdiff_add_card
    obtain ⟨h,⟨high,full,_⟩,_,small,a,ma,b,mb,hit⟩ := s _ left (by omega)
    obtain ⟨ah,bh,ne,far⟩ := hit.forget.separated safe high (left a ma)
    have less : (insert a (insert b B)).card + 2 * n ≤ 12 := by
      have := Finset.card_insert_le a (insert b B)
      have := Finset.card_insert_le b B
      omega
    obtain ⟨l,p,loc,size⟩ := ih _ less
    refine ⟨_,.take high full ma mb (.inl ah) bh ne far p,?_,by simp [size]⟩
    intro k x y m
    simp only [List.mem_cons,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl,rfl⟩|r
    · exact ⟨hit,small⟩
    exact loc r

theorem Reserved.six (s : Reserved G) (r : Routed G F) :
    ∃ l, Picks G ∅ l ∧ Places G F l ∧ Different G l ∧
      l.length = 6 ∧ (endpoints l).Nodup ∧ (endpoints l).length = 12 := by
  obtain ⟨l,p,t,u⟩ := (s.any r).choose_pairs s.covered 6 ∅ (by simp)
  exact ⟨l,p,t,t.different p r,u,p.fresh.1,by rw [endpoints_length,u]⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
