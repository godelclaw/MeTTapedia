import MettapediaFourColor.StraightRouteClose

/-!
# One assignment works after any eleven omissions

The route of every bare pentagon is fixed before choosing the
omissions. Any single choice may be prescribed in advance.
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

def Close (G : SimpleGraph W) [G.LocallyFinite] (h a b : W) :=
  ShortArc G h a b ∨ (G.degree h ≤ 10 ∧ BareFive G b ∧ Carrier G h a b)

def Focus (G : SimpleGraph W) [G.LocallyFinite] (S : Finset W) (h : W) :=
  7 ≤ G.degree h ∧ G.degree h - 6 < (requests G S h).card ∧
  G.degree h ≤ (spokeSet G S h).card + 6

def ArcSupply (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ S : Finset W, Tested G S → (Fives G).card < S.card + 12 →
    ∃ h, Focus G S h ∧ ∃ a ∈ S, ∃ b ∈ S, Close G h a b

def Plan (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) :=
  ∀ S : Finset W, Tested G S → (Fives G).card < S.card + 12 →
    ∃ h, Focus G S h ∧ G.degree h - 6 < (atHead G F S h).card ∧ quota G h ≤ 1 ∧
      ∃ a ∈ S, ∃ b ∈ S, LocalPair G F h a b

variable {F : W → W}

omit [Fintype W] in
theorem LocalPair.forget (hit : LocalPair G F h a b) : Close G h a b := by
  rcases hit with e|⟨d,r,_,c⟩
  · exact .inl e
  exact .inr ⟨d,r,c⟩

omit [Fintype W] in
theorem Close.separated (safe : Covered G) (hit : Close G h a b) (high : 7 ≤ G.degree h)
    (da : G.degree a = 5) : G.Adj a h ∧ ReachHigh G b h ∧ a ≠ b ∧ ¬G.Adj a b := by
  rcases hit with ⟨l,r,ne,far,_⟩|⟨_,bare,x,arc,xb,_⟩
  · exact ⟨l.symm,.inl r.symm,ne,far⟩
  refine ⟨arc.1.symm,.inr ⟨bare.2,x,xb.symm,arc.2.1.symm⟩,?_,?_⟩
  · rintro rfl
    exact bare.2 ⟨_,arc.1.symm,high⟩
  intro ab
  obtain ⟨_,e,t⟩ := safe da ab (by rw [bare.1]; decide)
  exact bare.2 ⟨_,e,t⟩

theorem Plan.supply (s : Plan G F) : ArcSupply G := by
  intro S test many
  obtain ⟨h,head,_,_,a,ma,b,mb,c⟩ := s S test many
  exact ⟨h,head,a,ma,b,mb,c.forget⟩

include geo in
theorem Routed.plan (s : Routed G F) (rules : LastRules R) (safe : PairChecks R)
    (one : Unique G) (select : Selection G) : Plan G F := by
  intro S test many
  have full := s.supplied geo safe one select rules.balance S test many
  obtain ⟨h,d,bill,hit⟩ := s.short_pair geo rules test full
  obtain ⟨dense,limit⟩ := s.dense geo rules test d bill
  exact ⟨h,⟨d,bill.trans_le (Finset.card_le_card (s.monotone test h)),dense⟩,
    bill,limit,hit⟩

structure Reserved (G : SimpleGraph W) [G.LocallyFinite] : Prop where
  covered : Covered G
  all : ∃ f, Routed G f
  pin : ∀ ⦃p h⦄, BareFive G p → h ∈ destinations G p → ∃ f, Routed G f ∧ f p = h
  any : ∀ ⦃f⦄, Routed G f → Plan G f

theorem Reserved.supply (r : Reserved G) : ArcSupply G := by
  obtain ⟨_,s⟩ := r.all
  exact (r.any s).supply

include geo in
theorem reserve (rules : LastRules R) (safe : PairChecks R)
    (one : Unique G) (select : Selection G) : Reserved G :=
  ⟨rules.cov,route_all geo rules,fun _ _ b e => route_any geo rules b e,
    fun _ s => s.plan geo rules safe one select⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
