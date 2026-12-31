import MettapediaFourColor.StraightBareAssignment

/-!
# An overload receiving a routed pentagon also receives a direct one

A bare pentagon makes one request. Other pentagons retain their
direct contacts. The joint assignment keeps all the bare requests
within capacity, even before any omissions.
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

def send (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (p h : W) :=
  G.Adj p h ∨ (¬ Touch G p ∧ F p = h)

def atHead (G : SimpleGraph W) [G.LocallyFinite] (F : W → W)
    (S : Finset W) (h : W) :=
  S.filter (fun p => send G F p h)

def hubs (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (S : Finset W) :=
  (LargeFaces G).filter fun h => ∃ p ∈ S, ¬ Touch G p ∧ F p = h

def DirectClash (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (S : Finset W) :=
  ∃ h, 7 ≤ G.degree h ∧ G.degree h - 6 < (atHead G F S h).card ∧
    ∃ a ∈ S, ∃ b ∈ S, G.Adj a h ∧ send G F b h ∧ a ≠ b ∧ ¬G.Adj a b

theorem Routed.path (s : Routed G F) (low : G.degree p = 5)
    (req : send G F p h) : ReachHigh G p h := by
  rcases req with edge|⟨bare,rfl⟩
  · exact .inl edge
  obtain ⟨_,x,e,t⟩ := destination_iff.mp (s.go p ⟨low,bare⟩)
  exact .inr ⟨bare,x,t.symm,e.symm⟩

theorem Routed.inside (s : Routed G F) (test : Tested G S) :
    hubs G F S ⊆ accounts G S := by
  intro h m
  obtain ⟨hi,p,hp,no,sel⟩ := Finset.mem_filter.mp m
  exact member.mpr ⟨(Finset.mem_filter.mp hi).2,p,hp,
    s.path (test p hp) (.inr ⟨no,sel⟩)⟩

theorem Routed.has_first (s : Routed G F) (test : Tested G S)
    (full : G.degree h - 6 < (atHead G F S h).card) :
    ∃ a ∈ S, G.Adj a h := by
  by_contra! none
  apply full.not_ge
  refine le_trans (Finset.card_le_card ?_) (s.fit h)
  intro x m
  obtain ⟨mx,edge|⟨no,eq⟩⟩ := Finset.mem_filter.mp m
  · exact (none x mx edge).elim
  exact Finset.mem_filter.mpr ⟨mem_holes.mpr ⟨test x mx,no⟩,eq⟩

theorem Routed.mixed (s : Routed G F) (safe : Covered G)
    (test : Tested G S) (m : h ∈ hubs G F S)
    (full : G.degree h - 6 < (atHead G F S h).card) : DirectClash G F S := by
  obtain ⟨hi,b,mb,no,eq⟩ := Finset.mem_filter.mp m
  have high : 7 ≤ G.degree h := (Finset.mem_filter.mp hi).2
  obtain ⟨a,ma,e⟩ := s.has_first test full
  refine ⟨h,high,full,a,ma,b,mb,e,.inr ⟨no,eq⟩,?_,?_⟩
  · rintro rfl
    exact no ⟨_,e,high⟩
  intro ab
  obtain ⟨_,eb,top⟩ := safe (test a ma) ab (by rw [test b mb]; decide)
  exact no ⟨_,eb,top⟩

theorem Routed.monotone (s : Routed G F) (test : Tested G S) (h : W) :
    atHead G F S h ⊆ requests G S h := by
  intro p m
  obtain ⟨mp,hit⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨mp,s.path (test _ mp) hit⟩

theorem Routed.as_conflict (s : Routed G F) (test : Tested G S)
    (hit : DirectClash G F S) : Conflict G S := by
  obtain ⟨h,d,full,a,ma,b,mb,ah,bh,ne,far⟩ := hit
  exact ⟨h,d,full.trans_le (Finset.card_le_card (s.monotone test h)),a,ma,b,mb,
    .inl ah,s.path (test _ mb) bh,ne,far⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
