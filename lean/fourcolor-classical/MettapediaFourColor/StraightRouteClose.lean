import MettapediaFourColor.StraightRouteCarrier

/-!
# Within three rim edges of a loaded spoke

Every overloaded destination witnessing a separated pair has a
choice with an arc of length two or three. If the second arm has
to go through a six, the hub has degree at most ten.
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

def NearDirect (G : SimpleGraph W) (S : Finset W) (h : W) :=
  ∃ a ∈ S, ∃ b ∈ S, ShortArc G h a b

def NearVia (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (S : Finset W) (h : W) :=
  G.degree h ≤ 10 ∧ ∃ a ∈ S, ∃ b ∈ S, BareFive G b ∧ F b = h ∧ Carrier G h a b

def LocalPair (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (h a b : W) :=
  ShortArc G h a b ∨
    (G.degree h ≤ 10 ∧ BareFive G b ∧ F b = h ∧ Carrier G h a b)

variable {F : W → W}

namespace Window
variable {n : ℕ} {d : G.Dart} (num : G.degree d.fst = n + 5)
local notation "z" => (petal R d : Index n → W)
include geo num
omit [Fintype W] in
theorem no_short [Finite W] (miss : ¬NearDirect G S d.fst) :
    Miss (fun i => z i ∈ S) := by
  intro i m
  exact ⟨fun p => miss ⟨_,m,_,p,arc geo num i _ (.inl rfl)⟩,
    fun p => miss ⟨_,m,_,p,arc geo num i _ (.inr rfl)⟩⟩

end Window

include geo in
omit [Fintype W] in
theorem six_blanks [Finite W] (high : 7 ≤ G.degree h) (miss : ¬NearDirect G S h)
    (ma : a ∈ S) (mb : b ∈ S) (ah : G.Adj a h) (bh : G.Adj b h)
    (ne : a ≠ b) (far : ¬G.Adj a b) :
    (spokeSet G S h).card + 5 < G.degree h := by
  let d : G.Dart := ⟨(h,a),ah.symm⟩
  let n := G.degree h - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (by omega : 5 ≤ G.degree h)).symm
  let z := (petal R d : Index n → W)
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) num bh.symm
  change z i = b at hi
  have nz : i ≠ 0 := by rintro rfl; exact ne hi
  have off : ¬G.Adj (z 0) (z i) := by rw [hi]; exact far
  have stop := (petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial 0 i).not.mp off
  have pair := Window.small (fun j => z j ∈ S) (show 7 ≤ n + 5 by omega)
    (Window.no_short geo num miss) ma (hi.symm ▸ mb) nz
    (fun e => stop (.inl e)) (fun e => stop (.inr e))
  rw [Window.spoke_count geo num,← num] at pair
  exact pair

include geo in
theorem Routed.indirect (s : Routed G F) (rules : LastRules R)
    (test : Tested G S) (high : 7 ≤ G.degree h)
    (full : G.degree h - 6 < (atHead G F S h).card)
    (ma : a ∈ S) (mb : b ∈ S) (ah : G.Adj a h) (bh : send G F b h)
    (ne : a ≠ b) (far : ¬G.Adj a b) (miss : ¬NearDirect G S h) : NearVia G F S h := by
  obtain ⟨dense,_⟩ := s.dense geo rules test high full
  have top : G.degree h ≤ 10 := by
    let d : G.Dart := ⟨(h,a),ah.symm⟩
    let n := G.degree h - 5
    have num : G.degree d.fst = n + 5 :=
      (Nat.sub_add_cancel (by omega : 5 ≤ G.degree h)).symm
    have bound := Window.thin _ (Window.no_short geo num miss)
    rw [Window.spoke_count geo num,← num] at bound
    change 5 * (spokeSet G S h).card ≤ 2 * G.degree h at bound
    omega
  have via : h ∈ hubs G F S := by
    by_contra off
    have sub : atHead G F S h ⊆ spokeSet G S h := by
      intro p m
      obtain ⟨mp,e|⟨no,eq⟩⟩ := Finset.mem_filter.mp m
      · exact Finset.mem_filter.mpr ⟨mp,e⟩
      exact (off (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,high⟩,p,mp,no,eq⟩)).elim
    have e := (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨mb,bh⟩))).2
    have := six_blanks geo high miss ma mb ah e ne far
    have := Finset.card_le_card sub
    omega
  obtain ⟨_,p,mp,no,ph⟩ := Finset.mem_filter.mp via
  have bare : BareFive G p := ⟨test _ mp,no⟩
  have paid := (destination_iff.mp (s.go p bare)).2
  rw [ph] at paid
  obtain ⟨q,mq,c⟩ := find_carrier geo rules high test bare paid dense
  exact ⟨top,q,mq,p,mp,bare,ph,c⟩

include geo in
theorem Routed.short_pair (s : Routed G F) (rules : LastRules R)
    (test : Tested G S) (hit : DirectClash G F S) :
    ∃ h, 7 ≤ G.degree h ∧ G.degree h - 6 < (atHead G F S h).card ∧
      ∃ a ∈ S, ∃ b ∈ S, LocalPair G F h a b := by
  obtain ⟨h,high,full,a,ma,b,mb,ah,bh,ne,far⟩ := hit
  refine ⟨h,high,full,?_⟩
  by_cases found : NearDirect G S h
  · obtain ⟨p,mp,q,mq,c⟩ := found
    exact ⟨p,mp,q,mq,.inl c⟩
  obtain ⟨top,p,mp,q,mq,dest⟩ := s.indirect geo rules test high full ma mb ah bh ne far found
  exact ⟨p,mp,q,mq,.inr ⟨top,dest⟩⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
