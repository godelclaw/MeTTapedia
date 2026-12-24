import MettapediaFourColor.LocalPortRingHubs
import MettapediaFourColor.LocalPortRingSpread

/-!
# Recognizing the joint list problem in a closed system

The sixes are independent. Every five has a unique anchor,
and two adjacent fives cannot share it. Around that anchor,
only the two outer seam positions can be neighbours of the
five in the list problem.
-/
namespace FourColor.Augment.Local.Port.Ring
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {H : V → Prop} {x y z u v : V}
open CurvatureSixStarSupply
namespace Circuit

variable (f : Circuit G H) (geo : WheelGeometricDomain.Data R) (law : Budget.SingleSide G)
  (con : G.Connected) (start : H z)

include f geo in
theorem first_edge (hy : H y) : ∃ v ∈ fives G, G.Adj y v := by
  obtain ⟨x,e,six⟩ := f.start hy
  let d : G.Dart := ⟨(y,x),e⟩
  let n := G.degree y - 5
  have size : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (geo.minimum_degree y)).symm
  have a : petal R d (0 : Index n) = x := by
    change (WheelNeighborhood.around R d 0).snd = _
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  have l := (Fan.read geo d size).next 0
  rw [a] at l
  have edge := petal_adjacent R d (0+1 : Index n)
  have five := ((f.send hy e six).1.sides _ l edge).1
  exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,five⟩,edge⟩

include f geo law in
theorem at_five (hy : H y) (yu : G.Adj y u) (five : G.degree u = 5) :
    Wheel.Budget.fee G y u = 0 ∧ ∀ v, G.Adj y v → G.Adj u v → G.degree v = 6 := by
  rcases f.rim law geo hy yu with six|⟨_,a,b⟩
  · omega
  exact ⟨a,b⟩

include f geo law con start in
theorem two : Thin G (fives G) := by
  intro u m
  have five : G.degree u = 5 := (Finset.mem_filter.mp m).2
  obtain hu|⟨y,hy,yu⟩ := f.cover geo law con start u
  · have := f.high hu
    omega
  let d : G.Dart := ⟨(y,u),yu⟩
  let n := G.degree y - 5
  have size : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (geo.minimum_degree y)).symm
  have first : petal R d (0 : Index n) = u := by
    change (WheelNeighborhood.around R d 0).snd = _
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  have bound := Fan.thin geo d size 0 (first.symm ▸ five)
  let a := Fan.before geo d size
  have sub : near G (fives G) u ⊆ {a 0,a (0+1)} := by
    intro v hv
    obtain ⟨mem,edge⟩ := mem_near.mp hv
    have low : G.degree v = 5 := (Finset.mem_filter.mp mem).2
    have away : v ∉ Wheel.core G y := by
      rintro (rfl|yv)
      · have := f.high hy
        omega
      have := (f.at_five geo law hy yu five).2 v yv edge
      omega
    rcases bound v away (show G.Adj (petal R d (0 : Index n)) v by rw [first]; exact edge)
      with l|r
    · exact Finset.mem_insert.mpr (.inl l)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr r))
  exact (Finset.card_le_card sub).trans Finset.card_le_two

include f geo law con start in
theorem remaining (m : x ∉ fives G) (off : ¬H x) :
    G.degree x = 6 ∧ ∃ y, H y ∧ G.Adj y x := by
  obtain ⟨y,hy,e⟩ := (f.cover geo law con start x).resolve_left off
  refine ⟨?_,y,hy,e⟩
  exact (f.rim law geo hy e).resolve_right (fun k =>
    m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k.1⟩))

include f geo law con start in
theorem spokes : Spokes G (fives G) H where
  separate := by
    intro v hv m
    have := f.high hv
    have : G.degree v = 5 := (Finset.mem_filter.mp m).2
    omega
  hubs := by
    intro v w hv hw e
    have := f.high hw
    rcases f.rim law geo hv e with six|⟨five,_⟩ <;> omega
  reserved := by
    intro v w mv hv mw hw e
    obtain ⟨six,y,hy,edge⟩ := f.remaining geo law con start mv hv
    exact (f.six_cover geo hy edge six e).2 (f.remaining geo law con start mw hw).1
  thin := f.two geo law con start
  unique := by
    intro v y w m hy hw a b
    have five : G.degree v = 5 := (Finset.mem_filter.mp m).2
    by_contra ne
    have zero := (f.at_five geo law hy a five).1
    have := Budget.fee_one G five a.symm (f.high hy) b.symm (f.high hw) ne
    omega
  distinct := by
    intro u v y m n hy a b e
    have low : G.degree v = 5 := (Finset.mem_filter.mp n).2
    have := (f.at_five geo law hy a (Finset.mem_filter.mp m).2).2 v b e
    omega

include f geo law con start in
theorem colour (small : Region.Supply G) :
    ∃ r, Vertex.Proper G r ∧ ∀ x, G.degree x = 6 → r x = 0 := by
  obtain ⟨u,m,e⟩ := f.first_edge geo start
  obtain ⟨r,ok,out⟩ := contract geo con (f.spokes geo law con start) start m e small
  refine ⟨r,ok,fun x six => out _ ?_ ?_⟩
  · intro mx
    have : G.degree x = 5 := (Finset.mem_filter.mp mx).2
    omega
  intro hx
  have := f.high hx
  omega

end Circuit
end
end FourColor.Augment.Local.Port.Ring
