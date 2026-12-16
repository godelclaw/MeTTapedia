import MettapediaFourColor.HingeFanNative
import MettapediaFourColor.NativeFourCycleChord
import MettapediaFourColor.WheelNeighborhood

/-!
# Straight cycles of length five or six force the two rims

At a six a straight walk leaves through the edge opposite its entrance.
On a five/six sphere every triangle is facial. Thus an off-cycle tip
beside one edge cannot also touch a centre two steps further along.
In the hexagonal case an identification across the cycle would
also produce a four-cycle without a chord. Together these two tests
supply the entire indexed band before a reduction is chosen.
-/
namespace FourColor.FiveRingReturn
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap WheelNeighborhood

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

structure StraightCycle (rot : Data G) (m : ℕ) where
  c : Fin (m+5) ↪ V
  edge : ∀ i, G.Adj (c i) (c (i+1))
  six : ∀ i, G.degree (c i) = 6
  opposite : ∀ i, neighbor rot (⟨(c i,c (i+1)),edge i⟩ : G.Dart) (3 : Fin 6) = c (i-1)

abbrev Straight (rot : Data G) := StraightCycle rot 0

namespace StraightCycle
variable {rot : Data G} {m : ℕ} (s : StraightCycle rot m)
  (sph : SphericalSixStarSupply.Sphere G rot)
  (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (short : m = 0 ∨ m = 1)

local notation "Column" => Fin (m+5)
local notation "cycle" => FiniteAntiprism.cycle m

theorem cycle_apply (i : Column) : cycle i = i+1 := by
  simp [FiniteAntiprism.cycle,finRotate_apply]

def out (i : Column) : G.Dart := ⟨(s.c i,s.c (i+1)),s.edge i⟩
def atLink (i : Column) (j : Fin 6) := neighbor rot (s.out i) j
omit [DecidableEq V] in
theorem zero (i : Column) : s.atLink i 0 = s.c (i+1) := rfl
omit [DecidableEq V] in
theorem three (i : Column) : s.atLink i 3 = s.c (i-1) := s.opposite i

omit [DecidableEq V] in
theorem adj (i : Column) (j : Fin 6) : G.Adj (s.c i) (s.atLink i j) :=
  adjacent rot (s.out i) j

include sph in
theorem inj (i : Column) : Function.Injective (s.atLink i) :=
  neighbor_injective rot (s.out i) sph.cyclic (s.six i) (by decide)

include sph in
theorem turn (i : Column) (j : Fin 6) :
    Corner rot (s.c i) (s.atLink i j) (s.atLink i (j+1)) := by
  have eq : next (by decide : 0 < 6) j = j+1 := by fin_cases j <;> rfl
  rw [← eq]
  exact corner rot (s.out i) sph.cyclic (s.six i) (by decide) j

include sph in
theorem tri : Triangular rot :=
  EulerianDartGeometry.triangular _ (EulerianSphere.ofSimple _ sph)

omit [Fintype V] [DecidableEq V] in
private theorem unique {a b c d : V} (h : Corner rot a b c) (k : Corner rot a b d) :
    c = d := by
  obtain ⟨_,_,u⟩ := h
  obtain ⟨_,_,v⟩ := k
  exact congrArg (fun e : G.Dart => e.snd) (u.symm.trans v)

omit [Fintype V] [DecidableEq V] in
private theorem before {a b c d : V} (h : Corner rot a c b) (k : Corner rot a d b) :
    c = d := by
  obtain ⟨_,_,u⟩ := h
  obtain ⟨_,_,v⟩ := k
  exact congrArg (fun e : G.Dart => e.snd) (rot.vertexRotation.injective (u.trans v.symm))

/-- The two vertices incident to an oriented cycle edge, one on either side. -/
def tip (i : Column) (b : Bool) := s.atLink i (if b then 1 else 5)

include sph in
theorem other (i : Column) (b : Bool) :
    s.tip i b = s.atLink (i+1) (if b then 2 else 4) := by
  have left : s.atLink (i+1) 3 = s.c i := by rw [three,add_sub_cancel_right]
  cases b
  · have fromLeft : Corner rot (s.c i) (s.tip i false) (s.c (i+1)) := s.turn sph i 5
    have right := s.turn sph (i+1) 3
    rw [left] at right
    exact unique ((fromLeft.rotate rot (tri sph)).rotate rot (tri sph)) right
  · have fromLeft : Corner rot (s.c i) (s.c (i+1)) (s.tip i true) := s.turn sph i 0
    have right : Corner rot (s.c (i+1)) (s.atLink (i+1) 2) (s.atLink (i+1) 3) :=
      s.turn sph (i+1) 2
    rw [left] at right
    exact before (fromLeft.rotate rot (tri sph)) right

include sph deg in
theorem forbidden (i : Column) (j : Fin 6) (skip : j ≠ 1 ∧ j ≠ 5) :
    ¬ G.Adj (s.c (i+1)) (s.atLink i j) := by
  intro edge
  have h := (rim_adj_iff rot (s.out i) (tri sph) sph.cyclic (s.six i) (by decide)
    (fun _ _ _ => NativeFaceCorners.triangle_facial rot sph deg) 0 j).mp edge
  exact (by decide +kernel : ∀ a : Fin 6, a ≠ 1 ∧ a ≠ 5 →
    a = next (Nat.zero_lt_succ 5) 0 ∨ (0 : Fin 6) = next (Nat.zero_lt_succ 5) a → False) j skip h

include sph deg in
theorem chord (i : Column) : ¬ G.Adj (s.c i) (s.c (i+1+1)) := by
  have ne := s.forbidden sph deg (i+1) 3 (by decide)
  rw [three,add_sub_cancel_right] at ne
  exact fun h => ne h.symm

include sph deg in
theorem beyond (i : Column) (b : Bool) :
    ¬ G.Adj (s.c (i+1+1)) (s.tip i b) := by
  rw [other s sph]
  exact s.forbidden sph deg (i+1) _ (by cases b <;> decide)

include sph deg in
theorem diameter (i : Column) : ¬ G.Adj (s.c i) (s.c (i+1+1+1)) := by
  intro edge
  have x := s.chord sph deg i
  have y := s.chord sph deg (i+1)
  have diff (j : Column) : s.c j ≠ s.c (j+1+1) := by
    apply s.c.injective.ne
    simpa only [cycle_apply] using (FiniteAntiprism.no_two m j).symm
  exact (NativeFourCycleChord.four_cycle_chord rot sph deg (s.edge i)
    (s.edge (i+1)) (s.edge (i+1+1)) edge.symm (diff i) (diff (i+1))).elim x y

include sph deg short in
theorem off (i j : Column) (b : Bool) : s.tip i b ≠ s.c j := by
  intro eq
  have e := s.adj i (if b then 1 else 5)
  change G.Adj _ (s.tip i b) at e
  rw [eq] at e
  have e' : G.Adj (s.c (i+1)) (s.c j) := by
    rw [← eq,other s sph]
    exact s.adj _ _
  have cases' : ∀ p q : Column, q = p ∨ q = p+1 ∨ q = p+1+1 ∨
      p = q+1+1 ∨ p+1 = q+1+1 ∨ q = p+1+1+1 := by
    rcases short with rfl|rfl <;> decide +kernel
  rcases cases' i j with u|u|u|u|u|u
  · exact e.ne (congrArg s.c u.symm)
  · exact e'.ne (congrArg s.c u.symm)
  · exact s.chord sph deg i (u ▸ e)
  · exact s.chord sph deg j (u ▸ e.symm)
  · exact s.chord sph deg j (u ▸ e'.symm)
  · exact s.diameter sph deg i (u ▸ e)

include sph in
theorem consecutive (i : Column) (a b : Bool) : s.tip i a ≠ s.tip (i+1) b := by
  rw [other s sph i a]
  exact (s.inj sph (i+1)).ne (by cases a <;> cases b <;> decide)

include sph deg short in
theorem separate (i j : Column) (a b : Bool) (eq : s.tip i a = s.tip j b) :
    i = j ∧ a = b := by
  have cases' : ∀ p q : Column, p = q ∨ q = p+1 ∨ p = q+1 ∨
      q = p+1+1 ∨ p = q+1+1 ∨ q = p+1+1+1 := by
    rcases short with rfl|rfl <;> decide +kernel
  rcases cases' i j with u|u|u|u|u|u
  · subst j
    have same := s.inj sph i eq
    exact ⟨rfl,by cases a <;> cases b <;> first | rfl | contradiction⟩
  · subst j; exact (s.consecutive sph i a b eq).elim
  · subst i; exact (s.consecutive sph j b a eq.symm).elim
  · subst j; exact (s.beyond sph deg i a (by rw [eq]; exact s.adj _ _)).elim
  · subst i; exact (s.beyond sph deg j b (by rw [← eq]; exact s.adj _ _)).elim
  · subst j
    have left : G.Adj (s.tip i a) (s.c (i+1)) := by
      rw [other s sph]; exact (s.adj _ _).symm
    have right : G.Adj (s.c (i+1+1+1)) (s.tip i a) := by
      rw [eq]; exact s.adj _ _
    have far (j : Column) : j ≠ j+1+1 := by
      simpa only [cycle_apply] using (FiniteAntiprism.no_two m j).symm
    have split := NativeFourCycleChord.four_cycle_chord rot sph deg left
      (s.edge (i+1)) (s.edge (i+1+1)) right (s.off sph deg short i _ a)
      (s.c.injective.ne (far _))
    exact (split.elim (fun h => s.beyond sph deg i a h.symm) (s.chord sph deg (i+1))).elim

open CylinderDarts
local notation "Loc" => CyclicBandFold.Vertex 1 Column

def vertex (v : Loc) : V :=
  ![fun i => s.tip (i-1) false,fun i => s.c i,fun i => s.tip i true] v.1 v.2

include sph deg short in
theorem distinct : Function.Injective s.vertex := by
  rintro ⟨r,i⟩ ⟨t,j⟩ eq
  fin_cases r <;> fin_cases t
  · have same := (s.separate sph deg short (i-1) (j-1) false false eq).1
    exact Prod.ext rfl (sub_left_inj.mp same)
  · exact (s.off sph deg short (i-1) j false eq).elim
  · exact Bool.false_ne_true (s.separate sph deg short (i-1) j false true eq).2 |>.elim
  · exact (s.off sph deg short (j-1) i false eq.symm).elim
  · exact Prod.ext rfl (s.c.injective (show s.c i = s.c j from eq))
  · exact (s.off sph deg short j i true eq.symm).elim
  · exact Bool.false_ne_true (s.separate sph deg short i (j-1) true false eq).2.symm |>.elim
  · exact (s.off sph deg short i j true eq).elim
  · exact Prod.ext rfl (s.separate sph deg short i j true true eq).1

include sph in
theorem lowerFace (r : Band 1) (i : Column) : Corner rot
    (s.vertex (lower r,cycle i)) (s.vertex (upper r,i)) (s.vertex (lower r,i)) := by
  rw [cycle_apply]
  fin_cases r
  · change Corner rot (s.tip (i+1-1) false) (s.c i) (s.tip (i-1) false)
    rw [add_sub_cancel_right,other s sph (i-1),sub_add_cancel]
    exact ((s.turn sph i 4).rotate rot (tri sph)).rotate rot (tri sph)
  · exact (s.turn sph i 0).rotate rot (tri sph)

include sph in
theorem upperFace (r : Band 1) (i : Column) : Corner rot
    (s.vertex (lower r,cycle i)) (s.vertex (upper r,cycle i)) (s.vertex (upper r,i)) := by
  rw [cycle_apply]
  fin_cases r
  · change Corner rot (s.tip (i+1-1) false) (s.c (i+1)) (s.c i)
    rw [add_sub_cancel_right]
    exact (s.turn sph i 5).rotate rot (tri sph)
  · change Corner rot (s.c (i+1)) (s.tip (i+1) true) (s.tip i true)
    rw [other s sph i]
    exact s.turn sph (i+1) 1

omit [Fintype V] [DecidableEq V] in
private theorem leftEdge {a b d : V} (h : Corner rot a b d) : G.Adj a b := by
  obtain ⟨e,_⟩ := h
  exact e

include sph in
theorem along {x y : Loc} (e : CyclicBandFold.rel cycle 1 x y) :
    G.Adj (s.vertex x) (s.vertex y) := by
  rcases x with ⟨r,i⟩
  rcases y with ⟨t,j⟩
  change (r = t ∧ j = cycle i) ∨ (r.val + 1 = t.val ∧ (j = i ∨ i = cycle j)) at e
  rcases e with ⟨rfl,rfl⟩ | ⟨step,h⟩
  · fin_cases r
    · exact (leftEdge (((s.lowerFace sph 0 i).rotate rot (tri sph)).rotate rot (tri sph)))
    · exact (leftEdge (((s.lowerFace sph 1 i).rotate rot (tri sph)).rotate rot (tri sph)))
    · exact (leftEdge ((s.upperFace sph 1 i).rotate rot (tri sph))).symm
  · let band : Band 1 := ⟨r.val,by omega⟩
    have low : lower band = r := Fin.ext rfl
    have high : upper band = t := Fin.ext step
    rcases h with rfl|rfl
    · rw [← low,← high]
      exact (leftEdge ((s.lowerFace sph band j).rotate rot (tri sph))).symm
    · rw [← low,← high]
      exact leftEdge (s.lowerFace sph band j)

def cells (sph : SphericalSixStarSupply.Sphere G rot)
    (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6) (short : m = 0 ∨ m = 1) :
    NativeBandCells.Cells G rot cycle 1 where
  hom := ⟨s.vertex, by
    rintro a b ⟨_,h|h⟩
    · exact s.along sph h
    · exact (s.along sph h).symm⟩
  injective := s.distinct sph deg short
  lower := s.lowerFace sph
  upper := s.upperFace sph

end StraightCycle

namespace Straight
variable {rot : Data G} (s : Straight rot)
  (sph : SphericalSixStarSupply.Sphere G rot)
  (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

abbrev cells := StraightCycle.cells s sph deg (Or.inl rfl)

include s sph deg in
theorem reduce (ih : FanCaps.Below (Fintype.card G.Dart)) : G.Colorable 4 :=
  FanNative.reduce (cells s sph deg) (by decide) (StraightCycle.tri sph) sph.cyclic sph
    (fun v => by rcases deg v with h | h <;> omega) ih

end Straight
end
end FourColor.FiveRingReturn
