import MettapediaFourColor.FiveSixJointInduction

/-!
# A contact law for the vertices of degree six

Work inside any nonempty set closed under six-to-six contacts. If a centre
has no two separated contacts, its six-valent neighbours form a clique.
The facial link turns this into a paired rim or a single-tip fan.

In the opposite case, any missing edge forces a second missing edge at
each end, since a chordless square is impossible. Five centres are needed.
-/
namespace FourColor.ContactSelection

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open FiveSixCoverage WheelNeighborhood EulerianSphere
open EvenWheelBoundaryReading (Index)
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

def Split (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Prop :=
  ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.degree y = 6 ∧ G.degree z = 6 ∧ y ≠ z ∧ ¬ G.Adj y z

structure Cluster (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop where
  live : S.Nonempty
  six : ∀ x ∈ S, G.degree x = 6
  closed : ∀ x ∈ S, ∀ y, G.Adj x y → G.degree y = 6 → y ∈ S

def Stuck (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∀ x ∈ S, Split G x

variable {S : Finset V} (cl : Cluster G S) (stuck : Stuck G S)

include sphere degrees cl stuck in
theorem second_gap {x y : V} (hy : y ∈ S) (ne : x ≠ y) (gap : ¬ G.Adj x y) :
    ∃ z ∈ S, z ≠ y ∧ x ≠ z ∧ ¬ G.Adj x z := by
  obtain ⟨a,b,ya,yb,sa,sb,ab,missing⟩ := stuck y hy
  by_cases xa : G.Adj x a
  · have xb : ¬ G.Adj x b := fun e => (NativeFourCycleChord.four_cycle_chord
      rotation sphere degrees xa ya.symm yb e.symm ne ab).elim gap missing
    exact ⟨b,cl.closed y hy b yb sb,yb.ne.symm,fun eq => gap (eq.symm ▸ yb.symm),xb⟩
  · exact ⟨a,cl.closed y hy a ya sa,ya.ne.symm,fun eq => gap (eq.symm ▸ ya.symm),xa⟩

def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  S.filter (G.Adj x)

include sphere degrees cl stuck in
theorem room {x y : V} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (gap : ¬ G.Adj x y) :
    (contacts G S x).card + 3 ≤ S.card := by
  obtain ⟨z,hz,zy,xz,miss⟩ := second_gap rotation sphere degrees cl stuck hy ne gap
  have sub : insert x (insert y (insert z (contacts G S x))) ⊆ S :=
    Finset.insert_subset hx (Finset.insert_subset hy (Finset.insert_subset hz
      (Finset.filter_subset _ _)))
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [contacts,ne,xz]),
      Finset.card_insert_of_notMem (by simp [contacts,zy.symm,gap]),
      Finset.card_insert_of_notMem (by simp [contacts,miss])] at count
  exact count

include sphere degrees cl stuck in
theorem five_le : 5 ≤ S.card := by
  obtain ⟨x,hx⟩ := cl.live
  obtain ⟨y,z,xy,xz,sy,sz,yz,miss⟩ := stuck x hx
  have hy := cl.closed x hx y xy sy
  have bound := room rotation sphere degrees cl stuck hy (cl.closed x hx z xz sz) yz miss
  obtain ⟨a,b,ya,yb,sa,sb,ab,_⟩ := stuck y hy
  have sub : ({a,b} : Finset V) ⊆ contacts G S y := by
    simp [Finset.insert_subset_iff,contacts,cl.closed y hy a ya sa,cl.closed y hy b yb sb,ya,yb]
  have two := Finset.card_le_card sub
  simp [ab] at two
  omega

include sphere degrees cl stuck in
theorem small_contacts (small : S.card ≤ 5) {x : V} (hx : x ∈ S) :
    (contacts G S x).card ≤ 2 := by
  by_cases all : ∀ y ∈ S, x ≠ y → G.Adj x y
  · obtain ⟨y,z,xy,xz,sy,sz,yz,miss⟩ := stuck x hx
    have hy := cl.closed x hx y xy sy
    have bound := room rotation sphere degrees cl stuck hy (cl.closed x hx z xz sz) yz miss
    obtain ⟨a,b,ya,yb,sa,sb,ab,no⟩ := stuck y hy
    have ha := cl.closed y hy a ya sa
    have hb := cl.closed y hy b yb sb
    have xa : x ≠ a := by rintro rfl; exact no (all b hb ab)
    have xb : x ≠ b := by rintro rfl; exact no (all a ha ab.symm).symm
    have sub : ({x,a,b} : Finset V) ⊆ contacts G S y := by
      simp [Finset.insert_subset_iff,contacts,hx,ha,hb,xy.symm,ya,yb]
    have three := Finset.card_le_card sub
    simp [ab,xa,xb] at three
    omega
  · push Not at all
    obtain ⟨y,hy,ne,gap⟩ := all
    have := room rotation sphere degrees cl stuck hx hy ne gap
    omega

/- If the six contacts form a clique, start at one of them. Only the
two flanking slots can be six, and at most one flank can be six. -/
include sphere degrees in
theorem rim (d : G.Dart) (arity : G.degree d.fst = 6)
    (tip : G.degree d.snd = 6) (simple : ¬ Split G d.fst) :
    OriginalMatchedWheelColouring.HasMatchedSix rotation ∨
    (∀ i : Index 1, i ≠ 0 → G.degree (neighbor rotation d i) = 5) := by
  let r : Index 1 → V := neighbor rotation d
  have inj := neighbor_injective rotation d sphere.cyclic arity (by decide)
  have link := rim_adj_iff rotation d
    (EulerianDartGeometry.triangular _ (EulerianSphere.ofSimple _ sphere))
    sphere.cyclic arity (by decide)
    (fun _ _ _ => NativeFaceCorners.triangle_facial rotation sphere degrees)
  have near (i j : Index 1) (si : G.degree (r i) = 6) (sj : G.degree (r j) = 6)
      (ne : i ≠ j) : j = WheelNeighborhood.next (by decide) i ∨
        i = WheelNeighborhood.next (by decide) j :=
    (link i j).mp (by
      by_contra gap
      exact simple ⟨_,_,adjacent rotation d i,adjacent rotation d j,
        si,sj,fun eq => ne (inj eq),gap⟩)
  have zero : G.degree (r 0) = 6 := tip
  have mid (i : Index 1) (h : i ≠ 0) (a : i ≠ 1) (b : i ≠ 5) : G.degree (r i) = 5 := by
    apply (degrees _).resolve_right
    intro six
    have := near i 0 six zero h
    fin_cases i <;> contradiction
  have m2 := mid 2 (by decide) (by decide) (by decide)
  have m3 := mid 3 (by decide) (by decide) (by decide)
  have m4 := mid 4 (by decide) (by decide) (by decide)
  rcases degrees (r 1) with a | a
  · rcases degrees (r 5) with b | b
    · right
      intro i ne
      fin_cases i <;> first | contradiction | exact a | exact m2 | exact m3 | exact m4 | exact b
    · left
      refine ⟨d,arity,{1,3},by decide,?_⟩
      intro i
      fin_cases i <;> first | exact zero | exact a | exact m2 | exact m3 | exact m4 | exact b
  · have b := (degrees (r 5)).resolve_right fun s =>
      (show ¬ ((5 : Index 1) = WheelNeighborhood.next (by decide) 1 ∨
        (1 : Index 1) = WheelNeighborhood.next (by decide) 5) by decide) (near 1 5 a s (by decide))
    left
    refine ⟨d,arity,{2,4},by decide,?_⟩
    intro i
    fin_cases i <;> first | exact zero | exact a | exact m2 | exact m3 | exact m4 | exact b

include sphere degrees in
theorem reduce (x : V) (six : G.degree x = 6) (simple : ¬ Split G x)
    (smaller : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem) : G.Colorable 4 := by
  by_cases matchable : OriginalMatchedWheelColouring.HasMatchedSix rotation
  · exact OriginalMatchedWheelColouring.colourable rotation sphere degrees matchable smaller
  obtain ⟨y,e,tip⟩ := six_next_six rotation degrees matchable x six
  let d : G.Dart := ⟨(x,y),e⟩
  have profile := (rim rotation sphere degrees d six tip simple).resolve_left matchable
  exact SingleSixAdjacentFanContinuation.colourable (m := 0) rotation d sphere.cyclic six
    (EulerianDartGeometry.triangular _ (EulerianSphere.ofSimple _ sphere))
    profile tip sphere (fun v => by rcases degrees v with f|s <;> omega)
    (fun v _ => degrees v) (by decide) rotation.toRotationSystem le_rfl smaller

include sphere degrees cl in
theorem small_cluster (small : S.card ≤ 4)
    (smaller : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem) : G.Colorable 4 := by
  by_cases h : Stuck G S
  · have := five_le rotation sphere degrees cl h
    omega
  unfold Stuck at h
  push Not at h
  obtain ⟨x,hx,simple⟩ := h
  exact reduce rotation sphere degrees x (cl.six x hx) simple smaller

end
end FourColor.ContactSelection
