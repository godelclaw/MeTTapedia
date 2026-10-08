import MettapediaFourColor.FacialStarSeparation
import MettapediaFourColor.GraphSphericalEuler
import MettapediaFourColor.GraphTriangulationEuler
import MettapediaFourColor.StripPartialColouring
import Mettapedia.GraphTheory.FourColor.KempeChainCertificate

/-!
# Geometrically supplied preparation of a five-neighbour hole

The input is an actual colouring of the deleted-vertex graph. Two added
fan edges distinguish the zero port from both middle neighbours. The spare
colour of that triangle gives four possible end forms, without a supplied
favourable boundary word. Alternating paths across the actual facial star
derive the component guards used by preparation.

Preparation is a physical history, not a completed reduction. Its endpoint
may still need further repair; the zero port now agrees with a middle
neighbour, and the artificial fan edges need not remain properly coloured.
-/

namespace FourColor.FiveHolePreparation

open SimpleGraph Color Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open StripPartialColouring
open GoertzelV24SimpleGraphFaceDualConnectedness

private theorem colour_law : ∀ a x y l : FourColor.Color,
    a ≠ x → a ≠ y → x ≠ y → a ≠ l → l ≠ x →
    l = y ∨ l = StripPartialColouring.avoid a x y := by
  intro a x y l
  cases a <;> cases x <;> cases y <;> cases l <;> decide +kernel

private theorem avoid_reverse : ∀ a x y : FourColor.Color,
    StripPartialColouring.avoid a y x = StripPartialColouring.avoid a x y := by
  decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
noncomputable section

/-- The complete actual degree-five star in cyclic order. -/
structure Star (data : Data G) where
  centre : V
  port : Fin 5 → {v : V // v ≠ centre}
  edge : ∀ i, G.Adj centre (port i)
  cover : ∀ v, G.Adj centre v → ∃ i, (port i).val = v
  turn : ∀ i, data.vertexRotation ⟨(centre,port i),edge i⟩ =
    ⟨(centre,port (i+1)),edge (i+1)⟩

namespace Star

variable {data : Data G} (s : Star data)
abbrev Deleted := G.induce {v | v ≠ s.centre}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem adjacent (tri : ExceptionalOverlap.Triangular data) (i : Fin 5) :
    s.Deleted.Adj (s.port i) (s.port (i+1)) := by
  have h := ExceptionalOverlap.consecutive_adjacent data tri
    (⟨(s.centre,s.port i),s.edge i⟩ : G.Dart)
  rw [s.turn i] at h
  exact h

theorem side (i : Fin 5) :
    data.toRotationSystem.phi ⟨(s.port i,s.centre),(s.edge i).symm⟩ =
      ⟨(s.centre,s.port (i+1)),s.edge (i+1)⟩ := s.turn i

theorem back (tri : ExceptionalOverlap.Triangular data) (i : Fin 5) :
    data.toRotationSystem.phi
      ⟨(s.port (i+1),s.port i),(s.adjacent tri i).symm⟩ =
      ⟨(s.port i,s.centre),(s.edge i).symm⟩ := by
  let d : G.Dart := ⟨(s.port i,s.centre),(s.edge i).symm⟩
  have three : data.toRotationSystem.phi (data.toRotationSystem.phi
      (data.toRotationSystem.phi d)) = d := tri d
  have second : data.toRotationSystem.phi (data.toRotationSystem.phi d) =
      ⟨(s.port (i+1),s.port i),(s.adjacent tri i).symm⟩ := by
    apply Dart.ext
    apply Prod.ext
    · change (data.vertexRotation (data.toRotationSystem.phi d).symm).fst = _
      rw [data.vertexRotation_fst,s.side i]
      rfl
    · have h := congrArg (fun e : G.Dart => e.fst) three
      change (data.vertexRotation (data.toRotationSystem.phi
        (data.toRotationSystem.phi d)).symm).fst = (s.port i).val at h
      rw [data.vertexRotation_fst] at h
      exact h
  rw [second] at three
  exact three

def Closes (C : s.Deleted.Coloring Color) : Prop :=
  ∃ whole : G.Coloring Color, ∀ v : {v : V // v ≠ s.centre}, whole v = C v

def Prepared (C : s.Deleted.Coloring Color) : Prop :=
  C (s.port 0) = C (s.port 2) ∨ C (s.port 0) = C (s.port 3)

omit [Fintype V] [DecidableRel G.Adj] in
/-- A missing neighbour colour reconstructs the original graph while
preserving every other actual vertex, including the retained strip. -/
theorem restore (C : s.Deleted.Coloring Color) (c : Color)
    (free : ∀ i, c ≠ C (s.port i)) : s.Closes C := by
  let whole : G.Coloring Color := .mk
    (fun v => if h : v = s.centre then c else C ⟨v,h⟩) (by
      intro u v edge
      by_cases hu : u = s.centre <;> by_cases hv : v = s.centre
      · exact (edge.ne (hu.trans hv.symm)).elim
      · subst u
        obtain ⟨i,hi⟩ := s.cover v edge
        have same : (⟨v,hv⟩ : {v : V // v ≠ s.centre}) = s.port i :=
          Subtype.ext hi.symm
        simpa only [dite_true,dite_eq_right hv,same] using
          (free i : c ≠ C (s.port i))
      · subst v
        obtain ⟨i,hi⟩ := s.cover u edge.symm
        have same : (⟨u,hu⟩ : {v : V // v ≠ s.centre}) = s.port i :=
          Subtype.ext hi.symm
        simpa only [dite_true,dite_eq_right hu,same] using (free i).symm
      · simpa only [dite_eq_right hu,dite_eq_right hv] using
          C.valid (show s.Deleted.Adj ⟨u,hu⟩ ⟨v,hv⟩ from edge))
  refine ⟨whole,fun v => ?_⟩
  exact dite_eq_right v.property

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The fan input has four end forms. The first already closes; the other
three are the two reflected repeats and the repeat of the outer tips. -/
theorem input_forms (C : s.Deleted.Coloring Color)
    (tri : ExceptionalOverlap.Triangular data)
    (fan02 : C (s.port 0) ≠ C (s.port 2))
    (fan03 : C (s.port 0) ≠ C (s.port 3)) :
    let a := C (s.port 0)
    let x := C (s.port 2)
    let y := C (s.port 3)
    let b := avoid a x y
    (C (s.port 1) = y ∨ C (s.port 1) = b) ∧
      (C (s.port 4) = x ∨ C (s.port 4) = b) := by
  have xy := C.valid (s.adjacent tri 2)
  have h01 := C.valid (s.adjacent tri 0)
  have h12 := C.valid (s.adjacent tri 1)
  have h34 := C.valid (s.adjacent tri 3)
  have h40 := C.valid (s.adjacent tri 4)
  exact ⟨colour_law _ _ _ _ fan02 fan03 xy h01 h12,
    by simpa only [avoid_reverse] using
      colour_law _ _ _ _ fan03 fan02 xy.symm h40.symm h34.symm⟩

variable (tri : ExceptionalOverlap.Triangular data)
  (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
  (planar : (SimpleGraphBridge.rotationHypermap data).Planar)

include tri cyclic connected planar in
theorem flanks_separated (i j : Fin 5)
    (different : (s.port j).val ≠ (s.port i).val)
    (p : s.Deleted.Walk (s.port j) (s.port i))
    (q : s.Deleted.Walk (s.port (i-1)) (s.port (i+1)))
    (disjoint : ∀ v ∈ q.support, v ∉ p.support) : False := by
  let forget : s.Deleted →g G := ⟨Subtype.val,fun h => h⟩
  let P := p.map forget
  let Q := q.map forget
  have outside (r t : {v : V // v ≠ s.centre})
      (w : s.Deleted.Walk r t) : s.centre ∉ (w.map forget).support := by
    rw [Walk.support_map,List.mem_map]
    rintro ⟨v,_,same⟩
    exact v.property same
  have apart : ∀ v ∈ Q.support, v ∉ P.support := by
    intro v hv hp
    change v ∈ (q.map forget).support at hv
    change v ∈ (p.map forget).support at hp
    rw [Walk.support_map] at hv hp
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp hv
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp hp
    have same : x = y := Subtype.ext (ex.trans ey.symm)
    exact disjoint x hx (same ▸ hy)
  have : Nontrivial V := ⟨⟨s.centre,s.port 0,(s.edge 0).ne⟩⟩
  exact FacialStarSeparation.no_crossing data
    (hasCyclicVertexRotations_implies_vertexRotationCyclic G data cyclic)
    (GoertzelV24NonisolatedFaceDualConnectedness.orbitFaceInteriorDual_connected_of_simpleGraph
      data connected cyclic) connected
    (GraphSphericalEuler.balance data cyclic connected
      (GraphTriangulationEuler.covered connected) planar)
    (s.edge j).symm (s.edge i) (s.edge (i-1)).symm
    (s.adjacent tri i).symm different
    (by simpa only [sub_add_cancel] using s.side (i-1)) (s.back tri i)
    P (outside _ _ p) Q (outside _ _ q) apart

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem component_walk (C : s.Deleted.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    {u v} (hu : u ∈ C.kempeComponentSet a b K)
    (hv : v ∈ C.kempeComponentSet a b K) :
    ∃ w : s.Deleted.Walk u v, ∀ z ∈ w.support, C z = a ∨ C z = b := by
  obtain ⟨hua,huK⟩ := hu
  obtain ⟨hva,hvK⟩ := hv
  obtain ⟨w⟩ := ConnectedComponent.exact (huK.trans hvK.symm)
  let forget : C.bicoloredSubgraph a b →g s.Deleted := ⟨Subtype.val,fun h => h⟩
  refine ⟨w.map forget,?_⟩
  intro z hz
  rw [Walk.support_map] at hz
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
  exact v.property

include tri cyclic connected planar in
/-- A locked pair forces the complementary separation in the same actual
colouring. The guarding connection is never a supplied marginal choice. -/
theorem component_flanks (C : s.Deleted.Coloring Color) (i j : Fin 5)
    (a b c d : Color)
    (apart : ∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False)
    (different : C (s.port j) ≠ C (s.port i))
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (mj : s.port j ∈ C.kempeComponentSet a b K)
    (mi : s.port i ∈ C.kempeComponentSet a b K)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent)
    (left : s.port (i-1) ∈ C.kempeComponentSet c d L) :
    s.port (i+1) ∉ C.kempeComponentSet c d L := by
  intro right
  obtain ⟨p,hp⟩ := component_walk s C a b K mj mi
  obtain ⟨q,hq⟩ := component_walk s C c d L left right
  apply s.flanks_separated tri cyclic connected planar i j
    (fun eq => different (congrArg C (Subtype.ext eq))) p q
  intro v hv hp'
  exact apart (C v) (hp v hp') (hq v hv)

def Distinct (a b x y : Color) : Prop :=
  a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y

private theorem distinct_separates {a b x y : Color} (distinct : Distinct a b x y) :
    (∀ e, (e = b ∨ e = y) → (e = a ∨ e = x) → False) ∧
    (∀ e, (e = b ∨ e = x) → (e = a ∨ e = y) → False) ∧
    (∀ e, (e = a ∨ e = x) → (e = b ∨ e = y) → False) := by
  rcases distinct with ⟨ab,ax,ay,bx,b_y,xy⟩
  constructor
  · intro e hb ha
    rcases hb with rfl | rfl <;> rcases ha with ha | ha
    · exact ab ha.symm
    · exact bx ha
    · exact ay ha.symm
    · exact xy ha.symm
  constructor
  · intro e hb ha
    rcases hb with rfl | rfl <;> rcases ha with ha | ha
    · exact ab ha.symm
    · exact b_y ha
    · exact ax ha.symm
    · exact xy ha
  · intro e hb ha
    rcases hb with rfl | rfl <;> rcases ha with ha | ha
    · exact ab ha
    · exact ay ha
    · exact bx ha.symm
    · exact xy ha

attribute [local instance] Classical.propDecidable

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem word_swap (C : s.Deleted.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (word : Fin 5 → Color) (initial : ∀ i, C (s.port i) = word i) (i : Fin 5) :
    C.swapOnKempeComponent a b K (s.port i) =
      if s.port i ∈ C.kempeComponentSet a b K then Equiv.swap a b (word i) else word i := by
  by_cases mem : s.port i ∈ C.kempeComponentSet a b K
  · rw [C.swapOnKempeComponent_apply_of_mem mem,initial i,ite_eq_left mem]
  · rw [C.swapOnKempeComponent_apply_of_not_mem mem,initial i,ite_eq_right mem]

include tri cyclic connected planar in
/-- A failed closing forces the preparation guard in the left repeat case. -/
theorem left (C : s.Deleted.Coloring Color) (a b x y : Color)
    (distinct : Distinct a b x y) (initial : ∀ i, C (s.port i) = ![a,b,x,y,x] i) :
    ∃ D : s.Deleted.Coloring Color, ∃ h : History C D,
      h.length = 1 ∧ (s.Closes D ∨ s.Prepared D) := by
  let K : (C.bicoloredSubgraph b y).ConnectedComponent :=
    (C.bicoloredSubgraph b y).connectedComponentMk ⟨s.port 3,Or.inr (initial 3)⟩
  have m3 : s.port 3 ∈ C.kempeComponentSet b y K := ⟨Or.inr (initial 3),rfl⟩
  rcases distinct with ⟨ab,ax,ay,bx,b_y,xy⟩
  by_cases m1 : s.port 1 ∈ C.kempeComponentSet b y K
  · let L : (C.bicoloredSubgraph a x).ConnectedComponent :=
      (C.bicoloredSubgraph a x).connectedComponentMk ⟨s.port 0,Or.inl (initial 0)⟩
    have m0 : s.port 0 ∈ C.kempeComponentSet a x L := ⟨Or.inl (initial 0),rfl⟩
    have m4 : s.port 4 ∈ C.kempeComponentSet a x L :=
      C.mem_kempeComponentSet_of_adj m0 (s.adjacent tri 4).symm (Or.inr (initial 4))
    have n2 : s.port 2 ∉ C.kempeComponentSet a x L := by
      intro m2
      have sep := s.component_flanks tri cyclic connected planar C 3 1 b y a x
        (distinct_separates ⟨ab,ax,ay,bx,b_y,xy⟩).1
        (by simpa [initial] using b_y) K m1 m3 L m2
      exact sep m4
    let D := C.swapOnKempeComponent a x L
    have word : ∀ i, D (s.port i) = ![x,b,x,y,a] i := by
      intro i
      change C.swapOnKempeComponent a x L (s.port i) = _
      rw [word_swap s C a x L _ initial]
      fin_cases i <;> (simp_all [Equiv.swap_apply_def]; all_goals grind)
    refine ⟨D,.cons (.switch C a x L) (.refl _),rfl,Or.inr (Or.inl ?_)⟩
    exact (word 0).trans (word 2).symm
  · let D := C.swapOnKempeComponent b y K
    have word : ∀ i, D (s.port i) = ![a,b,x,b,x] i := by
      intro i
      change C.swapOnKempeComponent b y K (s.port i) = _
      rw [word_swap s C b y K _ initial]
      fin_cases i <;> (simp_all [Equiv.swap_apply_def]; all_goals grind)
    refine ⟨D,.cons (.switch C b y K) (.refl _),rfl,Or.inl (s.restore D y ?_)⟩
    intro i
    rw [word]
    fin_cases i <;> dsimp <;> grind

include tri cyclic connected planar in
/-- Reflection uses the same facial separation law and actual shared witness. -/
theorem right (C : s.Deleted.Coloring Color) (a b x y : Color)
    (distinct : Distinct a b x y) (initial : ∀ i, C (s.port i) = ![a,y,x,y,b] i) :
    ∃ D : s.Deleted.Coloring Color, ∃ h : History C D,
      h.length = 1 ∧ (s.Closes D ∨ s.Prepared D) := by
  let K : (C.bicoloredSubgraph b x).ConnectedComponent :=
    (C.bicoloredSubgraph b x).connectedComponentMk ⟨s.port 2,Or.inr (initial 2)⟩
  have m2 : s.port 2 ∈ C.kempeComponentSet b x K := ⟨Or.inr (initial 2),rfl⟩
  rcases distinct with ⟨ab,ax,ay,bx,b_y,xy⟩
  by_cases m4 : s.port 4 ∈ C.kempeComponentSet b x K
  · let L : (C.bicoloredSubgraph a y).ConnectedComponent :=
      (C.bicoloredSubgraph a y).connectedComponentMk ⟨s.port 0,Or.inl (initial 0)⟩
    have m0 : s.port 0 ∈ C.kempeComponentSet a y L := ⟨Or.inl (initial 0),rfl⟩
    have m1 : s.port 1 ∈ C.kempeComponentSet a y L :=
      C.mem_kempeComponentSet_of_adj m0 (s.adjacent tri 0) (Or.inr (initial 1))
    have n3 : s.port 3 ∉ C.kempeComponentSet a y L :=
      s.component_flanks tri cyclic connected planar C 2 4 b x a y
        (distinct_separates ⟨ab,ax,ay,bx,b_y,xy⟩).2.1
        (by simpa [initial] using bx) K m4 m2 L m1
    let D := C.swapOnKempeComponent a y L
    have word : ∀ i, D (s.port i) = ![y,a,x,y,b] i := by
      intro i
      change C.swapOnKempeComponent a y L (s.port i) = _
      rw [word_swap s C a y L _ initial]
      fin_cases i <;> (simp_all [Equiv.swap_apply_def]; all_goals grind)
    refine ⟨D,.cons (.switch C a y L) (.refl _),rfl,Or.inr (Or.inr ?_)⟩
    exact (word 0).trans (word 3).symm
  · let D := C.swapOnKempeComponent b x K
    have word : ∀ i, D (s.port i) = ![a,y,b,y,b] i := by
      intro i
      change C.swapOnKempeComponent b x K (s.port i) = _
      rw [word_swap s C b x K _ initial]
      fin_cases i <;> (simp_all [Equiv.swap_apply_def]; all_goals grind)
    refine ⟨D,.cons (.switch C b x K) (.refl _),rfl,Or.inl (s.restore D x ?_)⟩
    intro i
    rw [word]
    fin_cases i <;> dsimp <;> grind
include tri cyclic connected planar in

/-- The outer-tip repeat either closes or converts to the reflected repeat.
The next component is read in the new colouring. -/
theorem outer (C : s.Deleted.Coloring Color) (a b x y : Color)
    (distinct : Distinct a b x y) (initial : ∀ i, C (s.port i) = ![a,b,x,y,b] i) :
    ∃ D : s.Deleted.Coloring Color, ∃ h : History C D,
      h.length ≤ 2 ∧ (s.Closes D ∨ s.Prepared D) := by
  let K : (C.bicoloredSubgraph a x).ConnectedComponent :=
    (C.bicoloredSubgraph a x).connectedComponentMk ⟨s.port 0,Or.inl (initial 0)⟩
  have m0 : s.port 0 ∈ C.kempeComponentSet a x K := ⟨Or.inl (initial 0),rfl⟩
  rcases distinct with ⟨ab,ax,ay,bx,b_y,xy⟩
  by_cases m2 : s.port 2 ∈ C.kempeComponentSet a x K
  · let L : (C.bicoloredSubgraph b y).ConnectedComponent :=
      (C.bicoloredSubgraph b y).connectedComponentMk ⟨s.port 1,Or.inl (initial 1)⟩
    have m1 : s.port 1 ∈ C.kempeComponentSet b y L := ⟨Or.inl (initial 1),rfl⟩
    have n3 : s.port 3 ∉ C.kempeComponentSet b y L :=
      s.component_flanks tri cyclic connected planar C 2 0 a x b y
        (distinct_separates ⟨ab,ax,ay,bx,b_y,xy⟩).2.2
        (by simpa [initial] using ax) K m0 m2 L m1
    have n4 : s.port 4 ∉ C.kempeComponentSet b y L := fun mem =>
      n3 (C.mem_kempeComponentSet_of_adj mem (s.adjacent tri 3).symm
        (Or.inr (initial 3)))
    let M := C.swapOnKempeComponent b y L
    have word : ∀ i, M (s.port i) = ![a,y,x,y,b] i := by
      intro i
      change C.swapOnKempeComponent b y L (s.port i) = _
      rw [word_swap s C b y L _ initial]
      fin_cases i <;> (simp_all [Equiv.swap_apply_def]; all_goals grind)
    obtain ⟨D,h,length,result⟩ := s.right tri cyclic connected planar M a b x y
      ⟨ab,ax,ay,bx,b_y,xy⟩ word
    refine ⟨D,.cons (.switch C b y L) h,?_,result⟩
    change h.length + 1 ≤ 2
    omega
  · let D := C.swapOnKempeComponent a x K
    have word : ∀ i, D (s.port i) = ![x,b,x,y,b] i := by
      intro i
      change C.swapOnKempeComponent a x K (s.port i) = _
      rw [word_swap s C a x K _ initial]
      fin_cases i <;> (simp_all [Equiv.swap_apply_def]; all_goals grind)
    refine ⟨D,.cons (.switch C a x K) (.refl _),by change (1 : ℕ) ≤ 2; omega,
      Or.inl (s.restore D a ?_)⟩
    intro i
    rw [word]
    fin_cases i <;> dsimp <;> grind

include tri cyclic connected planar in
/-- Any proper fan input supplies successful closing or the prepared end.
All guards are derived from the same colouring and actual facial geometry. -/
theorem prepare (C : s.Deleted.Coloring Color)
    (fan02 : C (s.port 0) ≠ C (s.port 2))
    (fan03 : C (s.port 0) ≠ C (s.port 3)) :
    ∃ D : s.Deleted.Coloring Color, ∃ h : History C D,
      h.length ≤ 2 ∧ (s.Closes D ∨ s.Prepared D) := by
  let a := C (s.port 0)
  let x := C (s.port 2)
  let y := C (s.port 3)
  let b := avoid a x y
  have spare : b ≠ a ∧ b ≠ x ∧ b ≠ y := avoid_spec a x y
  have distinct : Distinct a b x y :=
    ⟨spare.1.symm,fan02,fan03,spare.2.1,spare.2.2,C.valid (s.adjacent tri 2)⟩
  obtain ⟨left,right⟩ := s.input_forms C tri fan02 fan03
  rcases left with left | left <;> rcases right with right | right
  · refine ⟨C,.refl _,by change (0 : ℕ) ≤ 2; omega,Or.inl (s.restore C b ?_)⟩
    intro i
    fin_cases i
    · exact spare.1
    · exact fun eq => spare.2.2 (eq.trans left)
    · exact spare.2.1
    · exact spare.2.2
    · exact fun eq => spare.2.1 (eq.trans right)
  · obtain ⟨D,h,length,result⟩ := s.right tri cyclic connected planar C a b x y distinct
      (by intro i; fin_cases i <;> first | rfl | exact left | exact right)
    exact ⟨D,h,by omega,result⟩
  · obtain ⟨D,h,length,result⟩ := s.left tri cyclic connected planar C a b x y distinct
      (by intro i; fin_cases i <;> first | rfl | exact left | exact right)
    exact ⟨D,h,by omega,result⟩
  · exact s.outer tri cyclic connected planar C a b x y distinct
      (by intro i; fin_cases i <;> first | rfl | exact left | exact right)

include tri cyclic connected planar in
/-- An induction colouring supplies the fan constraints from actual added
edges. No colour word or component membership is a premise. -/
theorem induction_input {W : Type*} (H : SimpleGraph W) (read : s.Deleted →g H)
    (fan02 : H.Adj (read (s.port 0)) (read (s.port 2)))
    (fan03 : H.Adj (read (s.port 0)) (read (s.port 3))) (C : H.Coloring Color) :
    ∃ D : s.Deleted.Coloring Color, ∃ h : History (C.comp read) D,
      h.length ≤ 2 ∧ (s.Closes D ∨ s.Prepared D) :=
  s.prepare tri cyclic connected planar (C.comp read) (C.valid fan02) (C.valid fan03)

end Star
end
end FourColor.FiveHolePreparation
