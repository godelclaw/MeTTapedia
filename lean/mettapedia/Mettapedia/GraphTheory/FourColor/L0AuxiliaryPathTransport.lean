import Mettapedia.GraphTheory.FourColor.L0AuxiliaryNoncrossing

/-! # Actual path transport for the retained L₀ auxiliary

Each original exterior component is observed by its current physical
boundary mate. The three added vertices are retained literally. The finite
network is connected to the full auxiliary by actual component paths.
-/

namespace Mettapedia.GraphTheory.FourColor.L0AuxiliaryPathTransport

open Color FullereneL0ColourContract L0PentagonTrapExtraction L0JunctionPlacement
open L0AuxiliaryNoncrossing
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory PortTangleKempeRestriction
open scoped Matrix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

private theorem active_iff (pair : TaitColorPair) (x : Color) :
    pairActiveColor pair x ↔ x = pair.colors.1 ∨ x = pair.colors.2 := by
  simp [pairActiveColor,Color.twoColor]

def activeBit (pair : TaitColorPair) (x : Color) : Bool :=
  decide (x = pair.colors.1 ∨ x = pair.colors.2)

private theorem activeBit_iff (pair : TaitColorPair) (x : Color) :
    activeBit pair x = true ↔ pairActiveColor pair x := by
  simp [activeBit,active_iff]

private def TwoActive (a b c : Bool) : Prop :=
  a.toNat + b.toNat + c.toNat = 2

private theorem goodBits_iff : ∀ bits : Fin 7 → Bool,
    GoodBits bits ↔ TwoActive (bits 0) (bits 1) (bits 2) ∧
      TwoActive (bits 2) (bits 3) (bits 4) ∧ TwoActive (bits 4) (bits 5) (bits 6) := by
  unfold TwoActive
  decide +kernel

private theorem proper_active_two : ∀ (pair : TaitColorPair) (a b c : Color),
    ProperColorTriple a b c → TwoActive (activeBit pair a) (activeBit pair b) (activeBit pair c) := by
  unfold ProperColorTriple TwoActive
  decide +kernel

abbrev PathD := (Fin 2 × Bool) ⊕ (Fin 3 ⊕ Fin 2)
abbrev AuxiliaryI (I : Type) := (I ⊕ (Fin 2 × Bool)) ⊕ (Fin 3 ⊕ Fin 3)
abbrev AuxiliaryD (I : Type) := AuxiliaryI I ⊕ (Fin 3 ⊕ Fin 2)

def pathNode : PathD → Node
  | .inl (e,_) => ![8,9] e
  | .inr (.inl p) => exteriorNode (![1,2,3] p)
  | .inr (.inr p) => ![7,6] p

/-- One literal auxiliary dart representing each finite network node. -/
def nodeDart (I : Type) : Node → AuxiliaryD I :=
  ![oldDart (.inr 0),oldDart (.inr 1),oldDart (.inr 2),oldDart (.inr 3),
    oldDart (.inr 4),oldDart (.inr 5),.inr (.inr 1),.inr (.inr 0),
    .inl (.inl (.inr (0,false))),.inl (.inl (.inr (1,false)))]

private theorem nodeDart_exterior (I : Type) : ∀ p : Fin 6,
    nodeDart I (exteriorNode p) = oldDart (.inr p) := by
  intro p
  fin_cases p <;> rfl

private theorem nodeDart_displayed (I : Type) : ∀ p : Fin 5,
    nodeDart I (displayed p) = .inr (pentagonPorts p) := by
  intro p
  fin_cases p <;> rfl

def pathFieldBits (p : Coloring retainedPath) (pair : TaitColorPair) : Fin 7 → Bool :=
  fun i => activeBit pair (p.color
    (![.inr (.inr 1),.inr (.inl 0),.inl (0,false),.inr (.inl 1),
      .inl (1,false),.inr (.inl 2),.inr (.inr 0)] i))

private theorem path_rebuilt (p : Coloring retainedPath) :
    pathField (fun i => word p (.inl i)) (fun i => p.color (.inl (i,false)))
      (fun i => word p (.inr i)) = p := by
  apply Coloring.ext'
  funext d
  rcases d with ⟨e,side⟩ | (j | j)
  · cases side
    · rfl
    · exact (p.invariant (e,false)).symm
  · rfl
  · rfl

theorem pathFieldBits_good (p : Coloring retainedPath) (proper : IsProper p) (pair : TaitColorPair) :
    GoodBits (pathFieldBits p pair) := by
  have rebuilt := pathField_proper_iff (fun i => word p (.inl i))
    (fun i => p.color (.inl (i,false))) (fun i => word p (.inr i))
  rw [path_rebuilt] at rebuilt
  obtain ⟨first,middle,last⟩ := rebuilt.mp proper
  rw [goodBits_iff]
  exact ⟨proper_active_two pair _ _ _ first,proper_active_two pair _ _ _ middle,
    proper_active_two pair _ _ _ last⟩

private theorem path_active (p : Coloring retainedPath) (pair : TaitColorPair) (d : PathD) :
    pathActive (pathFieldBits p pair) (pathNode d) = true ↔ pairActiveDart p pair d := by
  rcases d with ⟨e,side⟩ | (j | j)
  · cases side
    · fin_cases e <;> exact activeBit_iff _ _
    · have colour := p.invariant (e,false)
      change p.color (.inl (e,true)) = p.color (.inl (e,false)) at colour
      unfold pairActiveDart
      rw [colour]
      fin_cases e <;> exact activeBit_iff _ _
  · fin_cases j <;> exact activeBit_iff _ _
  · fin_cases j <;> exact activeBit_iff _ _

private theorem path_vertex_geometry : ∀ a b : PathD,
    retainedPath.vert a = retainedPath.vert b → pathNode a = pathNode b ∨
      ∃ v : Fin 3, pathNode a ∈ star v ∧ pathNode b ∈ star v := by
  decide +kernel

private theorem star_realized : ∀ (v : Fin 3) (n : Node), n ∈ star v →
    ∃ d : PathD, retainedPath.vert d = v ∧ pathNode d = n := by decide +kernel

private def SameChord (a b x y : Fin 5) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

private theorem crossing_cases : ∀ a b d e : Fin 5,
    Compositional.CyclicBoundaryMatching.ChordsCross a b d e →
      ∃ i : Fin 5,
        (SameChord a b (crossing i).1.1 (crossing i).1.2 ∧
          SameChord d e (crossing i).2.1 (crossing i).2.2) ∨
        (SameChord a b (crossing i).2.1 (crossing i).2.2 ∧
          SameChord d e (crossing i).1.1 (crossing i).1.2) := by
  unfold Compositional.CyclicBoundaryMatching.ChordsCross SameChord
  decide +kernel

private theorem crossing_distinct : ∀ a b d e : Fin 5,
    Compositional.CyclicBoundaryMatching.ChordsCross a b d e → a ≠ b ∧ d ≠ e := by
  unfold Compositional.CyclicBoundaryMatching.ChordsCross
  decide +kernel

private theorem orient_chord {R : Fin 5 → Fin 5 → Prop}
    (symmetric : ∀ a b, R a b → R b a) {a b x y : Fin 5}
    (chord : SameChord a b x y) (related : R a b) : R x y := by
  rcases chord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact related
  · exact symmetric _ _ related

section Actual
variable {V I : Type} (E : PortTangle V I (Fin 6))
  [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (cubic : IsCubic E) (c : Coloring (auxiliary E)) (proper : IsProper c) (pair : TaitColorPair)

def field : Coloring E := exteriorView E c

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
include proper in
theorem field_proper : IsProper (field E c) :=
  proper_unindex E secondPorts _ (isProper_restrict₁ (reindexed E secondPorts) retainedPath proper)

noncomputable def mate : Fin 6 → Fin 6 := physicalMate E cubic (field E c) (field_proper E c proper) pair

def bits : Fin 7 → Bool := pathFieldBits (restrict₂ (reindexed E secondPorts) retainedPath c) pair

noncomputable abbrev Net := network (mate E cubic c proper pair) (bits E c pair)

private theorem connected_eq_or_active {A B P : Type} (T : PortTangle A B P)
    (d : Coloring T) (pair : TaitColorPair) {first last : B ⊕ P}
    (path : KempeConnected T d pair first last) : first = last ∨ pairActiveDart d pair first := by
  induction path with
  | rel _ _ step => exact Or.inr step.1
  | refl => exact Or.inl rfl
  | symm a b path ih =>
      rcases ih with same | active
      · exact Or.inl same.symm
      · exact Or.inr (pairActiveDart_of_kempeConnected T d pair active path)
  | trans a b z _ _ ih₁ ih₂ =>
      rcases ih₁ with same | active
      · exact same.symm ▸ ih₂
      · exact Or.inr active

private theorem ports_connected (p q : Fin 6)
    (path : KempeConnected E (field E c) pair (.inr p) (.inr q)) :
    q = p ∨ mate E cubic c proper pair p = q := by
  rcases connected_eq_or_active E (field E c) pair path with same | active
  · exact Or.inl (Sum.inr_injective same).symm
  · by_cases same : q = p
    · exact Or.inl same
    · exact Or.inr ((physicalMate_eq_iff_of_active E cubic (field E c)
        (field_proper E c proper) pair p q active).mpr
        ⟨same,pairActiveDart_of_kempeConnected E (field E c) pair active path,path⟩)

private theorem outside_arc (p q : Fin 6) (arc : mate E cubic c proper pair p = q) :
    (Net E cubic c proper pair).Reachable (exteriorNode p) (exteriorNode q) := by
  by_cases same : exteriorNode p = exteriorNode q
  · rw [same]
  · exact SimpleGraph.Adj.reachable ⟨same,Or.inl ⟨p,Or.inl ⟨rfl,congrArg exteriorNode arc.symm⟩⟩⟩

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
private theorem old_vertex (d : I ⊕ Fin 6) :
    (auxiliary E).vert (oldDart d) = .inl (E.vert d) := by
  cases d with
  | inl i => rfl
  | inr p => fin_cases p <;> rfl

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
/-- Every exterior component path lifts through the literal inclusion. -/
theorem old_path_lifts {first last : I ⊕ Fin 6}
    (path : KempeConnected E (field E c) pair first last) :
    KempeConnected (auxiliary E) c pair (oldDart first) (oldDart last) := by
  induction path with
  | rel a b step =>
      rcases step with ⟨ha,hb,vertex | ⟨i,rfl,rfl⟩⟩
      · refine Relation.EqvGen.rel _ _ ⟨ha,hb,Or.inl ?_⟩
        rw [old_vertex,old_vertex,vertex]
      · exact Relation.EqvGen.rel _ _ ⟨ha,hb,Or.inr ⟨.inl (.inl i),rfl,rfl⟩⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
private theorem actual_edge (i : AuxiliaryI I) (active : pairActiveDart c pair (.inl i)) :
    KempeConnected (auxiliary E) c pair (.inl i) (.inl ((auxiliary E).alpha i)) :=
  Relation.EqvGen.rel _ _ ⟨active,(pairActiveDart_alpha_iff (auxiliary E) c pair i).mpr active,
    Or.inr ⟨i,rfl,rfl⟩⟩

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
private theorem path_node_colour (d : PathD) :
    c.color (nodeDart I (pathNode d)) = c.color (emb₂ (I := I) (X := Fin 3) d) := by
  rcases d with ⟨e,side⟩ | (j | j)
  · cases side
    · fin_cases e <;> rfl
    · fin_cases e <;> exact (c.invariant (.inl (.inr (_,false)))).symm
  · fin_cases j <;> exact (c.invariant (.inr (.inl _))).symm
  · fin_cases j <;> rfl

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
private theorem path_node_wire (d : PathD)
    (active : pairActiveDart c pair (emb₂ (I := I) (X := Fin 3) d)) :
    KempeConnected (auxiliary E) c pair (nodeDart I (pathNode d)) (emb₂ (I := I) (X := Fin 3) d) := by
  have nodeActive : pairActiveDart c pair (nodeDart I (pathNode d)) := by
    unfold pairActiveDart
    rw [path_node_colour]
    exact active
  rcases d with ⟨e,side⟩ | (j | j)
  · cases side
    · fin_cases e <;> exact Relation.EqvGen.refl _
    · fin_cases e <;> exact actual_edge E c pair (.inl (.inr (_,false))) nodeActive
  · fin_cases j <;> exact actual_edge E c pair (.inr (.inl _)) nodeActive
  · fin_cases j <;> exact Relation.EqvGen.refl _

/-- Every network edge is realized by an actual auxiliary component path. -/
theorem network_edge_lifts {x y : Node} (edge : (Net E cubic c proper pair).Adj x y) :
    KempeConnected (auxiliary E) c pair (nodeDart I x) (nodeDart I y) := by
  rcases edge with ⟨different,⟨p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨ax,ay,v,hx,hy⟩⟩
  · rw [nodeDart_exterior,nodeDart_exterior]
    have ne : mate E cubic c proper pair p ≠ p := by
      intro eq
      exact different (congrArg exteriorNode eq.symm)
    have active : pairActiveDart (field E c) pair (.inr p) := by
      by_contra inactive
      exact ne (physicalMate_eq_self_of_inactive E cubic _ _ pair p inactive)
    exact old_path_lifts E c pair
      (((physicalMate_eq_iff_of_active E cubic (field E c) (field_proper E c proper)
        pair p _ active).mp rfl).2.2)
  · rw [nodeDart_exterior,nodeDart_exterior]
    have ne : mate E cubic c proper pair p ≠ p := by
      intro eq
      exact different (congrArg exteriorNode eq)
    have active : pairActiveDart (field E c) pair (.inr p) := by
      by_contra inactive
      exact ne (physicalMate_eq_self_of_inactive E cubic _ _ pair p inactive)
    exact Relation.EqvGen.symm _ _ (old_path_lifts E c pair
      (((physicalMate_eq_iff_of_active E cubic (field E c) (field_proper E c proper)
        pair p _ active).mp rfl).2.2))
  · obtain ⟨a,va,ra⟩ := star_realized v x hx
    obtain ⟨b,vb,rb⟩ := star_realized v y hy
    rw [←ra] at ax ⊢
    rw [←rb] at ay ⊢
    have aa : pairActiveDart c pair (emb₂ (I := I) (X := Fin 3) a) := (path_active _ pair a).mp ax
    have ab : pairActiveDart c pair (emb₂ (I := I) (X := Fin 3) b) := (path_active _ pair b).mp ay
    have vertex : (auxiliary E).vert (emb₂ (I := I) (X := Fin 3) a) =
        (auxiliary E).vert (emb₂ (I := I) (X := Fin 3) b) := by
      change seriesVert _ _ _ = seriesVert _ _ _
      rw [vert_emb₂,vert_emb₂,va,vb]
    exact Relation.EqvGen.trans _ _ _ (path_node_wire E c pair a aa)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨aa,ab,Or.inl vertex⟩)
        (Relation.EqvGen.symm _ _ (path_node_wire E c pair b ab)))

theorem network_path_lifts {x y : Node} (path : (Net E cubic c proper pair).Reachable x y) :
    KempeConnected (auxiliary E) c pair (nodeDart I x) (nodeDart I y) := by
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => exact Relation.EqvGen.refl _
  | cons edge _ ih => exact Relation.EqvGen.trans _ _ _ (network_edge_lifts E cubic c proper pair edge) ih

def OldTrace (root : Node) (d : I ⊕ Fin 6) : Prop :=
  ∃ p : Fin 6, (Net E cubic c proper pair).Reachable root (exteriorNode p) ∧
    KempeConnected E (field E c) pair (.inr p) d

private theorem oldTrace_port (root : Node) (q : Fin 6) :
    OldTrace E cubic c proper pair root (.inr q) ↔
      (Net E cubic c proper pair).Reachable root (exteriorNode q) := by
  constructor
  · rintro ⟨p,reach,path⟩
    rcases ports_connected E cubic c proper pair p q path with rfl | arc
    · exact reach
    · exact reach.trans (outside_arc E cubic c proper pair p q arc)
  · intro reach
    exact ⟨q,reach,Relation.EqvGen.refl _⟩

def Trace (root : Node) : AuxiliaryD I → Prop
  | .inl (.inl (.inl i)) => OldTrace E cubic c proper pair root (.inl i)
  | .inl (.inl (.inr (e,_))) => (Net E cubic c proper pair).Reachable root (![8,9] e)
  | .inl (.inr (.inl j)) => (Net E cubic c proper pair).Reachable root (exteriorNode (![1,2,3] j))
  | .inl (.inr (.inr j)) => (Net E cubic c proper pair).Reachable root (exteriorNode (![1,2,3] j))
  | .inr (.inl j) => (Net E cubic c proper pair).Reachable root (exteriorNode (![0,4,5] j))
  | .inr (.inr j) => (Net E cubic c proper pair).Reachable root (![7,6] j)

private theorem trace_old (root : Node) (d : I ⊕ Fin 6) :
    Trace E cubic c proper pair root (oldDart d) ↔ OldTrace E cubic c proper pair root d := by
  cases d with
  | inl i => rfl
  | inr p => fin_cases p <;> exact (oldTrace_port E cubic c proper pair root _).symm

private theorem trace_path (root : Node) (d : PathD) :
    Trace E cubic c proper pair root (emb₂ (I := I) (X := Fin 3) d) ↔
      (Net E cubic c proper pair).Reachable root (pathNode d) := by
  rcases d with ⟨e,side⟩ | (j | j) <;> rfl

omit [Fintype I] [DecidableEq I] in
private theorem oldDart_indexed (d : I ⊕ (Fin 3 ⊕ Fin 3)) :
    oldDart (Sum.map id secondPorts d) = emb₁ (K := Fin 2 × Bool) (Z := Fin 2) d := by
  unfold oldDart
  apply congrArg (emb₁ (K := Fin 2 × Bool) (Z := Fin 2))
  cases d <;> simp

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
private theorem exists_old_of_left {d : AuxiliaryD I} {v : V}
    (vertex : (auxiliary E).vert d = .inl v) :
    ∃ a : I ⊕ Fin 6, oldDart a = d ∧ E.vert a = v := by
  obtain ⟨a,rfl⟩ := exists_emb₁_of_vert_inl (reindexed E secondPorts) retainedPath vertex
  refine ⟨Sum.map id secondPorts a,oldDart_indexed a,?_⟩
  change seriesVert (reindexed E secondPorts) retainedPath (emb₁ a) = .inl v at vertex
  exact Sum.inl_injective (β := Fin 3) (by simpa only [vert_emb₁,reindexed,Function.comp_apply] using vertex)

private theorem path_vertex_reachable {a b : PathD}
    (first : pairActiveDart c pair (emb₂ (I := I) (X := Fin 3) a))
    (second : pairActiveDart c pair (emb₂ (I := I) (X := Fin 3) b))
    (vertex : retainedPath.vert a = retainedPath.vert b) :
    (Net E cubic c proper pair).Reachable (pathNode a) (pathNode b) := by
  by_cases same : pathNode a = pathNode b
  · rw [same]
  · obtain same' | ⟨v,ha,hb⟩ := path_vertex_geometry a b vertex
    · contradiction
    · exact SimpleGraph.Adj.reachable ⟨same,Or.inr
        ⟨(path_active _ pair a).mpr first,(path_active _ pair b).mpr second,v,ha,hb⟩⟩

private theorem trace_vertex (root : Node) {a b : AuxiliaryD I}
    (first : pairActiveDart c pair a) (second : pairActiveDart c pair b)
    (vertex : (auxiliary E).vert a = (auxiliary E).vert b)
    (start : Trace E cubic c proper pair root a) : Trace E cubic c proper pair root b := by
  cases hv : (auxiliary E).vert a with
  | inl v =>
      obtain ⟨a',ra,va⟩ := exists_old_of_left E hv
      obtain ⟨b',rb,vb⟩ := exists_old_of_left E (vertex.symm.trans hv)
      rw [←ra] at first start
      rw [←rb] at second ⊢
      obtain ⟨p,reach,path⟩ := (trace_old E cubic c proper pair root a').mp start
      apply (trace_old E cubic c proper pair root b').mpr
      exact ⟨p,reach,Relation.EqvGen.trans _ _ _ path
        (Relation.EqvGen.rel _ _ ⟨first,second,Or.inl (va.trans vb.symm)⟩)⟩
  | inr v =>
      obtain ⟨a',ra⟩ := exists_emb₂_of_vert_inr (reindexed E secondPorts) retainedPath hv
      obtain ⟨b',rb⟩ := exists_emb₂_of_vert_inr (reindexed E secondPorts) retainedPath (vertex.symm.trans hv)
      rw [←ra] at first start vertex
      rw [←rb] at second vertex ⊢
      change seriesVert (reindexed E secondPorts) retainedPath (emb₂ a') =
        seriesVert (reindexed E secondPorts) retainedPath (emb₂ b') at vertex
      have pathVertex : retainedPath.vert a' = retainedPath.vert b' :=
        Sum.inr_injective (α := V) (by simpa only [vert_emb₂] using vertex)
      exact (trace_path E cubic c proper pair root b').mpr
        (((trace_path E cubic c proper pair root a').mp start).trans
          (path_vertex_reachable E cubic c proper pair first second pathVertex))

private theorem trace_alpha (root : Node) (i : AuxiliaryI I)
    (active : pairActiveDart c pair (.inl i))
    (start : Trace E cubic c proper pair root (.inl i)) :
    Trace E cubic c proper pair root (.inl ((auxiliary E).alpha i)) := by
  rcases i with ((i | ⟨e,side⟩) | (j | j))
  · obtain ⟨p,reach,path⟩ := start
    exact ⟨p,reach,Relation.EqvGen.trans _ _ _ path
      (Relation.EqvGen.rel _ _ ⟨active,(pairActiveDart_alpha_iff E (field E c) pair i).mpr active,
        Or.inr ⟨i,rfl,rfl⟩⟩)⟩
  · exact start
  · exact start
  · exact start

/-- Every actual auxiliary path has a trace in the finite joint network.
Closed exterior components are not assigned fictitious boundary endpoints. -/
theorem trace_connected (root : Node) {a b : AuxiliaryD I}
    (path : KempeConnected (auxiliary E) c pair a b) :
    Trace E cubic c proper pair root a ↔ Trace E cubic c proper pair root b := by
  induction path with
  | rel a b step =>
      rcases step with ⟨ha,hb,vertex | ⟨i,rfl,rfl⟩⟩
      · exact ⟨trace_vertex E cubic c proper pair root ha hb vertex,
          trace_vertex E cubic c proper pair root hb ha vertex.symm⟩
      · refine ⟨trace_alpha E cubic c proper pair root i ha,?_⟩
        intro start
        have h := trace_alpha E cubic c proper pair root ((auxiliary E).alpha i) hb start
        simpa only [(auxiliary E).alpha_involutive i] using h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem trace_displayed (root : Node) (p : Fin 5) :
    Trace E cubic c proper pair root (.inr (pentagonPorts p)) ↔
      (Net E cubic c proper pair).Reachable root (displayed p) := by
  fin_cases p <;> rfl

theorem boundary_path_trace (p q : Fin 5)
    (path : KempeConnected (auxiliary E) c pair (.inr (pentagonPorts p)) (.inr (pentagonPorts q))) :
    (Net E cubic c proper pair).Reachable (displayed p) (displayed q) :=
  (trace_displayed E cubic c proper pair _ q).mp
    ((trace_connected E cubic c proper pair (displayed p) path).mp
      ((trace_displayed E cubic c proper pair _ p).mpr .rfl))

/-- The observed five-port connectivity is exact in both directions. -/
theorem boundary_path_iff (p q : Fin 5) :
    KempeConnected (auxiliary E) c pair (.inr (pentagonPorts p)) (.inr (pentagonPorts q)) ↔
      (Net E cubic c proper pair).Reachable (displayed p) (displayed q) := by
  refine ⟨boundary_path_trace E cubic c proper pair p q,fun path => ?_⟩
  have lifted := network_path_lifts E cubic c proper pair path
  simpa only [nodeDart_displayed] using lifted

/-- Noncrossing of the six-port exterior is preserved by attaching the
literal retained path, with the exact new five-port order. -/
theorem boundary_connections_noncrossing
    (noncrossing : IsNoncrossingMatching (mate E cubic c proper pair))
    (a b d e : Fin 5) (cross : Compositional.CyclicBoundaryMatching.ChordsCross a b d e)
    (first : KempeConnected (auxiliary E) c pair (.inr (pentagonPorts a)) (.inr (pentagonPorts b)))
    (second : KempeConnected (auxiliary E) c pair (.inr (pentagonPorts d)) (.inr (pentagonPorts e))) : False := by
  have inv : Function.Involutive (mate E cubic c proper pair) := physicalMate_involutive _ _ _ _ _
  have good : GoodBits (bits E c pair) :=
    pathFieldBits_good _ (isProper_restrict₂ (reindexed E secondPorts) retainedPath proper) pair
  have finiteNC := network_noncrossing (mate E cubic c proper pair) inv noncrossing (bits E c pair) good
  have firstTrace := boundary_path_trace E cubic c proper pair a b first
  have secondTrace := boundary_path_trace E cubic c proper pair d e second
  have symmetric (p q : Fin 5) :
      (Net E cubic c proper pair).Reachable (displayed p) (displayed q) →
        (Net E cubic c proper pair).Reachable (displayed q) (displayed p) := fun h => h.symm
  obtain ⟨i,⟨ac,bc⟩ | ⟨ac,bc⟩⟩ := crossing_cases a b d e cross
  · exact finiteNC i ⟨orient_chord symmetric ac firstTrace,orient_chord symmetric bc secondTrace⟩
  · exact finiteNC i ⟨orient_chord symmetric bc secondTrace,orient_chord symmetric ac firstTrace⟩

end Actual

section Consumer
variable {V I : Type} (E : PortTangle V I (Fin 6))
  [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- Every proper field on the five-port auxiliary has a noncrossing actual
mate whenever the original exterior has noncrossing current mates. -/
theorem ordered_auxiliary_noncrossing (cubic : IsCubic E)
    (noncrossing₆ : ∀ (c : Coloring E) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) E cubic c hc pair))
    (c5 : Coloring (orderedAuxiliary E)) (proper5 : IsProper c5) (pair : TaitColorPair) :
    Compositional.CyclicBoundaryMatching.IsNoncrossingMatching
      (physicalMate (orderedAuxiliary E) (orderedAuxiliary_cubic E cubic) c5 proper5 pair) := by
  let c := auxiliaryView E c5
  have proper : IsProper c := proper_unindex _ _ c5 proper5
  let m := physicalMate (orderedAuxiliary E) (orderedAuxiliary_cubic E cubic) c5 proper5 pair
  intro p q cross
  obtain ⟨neP,neQ⟩ := crossing_distinct p (m p) q (m q) cross
  have active (p : Fin 5) (ne : p ≠ m p) : pairActiveDart c5 pair (.inr p) := by
    by_contra inactive
    exact ne (physicalMate_eq_self_of_inactive _ _ _ _ _ _ inactive).symm
  have paths (p : Fin 5) (ne : p ≠ m p) :
      KempeConnected (auxiliary E) c pair (.inr (pentagonPorts p)) (.inr (pentagonPorts (m p))) :=
    connected_unindex (auxiliary E) pentagonPorts c5 pair
      (((physicalMate_eq_iff_of_active _ _ _ _ pair p (m p) (active p ne)).mp rfl).2.2)
  exact boundary_connections_noncrossing E cubic c proper pair
    (noncrossing₆ (field E c) (field_proper E c proper) pair) p (m p) q (m q) cross
    (paths p neP) (paths q neQ)

/-- Permanent six-port failure supplies the original blue junction without
an independently assumed five-port noncrossing guard. All restricted
regions and the reached exterior field are the actual ones. -/
theorem trapped_L0_supplies_exterior_junction (cubic : IsCubic E)
    (initial : Coloring E) (proper : IsProper initial)
    (noncrossing₆ : ∀ (c : Coloring E) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) E cubic c hc pair))
    (trapped : ∀ last, History E initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ c : Coloring (auxiliary E), History E initial (exteriorView E c) ∧ IsProper c ∧
      pentagonWord E c = ![blue,red,purple,red,red] ∧
      ∃ dart : I ⊕ Fin 6, (exteriorView E c).color dart = blue ∧
        KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0)) (oldDart dart) ∧
        KempeConnected (auxiliary E) c .redBlue (.inr (.inr 1)) (oldDart dart) ∧
        KempeRegion E (exteriorView E c) .bluePurple
          (fun d => KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0)) (oldDart d)) ∧
        KempeRegion E (exteriorView E c) .redBlue
          (fun d => KempeConnected (auxiliary E) c .redBlue (.inr (.inr 1)) (oldDart d)) :=
  L0JunctionPlacement.trapped_L0_supplies_exterior_junction E cubic initial proper noncrossing₆
    (ordered_auxiliary_noncrossing E cubic noncrossing₆) trapped

end Consumer

end Mettapedia.GraphTheory.FourColor.L0AuxiliaryPathTransport
