import Mettapedia.GraphTheory.FourColor.HexagonExcursionExchange
import Mathlib.Data.Set.Card

/-! # Component shortening with the entire exterior retained

An arbitrary exterior graph is joined to the three alternating edges of a
hexagon. Its six terminal connections are recorded jointly. If those
connections are noncrossing and all terminals initially belong to one
component, exchanging the hexagon edges splits that actual component.

No bound on the exterior or on strand lengths is used. The matching and
its planar realization are hypotheses; this module does not assert that
every native colouring supplies a useful alternating hexagon.
-/

namespace Mettapedia.GraphTheory.FourColor.SixPortComponentExchange

open HexagonExcursionExchange

variable {V : Type*}

/-- Add three local arcs without identifying or deleting exterior vertices.
Both orientations are included, so the definition also admits arbitrary
terminal maps and pairing functions. -/
def splice (outside : SimpleGraph V) (port : Fin 6 → V)
    (mate : Fin 6 → Fin 6) : SimpleGraph V where
  Adj x y := outside.Adj x y ∨ x ≠ y ∧ ∃ i,
    (x = port i ∧ y = port (mate i)) ∨ (y = port i ∧ x = port (mate i))
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨hne,i,h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm,i,h.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with h | h
    · exact h.ne rfl
    · exact h.1 rfl⟩

instance [DecidableEq V] (outside : SimpleGraph V) [DecidableRel outside.Adj]
    (port : Fin 6 → V) (mate : Fin 6 → Fin 6) :
    DecidableRel (splice outside port mate).Adj := by
  dsimp [splice]
  infer_instance

theorem outside_le_splice (outside : SimpleGraph V) (port : Fin 6 → V)
    (mate : Fin 6 → Fin 6) : outside ≤ splice outside port mate :=
  fun _ _ h => Or.inl h

theorem local_arc_reachable (outside : SimpleGraph V) (port : Fin 6 → V)
    (mate : Fin 6 → Fin 6) (p q : Fin 6) (h : mate p = q ∨ mate q = p) :
    (splice outside port mate).Reachable (port p) (port q) := by
  by_cases same : port p = port q
  · rw [same]
  · apply SimpleGraph.Adj.reachable
    apply Or.inr
    refine ⟨same,?_⟩
    rcases h with h | h
    · exact ⟨p,Or.inl ⟨rfl,by rw [h]⟩⟩
    · exact ⟨q,Or.inr ⟨rfl,by rw [h]⟩⟩

/-- The exact joint exterior relation. It permits a strand of length zero;
no independent choices of terminal partners are substituted for this law. -/
def OutsideMatching (outside : SimpleGraph V) (port : Fin 6 → V)
    (mate : Fin 6 → Fin 6) : Prop :=
  ∀ p q, outside.Reachable (port p) (port q) ↔ q = p ∨ q = mate p

private theorem outside_to_joined {outside : SimpleGraph V} {port : Fin 6 → V}
    {mate : Fin 6 → Fin 6} (links : OutsideMatching outside port mate)
    (p q : Fin 6) (h : outside.Reachable (port p) (port q)) :
    (joined mate).Reachable p q := by
  rcases (links p q).mp h with rfl | h
  · rfl
  · by_cases same : p = q
    · rw [same]
    · exact SimpleGraph.Adj.reachable ⟨same,Or.inr (Or.inr (Or.inl h.symm))⟩

/-- Passing to the six terminals preserves exactly their connectivity in
the graph with the old local arcs. The exterior itself remains arbitrary. -/
theorem terminal_reachable_iff (outside : SimpleGraph V) (port : Fin 6 → V)
    (mate : Fin 6 → Fin 6) (links : OutsideMatching outside port mate)
    (p q : Fin 6) :
    (splice outside port before).Reachable (port p) (port q) ↔
      (joined mate).Reachable p q := by
  have localStep (i j : Fin 6) (h : before i = j ∨ before j = i) :
      (joined mate).Reachable i j := by
    by_cases same : i = j
    · rw [same]
    · exact SimpleGraph.Adj.reachable ⟨same,by tauto⟩
  constructor
  · let Mark (x : V) := ∃ i, outside.Reachable (port i) x ∧
      (joined mate).Reachable p i
    have edgeStep {x y : V} (hx : Mark x)
        (hxy : (splice outside port before).Adj x y) : Mark y := by
      obtain ⟨i,hi,hpi⟩ := hx
      rcases hxy with hxy | ⟨_,j,hxy⟩
      · exact ⟨i,hi.trans hxy.reachable,hpi⟩
      · rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨before j,.rfl,
            (hpi.trans (outside_to_joined links i j hi)).trans
              (localStep j (before j) (Or.inl rfl))⟩
        · exact ⟨j,.rfl,
            (hpi.trans (outside_to_joined links i (before j) hi)).trans
              (localStep (before j) j (Or.inr rfl))⟩
    have walkStep {x y : V} (walk : (splice outside port before).Walk x y) :
        Mark x → Mark y := by
      induction walk with
      | nil => exact id
      | cons edge _ ih => exact fun hx => ih (edgeStep hx edge)
    rintro ⟨walk⟩
    obtain ⟨i,hi,hpi⟩ := walkStep walk ⟨p,.rfl,.rfl⟩
    exact hpi.trans (outside_to_joined links i q hi)
  · rintro ⟨walk⟩
    induction walk with
    | nil => rfl
    | @cons i j k edge _ ih =>
      apply SimpleGraph.Reachable.trans ?_ ih
      rcases edge.2 with edge | edge | edge | edge
      · exact local_arc_reachable outside port before i j (Or.inl edge)
      · exact local_arc_reachable outside port before i j (Or.inr edge)
      · exact ((links i j).mpr (Or.inr edge.symm)).mono
          (outside_le_splice outside port before)
      · exact (((links j i).mpr (Or.inr edge.symm)).symm).mono
          (outside_le_splice outside port before)

/-- Old connectedness and planar joint linkage force all three new arcs
to run alongside the actual outside connections. -/
theorem matching_forced (outside : SimpleGraph V) (port : Fin 6 → V)
    (mate : Fin 6 → Fin 6) (links : OutsideMatching outside port mate)
    (planar : L0RimCoclosure.FullMatching mate)
    (oldConnected : ∀ p q,
      (splice outside port before).Reachable (port p) (port q)) : mate = after := by
  apply outside_matching_forced mate planar
  exact ⟨fun p q => (terminal_reachable_iff outside port mate links p q).mp
    (oldConnected p q)⟩

/-- Every vertex, including vertices arbitrarily far from the hexagon,
has the same component after the exchange as in the unspliced exterior. -/
theorem after_reachable_iff (outside : SimpleGraph V) (port : Fin 6 → V)
    (mate : Fin 6 → Fin 6) (links : OutsideMatching outside port mate)
    (planar : L0RimCoclosure.FullMatching mate)
    (oldConnected : ∀ p q,
      (splice outside port before).Reachable (port p) (port q)) (x y : V) :
    (splice outside port after).Reachable x y ↔ outside.Reachable x y := by
  have forced := matching_forced outside port mate links planar oldConnected
  have arc (p : Fin 6) : outside.Reachable (port p) (port (after p)) := by
    exact (links p (after p)).mpr (Or.inr (by rw [forced]))
  constructor
  · rintro ⟨walk⟩
    induction walk with
    | nil => rfl
    | @cons u v w edge _ ih =>
      apply SimpleGraph.Reachable.trans ?_ ih
      rcases edge with edge | ⟨_,i,h⟩
      · exact edge.reachable
      · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact arc i
        · exact (arc i).symm
  · intro h
    exact h.mono (outside_le_splice outside port after)

private theorem third_terminal : ∀ p : Fin 6, ∃ q : Fin 6, q ≠ p ∧ q ≠ after p := by
  decide +kernel

/-- Strict inclusion of actual vertex components. This is stronger than
splitting the six-port summary, and holds for unbounded exterior graphs. -/
theorem component_strictly_shrinks (outside : SimpleGraph V) (port : Fin 6 → V)
    (mate : Fin 6 → Fin 6) (links : OutsideMatching outside port mate)
    (planar : L0RimCoclosure.FullMatching mate)
    (oldConnected : ∀ p q,
      (splice outside port before).Reachable (port p) (port q)) (p : Fin 6) :
    {x | (splice outside port after).Reachable (port p) x} ⊂
      {x | (splice outside port before).Reachable (port p) x} := by
  have forced := matching_forced outside port mate links planar oldConnected
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro x hx
    exact ((after_reachable_iff outside port mate links planar oldConnected _ _).mp hx).mono
      (outside_le_splice outside port before)
  · intro same
    obtain ⟨q,hqp,hqm⟩ := third_terminal p
    have newReach : (splice outside port after).Reachable (port p) (port q) := by
      change port q ∈ {x | (splice outside port after).Reachable (port p) x}
      rw [same]
      exact oldConnected p q
    have outer := (after_reachable_iff outside port mate links planar oldConnected _ _).mp newReach
    rcases (links p q).mp outer with h | h
    · exact hqp h
    · exact hqm (by simpa [forced] using h)

/-- In finite exteriors the exchange strictly decreases the number of
vertices in each marked component, without a strand-length bound. -/
theorem component_size_decreases [Finite V] (outside : SimpleGraph V)
    (port : Fin 6 → V) (mate : Fin 6 → Fin 6)
    (links : OutsideMatching outside port mate) (planar : L0RimCoclosure.FullMatching mate)
    (oldConnected : ∀ p q,
      (splice outside port before).Reachable (port p) (port q)) (p : Fin 6) :
    {x | (splice outside port after).Reachable (port p) x}.ncard <
      {x | (splice outside port before).Reachable (port p) x}.ncard :=
  Set.ncard_lt_ncard (component_strictly_shrinks outside port mate links planar oldConnected p)

/-- Every vertex reached from the local patch already belongs to an
outside component meeting one of its terminals. -/
theorem outside_terminal_of_reachable (outside : SimpleGraph V) (port : Fin 6 → V)
    (localMate : Fin 6 → Fin 6) (p : Fin 6) {x : V}
    (reachable : (splice outside port localMate).Reachable (port p) x) :
    ∃ q : Fin 6, outside.Reachable (port q) x := by
  obtain ⟨walk⟩ := reachable
  have carries {u v : V} (w : (splice outside port localMate).Walk u v) :
      (∃ q : Fin 6, outside.Reachable (port q) u) →
        ∃ q : Fin 6, outside.Reachable (port q) v := by
    induction w with
    | nil => exact id
    | @cons u v w edge _ ih =>
      intro hu
      apply ih
      rcases edge with edge | ⟨_,i,edge⟩
      · obtain ⟨q,hq⟩ := hu
        exact ⟨q,hq.trans edge.reachable⟩
      · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨localMate i,.rfl⟩
        · exact ⟨i,.rfl⟩
  exact carries walk ⟨p,.rfl⟩

/-- Replacing local arcs between terminals of one old component cannot
merge two old components. This also applies to a cut-open exterior. -/
theorem after_reachable_implies_before (outside : SimpleGraph V) (port : Fin 6 → V)
    (oldConnected : ∀ p q,
      (splice outside port before).Reachable (port p) (port q)) {x y : V}
    (reachable : (splice outside port after).Reachable x y) :
    (splice outside port before).Reachable x y := by
  obtain ⟨walk⟩ := reachable
  induction walk with
  | nil => rfl
  | @cons u v w edge _ ih =>
    apply SimpleGraph.Reachable.trans ?_ ih
    rcases edge with edge | ⟨_,i,edge⟩
    · exact (outside_le_splice outside port before edge).reachable
    · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact oldConnected i (after i)
      · exact oldConnected (after i) i

/-- Strict shortening survives removal of outside edges, provided the
three old arcs still lie in the one marked component. The larger outside
graph supplies the joint planar closure; the rank counts vertices in the
smaller, cut-open graph through its original root. -/
theorem subexterior_component_strictly_shrinks
    (outside retained : SimpleGraph V) (included : retained ≤ outside)
    (port : Fin 6 → V) (mate : Fin 6 → Fin 6)
    (links : OutsideMatching outside port mate) (planar : L0RimCoclosure.FullMatching mate)
    (oldConnected : ∀ p q,
      (splice retained port before).Reachable (port p) (port q))
    (root : V) (rootReach : (splice retained port before).Reachable (port 0) root) :
    {x | (splice retained port after).Reachable root x} ⊂
      {x | (splice retained port before).Reachable root x} := by
  have spliceIncluded (localMate : Fin 6 → Fin 6) :
      splice retained port localMate ≤ splice outside port localMate := by
    intro x y edge
    exact edge.elim (fun h => Or.inl (included h)) Or.inr
  have fullConnected : ∀ p q,
      (splice outside port before).Reachable (port p) (port q) :=
    fun p q => (oldConnected p q).mono (spliceIncluded before)
  have forced := matching_forced outside port mate links planar fullConnected
  obtain ⟨p,hp⟩ := outside_terminal_of_reachable retained port before 0 rootReach
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ h =>
    after_reachable_implies_before retained port oldConnected h,?_⟩
  intro same
  obtain ⟨q,hqp,hqm⟩ := third_terminal p
  have newReach : (splice retained port after).Reachable root (port q) := by
    change port q ∈ {x | (splice retained port after).Reachable root x}
    rw [same]
    exact rootReach.symm.trans (oldConnected 0 q)
  have fullReach := (after_reachable_iff outside port mate links planar fullConnected
    root (port q)).mp (newReach.mono (spliceIncluded after))
  have outsideReach := (hp.mono included).trans fullReach
  rcases (links p q).mp outsideReach with h | h
  · exact hqp h
  · exact hqm (by simpa [forced] using h)

end Mettapedia.GraphTheory.FourColor.SixPortComponentExchange
