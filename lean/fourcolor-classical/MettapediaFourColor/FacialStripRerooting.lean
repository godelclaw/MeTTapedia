import MettapediaFourColor.FacialStripRouting

/-!
# Routing toward either end of an actual strip

Facial peelings compose and admit an additional terminal vertex outside
their region. Across an actual triangle this rebases a peeling from one
edge to another. Induction along a constructed strip supplies routing to
its final frontier, as well as to its initial edge.

Every prepared one-hole field can be rerouted. No relation between
independently selected exterior colourings is assumed, and reaching an
end is not asserted to finish the colouring.
-/

namespace FourColor

open Color SimpleGraph FacialHoleExchange FacialHoleRouting FacialStripRouting
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {data : Data G}

namespace FacialHoleRouting.Peeling

omit [Fintype V] [DecidableRel G.Adj] in
theorem targets_subset {targets region : Finset V} {steps : ℕ}
    (p : Peeling data targets region steps) : targets ⊆ region := by
  induction p with
  | base => exact fun _ h => h
  | five _ _ _ _ ih => exact fun x h => Finset.mem_insert_of_mem (ih h)
  | six _ _ _ _ _ ih => exact fun x h => Finset.mem_insert_of_mem (ih h)

omit [Fintype V] [DecidableRel G.Adj] in
theorem append {targets middle region : Finset V} {first later : ℕ}
    (p : Peeling data middle region later) (q : Peeling data targets middle first) :
    Nonempty (Peeling data targets region (first+later)) := by
  induction p with
  | base => exact ⟨q⟩
  | five _ s fresh parent ih =>
      obtain ⟨old⟩ := ih
      exact ⟨.five old s fresh parent⟩
  | six _ s fresh parent0 parent1 ih =>
      obtain ⟨old⟩ := ih
      exact ⟨.six old s fresh parent0 parent1⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem adjoin {targets region : Finset V} {steps : ℕ}
    (p : Peeling data targets region steps) :
    ∀ w, w ∉ region → Nonempty (Peeling data (insert w targets) (insert w region) steps) := by
  induction p with
  | base => intro _ _; exact ⟨.base⟩
  | @five region steps prior s fresh parent ih =>
      intro w outside
      have before : w ∉ region := fun hit => outside (Finset.mem_insert_of_mem hit)
      have different : s.centre ≠ w := fun same =>
        outside (same ▸ Finset.mem_insert_self s.centre region)
      obtain ⟨old⟩ := ih w before
      have newFresh : s.centre ∉ insert w region := by
        simp only [Finset.mem_insert,not_or]
        exact ⟨different,fresh⟩
      simpa only [Finset.insert_comm] using
        (⟨Peeling.five old s newFresh (Finset.mem_insert_of_mem parent)⟩ :
          Nonempty (Peeling data (insert w targets) (insert s.centre (insert w region)) (steps+1)))
  | @six region steps prior s fresh parent0 parent1 ih =>
      intro w outside
      have before : w ∉ region := fun hit => outside (Finset.mem_insert_of_mem hit)
      have different : s.centre ≠ w := fun same =>
        outside (same ▸ Finset.mem_insert_self s.centre region)
      obtain ⟨old⟩ := ih w before
      have newFresh : s.centre ∉ insert w region := by
        simp only [Finset.mem_insert,not_or]
        exact ⟨different,fresh⟩
      simpa only [Finset.insert_comm] using
        (⟨Peeling.six old s newFresh (Finset.mem_insert_of_mem parent0)
          (Finset.mem_insert_of_mem parent1)⟩ :
          Nonempty (Peeling data (insert w targets) (insert s.centre (insert w region)) (steps+1)))

omit [DecidableRel G.Adj] in
/-- A triangle changes the terminal edge using actual complete-star
geometry. The old peeling is then reused with its full region. -/
theorem pivot {a b w : V} {region : Finset V} {steps : ℕ}
    (p : Peeling data {a,b} region steps) (outside : w ∉ region)
    (edge : G.Adj a b)
    (face : Corner data w a b ∨ Corner data w b a)
    (degree : G.degree b = 5 ∨ G.degree b = 6)
    (tri : ExceptionalOverlap.Triangular data) (cyclic : data.IsVertexwiseCyclic) :
    Nonempty (Peeling data {a,w} (insert w region) (steps+1)) := by
  have aw : G.Adj a w := by
    rcases face with ⟨h,_,_⟩ | ⟨_,h,_⟩ <;> exact h.symm
  have bw : G.Adj b w := by
    rcases face with ⟨_,h,_⟩ | ⟨h,_,_⟩ <;> exact h.symm
  have corner : Corner data b a w ∨ Corner data b w a := by
    rcases face with h | h
    · exact Or.inr (Corner.rotate data tri (Corner.rotate data tri h))
    · exact Or.inl (Corner.rotate data tri h)
  have b_mem : b ∈ region := p.targets_subset (by simp)
  have b_ne_w : b ≠ w := fun same => outside (same ▸ b_mem)
  have fresh : b ∉ ({a,w} : Finset V) := by simp [edge.ne.symm,b_ne_w]
  let first : Chain data a w {a,w} a w 0 := .base aw
  let triangle := Chain.attach first b fresh corner degree (by
    intro x mem
    constructor
    · intro _
      simpa only [Finset.mem_insert,Finset.mem_singleton] using mem
    · rintro (rfl | rfl)
      · exact edge.symm
      · exact bw) true
  obtain ⟨initial⟩ := triangle.peeling cyclic
  have sameBase : insert b ({a,w} : Finset V) = insert w {a,b} := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have initial' : Peeling data {a,w} (insert w {a,b}) 1 := sameBase ▸ initial
  obtain ⟨extended⟩ := p.adjoin w outside
  simpa only [Nat.add_comm] using extended.append initial'

end FacialHoleRouting.Peeling

namespace FacialStripRouting.Chain

omit [DecidableRel G.Adj] in
theorem degrees {a b u v : V} {region : Finset V} {steps : ℕ}
    (p : Chain data a b region u v steps)
    (da : G.degree a = 5 ∨ G.degree a = 6)
    (db : G.degree b = 5 ∨ G.degree b = 6) :
    ∀ x ∈ region, G.degree x = 5 ∨ G.degree x = 6 := by
  induction p with
  | base => intro x mem; rcases Finset.mem_insert.mp mem with rfl | mem
            · exact da
            · obtain rfl := Finset.mem_singleton.mp mem
              exact db
  | attach _ w _ _ degree _ _ ih =>
      intro x mem
      rcases Finset.mem_insert.mp mem with rfl | before
      · exact degree
      · exact ih x before

omit [DecidableRel G.Adj] in
theorem frontier_peeling {a b u v : V} {region : Finset V} {steps : ℕ}
    (p : Chain data a b region u v steps)
    (da : G.degree a = 5 ∨ G.degree a = 6)
    (db : G.degree b = 5 ∨ G.degree b = 6)
    (tri : ExceptionalOverlap.Triangular data) (cyclic : data.IsVertexwiseCyclic) :
    Nonempty (Peeling data {u,v} region steps) := by
  induction p with
  | base => exact ⟨.base⟩
  | @attach region u v steps prior w outside face degree new_edges left ih =>
      obtain ⟨old⟩ := ih
      have edge := prior.frontier.2.2
      cases left with
      | true =>
          exact old.pivot outside edge face
            (prior.degrees da db v prior.frontier.2.1) tri cyclic
      | false =>
          change Nonempty (Peeling data {w,v} (insert w region) (steps+1))
          have old' : Peeling data {v,u} region steps := by
            simpa only [Finset.pair_comm] using old
          have back := old'.pivot outside edge.symm face.symm
            (prior.degrees da db u prior.frontier.1) tri cyclic
          simpa only [Finset.pair_comm] using back

/-- The same constructed core supplies either routing direction for every
current whole partial field, including fields changed by preparation. -/
theorem route_frontier {a b u v : V} {region : Finset V} {steps : ℕ}
    (p : Chain data a b region u v steps)
    (da : G.degree a = 5 ∨ G.degree a = 6)
    (db : G.degree b = 5 ∨ G.degree b = 6)
    (tri : ExceptionalOverlap.Triangular data) (cyclic : data.IsVertexwiseCyclic)
    (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (hole : V) (mem : hole ∈ region)
    (C : (FacialHoleExchange.Deleted G hole).Coloring Color) :
    ∃ moves, moves ≤ steps ∧ ∃ w : Witness {u,v} C moves,
      w.switches ≤ steps+1 ∧ ∀ x ∈ w.holes, x ∈ region := by
  obtain ⟨geometry⟩ := p.frontier_peeling da db tri cyclic
  obtain ⟨moves,bound,w,kept⟩ := geometry.route tri cyclic connected planar hole mem C
  exact ⟨moves,bound,w,Nat.le_trans w.switches_le (Nat.succ_le_succ bound),kept⟩

end FacialStripRouting.Chain
end FourColor
