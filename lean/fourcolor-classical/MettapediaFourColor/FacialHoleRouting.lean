import MettapediaFourColor.FacialHoleExchange

/-!
# Routing a hole through a supplied facial peeling

A facial peeling starts from a terminal set and adds actual five- or
six-stars. A five-star has one earlier neighbour; a six-star has two
consecutive earlier neighbours. Every complete one-hole field either
finishes or reaches the terminal set. Each exchange uses at most one
actual Kempe switch and retains the same whole field on other vertices.

The proof is uniform in the number of peeling steps. The peeling is
geometric input, independent of colouring. It supplies a decreasing hole
index, not a smaller planar graph or a finishing law at the terminal set.
-/

namespace FourColor.FacialHoleRouting

open Color SimpleGraph FacialHoleExchange
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A route retains every preparation history and compatible exchange.
Stopping at the terminal set and finishing the whole graph are different
constructors. The natural index counts actual hole exchanges. -/
inductive Witness (targets : Finset V) :
    {hole : V} → (FacialHoleExchange.Deleted G hole).Coloring Color → ℕ → Type
  | stop {hole} (C : (FacialHoleExchange.Deleted G hole).Coloring Color) (mem : hole ∈ targets) :
      Witness targets C 0
  | finish {hole} {C : (FacialHoleExchange.Deleted G hole).Coloring Color}
      (D : (FacialHoleExchange.Deleted G hole).Coloring Color) (preparation : History C D)
      (short : preparation.length ≤ 1) (whole : G.Coloring Color)
      (agree : ∀ v : {v : V // v ≠ hole}, whole v = D v) :
      Witness targets C 0
  | transfer {hole} {C : (FacialHoleExchange.Deleted G hole).Coloring Color}
      (D : (FacialHoleExchange.Deleted G hole).Coloring Color) (preparation : History C D)
      (short : preparation.length ≤ 1) (next : {v : V // v ≠ hole})
      (edge : G.Adj hole next.val)
      (E : (FacialHoleExchange.Deleted G next.val).Coloring Color)
      (filled : E ⟨hole,next.property.symm⟩ = D next)
      (retains : ∀ v (old : v ≠ hole) (kept : v ≠ next.val),
        E ⟨v,kept⟩ = D ⟨v,old⟩)
      {moves : ℕ} (rest : Witness targets E moves) :
      Witness targets C (moves+1)

namespace Witness

def switches {targets : Finset V} {hole : V}
    {C : (FacialHoleExchange.Deleted G hole).Coloring Color} {moves : ℕ}
    (w : Witness targets C moves) : ℕ :=
  match w with
  | .stop _ _ => 0
  | .finish _ h _ _ _ => h.length
  | .transfer _ h _ _ _ _ _ _ rest => h.length + rest.switches

def holes {targets : Finset V} {hole : V}
    {C : (FacialHoleExchange.Deleted G hole).Coloring Color} {moves : ℕ}
    (w : Witness targets C moves) : List V :=
  match w with
  | .stop _ _ => [hole]
  | .finish _ _ _ _ _ => [hole]
  | .transfer _ _ _ _ _ _ _ _ rest => hole :: rest.holes

def endpoint {targets : Finset V} {hole : V}
    {C : (FacialHoleExchange.Deleted G hole).Coloring Color} {moves : ℕ}
    (w : Witness targets C moves) :
    (last : V) × (FacialHoleExchange.Deleted G last).Coloring Color :=
  match w with
  | .stop D _ => ⟨hole,D⟩
  | .finish D _ _ _ _ => ⟨hole,D⟩
  | .transfer _ _ _ _ _ _ _ _ rest => rest.endpoint

omit [Fintype V] [DecidableRel G.Adj] in
theorem endpoint_outcome {targets : Finset V} {hole : V}
    {C : (FacialHoleExchange.Deleted G hole).Coloring Color} {moves : ℕ}
    (w : Witness targets C moves) :
    w.endpoint.1 ∈ targets ∨
      ∃ whole : G.Coloring Color,
        ∀ v : {v : V // v ≠ w.endpoint.1}, whole v = w.endpoint.2 v := by
  induction w with
  | stop _ mem => exact Or.inl mem
  | finish _ _ _ whole agree => exact Or.inr ⟨whole,agree⟩
  | transfer _ _ _ _ _ _ _ _ _ ih => exact ih

omit [Fintype V] [DecidableRel G.Adj] in
theorem endpoint_mem {targets : Finset V} {hole : V}
    {C : (FacialHoleExchange.Deleted G hole).Coloring Color} {moves : ℕ}
    (w : Witness targets C moves) : w.endpoint.1 ∈ w.holes := by
  induction w with
  | stop => exact List.mem_singleton_self _
  | finish => exact List.mem_singleton_self _
  | transfer _ _ _ _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

omit [Fintype V] [DecidableRel G.Adj] in
theorem switches_le {targets : Finset V} {hole : V}
    {C : (FacialHoleExchange.Deleted G hole).Coloring Color} {moves : ℕ}
    (w : Witness targets C moves) : w.switches ≤ moves+1 := by
  induction w with
  | stop => simp [switches]
  | finish _ _ short => exact short
  | transfer _ _ short _ _ _ _ _ rest ih =>
      simp only [switches]
      omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem holes_length {targets : Finset V} {hole : V}
    {C : (FacialHoleExchange.Deleted G hole).Coloring Color} {moves : ℕ}
    (w : Witness targets C moves) : w.holes.length = moves+1 := by
  induction w with
  | stop => rfl
  | finish => rfl
  | transfer _ _ _ _ _ _ _ _ rest ih =>
      simp only [holes,List.length_cons,ih]

end Witness

/-- Complete stars supply each routing step before any colouring is read.
Freshness prevents counting repeated vertices as geometric progress. -/
inductive Peeling (data : Data G) (targets : Finset V) : Finset V → ℕ → Type
  | base : Peeling data targets targets 0
  | five {region : Finset V} {steps : ℕ}
      (prior : Peeling data targets region steps) (s : Star data 5)
      (fresh : s.centre ∉ region) (parent : (s.port 0).val ∈ region) :
      Peeling data targets (insert s.centre region) (steps+1)
  | six {region : Finset V} {steps : ℕ}
      (prior : Peeling data targets region steps) (s : Star data 6)
      (fresh : s.centre ∉ region)
      (parent0 : (s.port 0).val ∈ region) (parent1 : (s.port 1).val ∈ region) :
      Peeling data targets (insert s.centre region) (steps+1)

namespace Peeling

omit [Fintype V] [DecidableRel G.Adj] in
theorem card {data : Data G} {targets region : Finset V} {steps : ℕ}
    (p : Peeling data targets region steps) : region.card = targets.card+steps := by
  induction p with
  | base => omega
  | five _ _ fresh _ ih => rw [Finset.card_insert_of_notMem fresh,ih]; omega
  | six _ _ fresh _ _ ih => rw [Finset.card_insert_of_notMem fresh,ih]; omega

/-- All input colourings enter. The selected complete fields and actual
histories compose across every change of the deleted vertex. -/
theorem route {data : Data G} {targets region : Finset V} {steps : ℕ}
    (p : Peeling data targets region steps)
    (tri : ExceptionalOverlap.Triangular data) (cyclic : data.IsVertexwiseCyclic)
    (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar) :
    ∀ hole ∈ region, ∀ C : (FacialHoleExchange.Deleted G hole).Coloring Color,
      ∃ moves, moves ≤ steps ∧ ∃ w : Witness targets C moves,
        ∀ v ∈ w.holes, v ∈ region := by
  induction p with
  | base =>
      intro hole mem C
      exact ⟨0,Nat.le_refl _,.stop C mem,by simpa [Witness.holes]⟩
  | @five region steps prior s fresh parent ih =>
      intro hole mem C
      by_cases old : hole ∈ region
      · obtain ⟨m,bound,w,kept⟩ := ih hole old C
        exact ⟨m,Nat.le_trans bound (Nat.le_succ _),w,
          fun v hv => Finset.mem_insert_of_mem (kept v hv)⟩
      · have equal : hole = s.centre := (Finset.mem_insert.mp mem).resolve_right old
        subst hole
        obtain ⟨D,h,short,result⟩ := FacialHoleExchange.five s tri cyclic connected planar C
        rcases result with ⟨whole,agree⟩ | ⟨j,hit,E,filled,retained⟩
        · exact ⟨0,Nat.zero_le _,.finish D h short whole agree,
            by simp [Witness.holes]⟩
        · have zero : j = 0 := Finset.mem_singleton.mp hit
          subst j
          obtain ⟨m,bound,w,kept⟩ := ih (s.port 0).val parent E
          refine ⟨m+1,Nat.succ_le_succ bound,
            .transfer D h short (s.port 0) (s.edge 0) E filled retained w,?_⟩
          intro v hv
          rcases List.mem_cons.mp hv with equal | later
          · exact equal ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (kept v later)
  | @six region steps prior s fresh parent0 parent1 ih =>
      intro hole mem C
      by_cases old : hole ∈ region
      · obtain ⟨m,bound,w,kept⟩ := ih hole old C
        exact ⟨m,Nat.le_trans bound (Nat.le_succ _),w,
          fun v hv => Finset.mem_insert_of_mem (kept v hv)⟩
      · have equal : hole = s.centre := (Finset.mem_insert.mp mem).resolve_right old
        subst hole
        obtain ⟨D,h,short,result⟩ := FacialHoleExchange.six s tri cyclic connected planar C
        rcases result with ⟨whole,agree⟩ | ⟨j,hit,E,filled,retained⟩
        · exact ⟨0,Nat.zero_le _,.finish D h short whole agree,
            by simp [Witness.holes]⟩
        · have parent : (s.port j).val ∈ region := by
            rcases Finset.mem_insert.mp hit with zero | one
            · simpa only [zero] using parent0
            · simpa only [Finset.mem_singleton.mp one] using parent1
          obtain ⟨m,bound,w,kept⟩ := ih (s.port j).val parent E
          refine ⟨m+1,Nat.succ_le_succ bound,
            .transfer D h short (s.port j) (s.edge j) E filled retained w,?_⟩
          intro v hv
          rcases List.mem_cons.mp hv with equal | later
          · exact equal ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (kept v later)

end Peeling
end FourColor.FacialHoleRouting
