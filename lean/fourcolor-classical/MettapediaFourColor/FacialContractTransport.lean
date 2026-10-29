import MettapediaFourColor.FacialStripRouting
import MettapediaFourColor.BoundaryTriangleContractRepair
import Mettapedia.GraphTheory.Kempe.PairDecomposition
import Mettapedia.GraphTheory.Kempe.Restriction

/-!
# Transporting a single contraction through actual facial holes

A proper field with one vertex deleted can be prepared at a five-star
either to finish or to give a complete assignment contracting a chosen
incident edge. A supplied facial peeling brings the hole to that star.
Every preparation and exchange retains one field on the entire exterior;
its observation is a history of actual exterior component switches.

This transports the choice of contracted edge. It does not supply a
finishing law for the final contraction, or a smaller planar quotient.
-/

namespace FourColor.FacialContractTransport

open Color SimpleGraph FacialHoleExchange FacialHoleRouting
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open BoundaryTriangleContractRepair

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def marked (hub hole : V) (x y : V) : Prop :=
  (x = hub ∧ y = hole) ∨ (x = hole ∧ y = hub)

/-- Delete the endpoint of the sole improper edge in the same assignment. -/
def puncture {hub hole : V} (k : Assignment G (marked hub hole)) :
    (FacialHoleExchange.Deleted G hole).Coloring Color :=
  .mk (fun v => k.val v) (by
    intro x y edge same
    rcases (k.property x y edge).mp same with ⟨_,bad⟩ | ⟨bad,_⟩
    · exact y.property bad
    · exact x.property bad)

/-- Observe all exterior vertices, including components with no named port. -/
def readHole (outside : Set V) {hole : V} (away : hole ∉ outside)
    (C : (FacialHoleExchange.Deleted G hole).Coloring Color) : (G.induce outside).Coloring Color :=
  .mk (fun v => C ⟨v.val,fun equal => away (equal ▸ v.property)⟩)
    (fun edge => C.valid edge)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem restrict_switch [Finite V] (outside : Set V) {hole : V}
    (away : hole ∉ outside) (C : (FacialHoleExchange.Deleted G hole).Coloring Color)
    (a b : Color) (K : (C.bicoloredSubgraph a b).ConnectedComponent) :
    readHole outside away (C.swapOnKempeComponent a b K) ∈
      (G.induce outside).KempeClosure (readHole outside away C) := by
  let _ := Fintype.ofFinite V
  apply (readHole outside away C).mem_kempeClosure_of_pointwise_swap _ a b
  intro v
  by_cases hit : (⟨v.val,fun equal => away (equal ▸ v.property)⟩ :
      {v : V // v ≠ hole}) ∈ C.kempeComponentSet a b K
  · exact Or.inr (C.swapOnKempeComponent_apply_of_mem hit)
  · exact Or.inl (C.swapOnKempeComponent_apply_of_not_mem hit)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Restriction can split a component into several exterior components.
The resulting batch is a physical history, not an assumed single switch. -/
theorem restrict_history [Finite V] (outside : Set V) {hole : V} (away : hole ∉ outside)
    {C D : (FacialHoleExchange.Deleted G hole).Coloring Color} (p : History C D) :
    Nonempty (History (readHole outside away C) (readHole outside away D)) := by
  let _ := Fintype.ofFinite V
  apply nonempty_history_iff.mpr
  induction p with
  | refl => exact .refl
  | @cons C D E step rest ih =>
      cases step with
      | switch a b K =>
          exact (restrict_switch outside away _ a b K).trans ih

omit [Fintype V] [DecidableRel G.Adj] in
private theorem start_mem {targets : Finset V} {hole : V}
    {C : (FacialHoleExchange.Deleted G hole).Coloring Color} {moves : ℕ}
    (w : Witness targets C moves) : hole ∈ w.holes := by
  cases w <;> simp [Witness.holes]

omit [Fintype V] [DecidableRel G.Adj] in
/-- A route's exterior observation remains in one actual Kempe class.
No bound on the number of exterior fragments of a component is assumed. -/
theorem witness_history [Finite V] (outside : Set V) {targets : Finset V} {hole : V}
    {C : (FacialHoleExchange.Deleted G hole).Coloring Color} {moves : ℕ}
    (w : Witness targets C moves) (away : ∀ v ∈ w.holes, v ∉ outside) :
    Nonempty (History (readHole outside (away hole (start_mem w)) C)
      (readHole outside (away w.endpoint.1 w.endpoint_mem) w.endpoint.2)) := by
  induction w with
  | stop => exact ⟨.refl _⟩
  | finish D preparation short whole agree =>
      exact restrict_history outside _ preparation
  | @transfer hole C D preparation short next edge E filled retains moves rest ih =>
      have later : ∀ v ∈ rest.holes, v ∉ outside := fun v mem =>
        away v (List.mem_cons_of_mem _ mem)
      obtain ⟨first⟩ := restrict_history outside (away hole (by simp [Witness.holes]))
        preparation
      have same : readHole outside (later next.val (start_mem rest)) E =
          readHole outside (away hole (by simp [Witness.holes])) D := by
        ext v
        exact retains v.val
          (fun equal => away hole (by simp [Witness.holes]) (equal ▸ v.property))
          (fun equal => later next.val (start_mem rest) (equal ▸ v.property))
      obtain ⟨tail⟩ := ih later
      rw [same] at tail
      exact ⟨first.append tail⟩

variable {data : Data G}

/-- When the selected neighbour is unique, filling the hole with its
colour creates exactly one improper edge and changes no retained value. -/
def closeContract (s : Star data 5) (C : s.Graph.Coloring Color)
    (unique : FacialHoleMobility.Unique (fun i => C (s.port i)) 0) :
    Assignment G (marked (s.port 0).val s.centre) := by
  let value : V → Color := fun v => if h : v = s.centre then C (s.port 0) else C ⟨v,h⟩
  have uniqueAt (v : {v : V // v ≠ s.centre}) (adjacent : G.Adj s.centre v.val) :
      C v = C (s.port 0) ↔ v.val = (s.port 0).val := by
    constructor
    · intro equal
      obtain ⟨i,hi⟩ := s.cover v adjacent
      have same : v = s.port i := Subtype.ext hi.symm
      have zero := unique i (by simpa only [same] using equal)
      exact congrArg Subtype.val (same.trans (congrArg s.port zero))
    · intro equal
      exact congrArg C (Subtype.ext equal)
  refine ⟨value,?_⟩
  intro x y edge
  by_cases hx : x = s.centre <;> by_cases hy : y = s.centre
  · exact False.elim (edge.ne (hx.trans hy.symm))
  · subst x
    have h := uniqueAt ⟨y,hy⟩ edge
    simpa [value,marked,hy,(s.port 0).property,eq_comm] using h
  · subst y
    have h := uniqueAt ⟨x,hx⟩ edge.symm
    simpa [value,marked,hx,(s.port 0).property,eq_comm] using h
  · have different : value x ≠ value y := by
      simpa only [value,dite_eq_right hx,dite_eq_right hy] using
        C.valid (show s.Graph.Adj ⟨x,hx⟩ ⟨y,hy⟩ from edge)
    simp only [marked,hx,hy,and_false,false_and,or_self]
    exact iff_false_intro different

omit [Fintype V] [DecidableRel G.Adj] in
theorem closeContract_retains (s : Star data 5) (C : s.Graph.Coloring Color)
    (unique) (v : {v : V // v ≠ s.centre}) :
    (closeContract s C unique).val v = C v := by
  exact dite_eq_right v.property

/-- A complete result retains either the proper graph colouring or the
new single-edge contract assignment, together with its exterior history. -/
def Outcome (outside : Set V) (initial : (G.induce outside).Coloring Color)
    (hub hole : V) (away : hole ∉ outside) : Prop :=
  (∃ whole : G.Coloring Color,
    Nonempty (History initial (whole.restrictInduce outside))) ∨
  ∃ k : Assignment G (marked hub hole),
    Nonempty (History initial (readHole outside away (puncture k)))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Outcome.prepend {outside : Set V}
    {C D : (G.induce outside).Coloring Color} {hub hole : V} {away : hole ∉ outside}
    (beginning : Nonempty (History C D)) (result : Outcome outside D hub hole away) :
    Outcome outside C hub hole away := by
  obtain ⟨p⟩ := beginning
  rcases result with ⟨whole,⟨q⟩⟩ | ⟨k,⟨q⟩⟩
  · exact Or.inl ⟨whole,⟨p.append q⟩⟩
  · exact Or.inr ⟨k,⟨p.append q⟩⟩

/-- Every field enters. The chosen incident contraction is supplied by
the cyclic five-star rather than a favourable boundary-colouring premise. -/
theorem normalize (s : Star data 5)
    (tri : ExceptionalOverlap.Triangular data) (cyclic : data.IsVertexwiseCyclic)
    (connected : G.Connected) (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (outside : Set V) (away : s.centre ∉ outside) (C : s.Graph.Coloring Color) :
    Outcome outside (readHole outside away C) (s.port 0).val s.centre away := by
  obtain ⟨D,h,_,exit⟩ :=
    FacialHoleMobility.five s.collar cyclic connected planar (s.ring tri) C
  have beginning := restrict_history outside away h
  rcases exit with ⟨c,missing⟩ | ⟨j,mem,unique⟩
  · obtain ⟨whole,agree⟩ := s.restore D c missing
    have same : readHole outside away D = whole.restrictInduce outside := by
      ext v
      exact (agree ⟨v.val,fun equal => away (equal ▸ v.property)⟩).symm
    rw [same] at beginning
    exact Or.inl ⟨whole,beginning⟩
  · have zero : j = 0 := Finset.mem_singleton.mp mem
    subst j
    let k := closeContract s D unique
    have same : readHole outside away (puncture k) = readHole outside away D := by
      ext v
      exact closeContract_retains s D unique _
    exact Or.inr ⟨k,by rw [same]; exact beginning⟩

/-- Every simple path of actual degree-five vertices supplies its own
peeling. The construction is independent of every colouring and has no
bound on path length. Rotation recovers each complete cyclic star. -/
def path_peeling (cyclic : data.IsVertexwiseCyclic) {a b : V}
    (p : G.Walk a b) (simple : p.IsPath)
    (degrees : ∀ v ∈ p.support, G.degree v = 5) :
    Peeling data {b} p.support.toFinset p.length := by
  induction p with
  | nil => exact .base
  | @cons a c b edge tail ih =>
      have prior := ih simple.of_cons
        (fun v mem => degrees v (List.mem_cons_of_mem _ mem))
      have fresh : a ∉ tail.support :=
        (List.nodup_cons.mp simple.support_nodup).1
      simp only [Walk.support_cons,List.toFinset_cons,Walk.length_cons]
      exact .five prior
        (FacialStripRouting.star data cyclic ⟨(a,c),edge⟩
          (degrees a (List.mem_cons_self)))
        (by
          change a ∉ tail.support.toFinset
          simpa only [List.mem_toFinset] using fresh)
        (by
          change c ∈ tail.support.toFinset
          simpa only [List.mem_toFinset] using tail.start_mem_support)

/-- A geometric peeling supplies every actual hole exchange. The endpoint
five-star turns its last field into the selected incident contraction.
All original exterior vertices remain in one physical Kempe history. -/
theorem through_peeling (s : Star data 5) {region : Finset V} {steps : ℕ}
    (p : Peeling data {s.centre} region steps)
    (tri : ExceptionalOverlap.Triangular data) (cyclic : data.IsVertexwiseCyclic)
    (connected : G.Connected) (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (outside : Set V) (disjoint : ∀ v ∈ region, v ∉ outside)
    {hole : V} (inside : hole ∈ region)
    (C : (FacialHoleExchange.Deleted G hole).Coloring Color)
    (last : s.centre ∈ region) :
    Outcome outside (readHole outside (disjoint hole inside) C)
      (s.port 0).val s.centre (disjoint s.centre last) := by
  obtain ⟨moves,_,w,kept⟩ := p.route tri cyclic connected planar hole inside C
  have away : ∀ v ∈ w.holes, v ∉ outside := fun v mem => disjoint v (kept v mem)
  have beginning := witness_history outside w away
  rcases w.endpoint_outcome with member | ⟨whole,agree⟩
  · have equal : w.endpoint.1 = s.centre := Finset.mem_singleton.mp member
    let D : s.Graph.Coloring Color := .mk
      (fun v => w.endpoint.2 ⟨v.val,fun h => v.property (h.trans equal)⟩)
      (fun edge => w.endpoint.2.valid edge)
    have same : readHole outside (disjoint s.centre last) D =
        readHole outside (away w.endpoint.1 w.endpoint_mem) w.endpoint.2 := by
      ext v
      rfl
    have result := normalize s tri cyclic connected planar outside (disjoint s.centre last) D
    apply result.prepend
    rw [same]
    exact beginning
  · have same : readHole outside (away w.endpoint.1 w.endpoint_mem) w.endpoint.2 =
        whole.restrictInduce outside := by
      ext v
      exact (agree ⟨v.val,fun equal => away _ w.endpoint_mem (equal ▸ v.property)⟩).symm
    rw [same] at beginning
    exact Or.inl ⟨whole,beginning⟩

end
end FourColor.FacialContractTransport
