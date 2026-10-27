import MettapediaFourColor.KempeFourExpansion
import MettapediaFourColor.BoundaryEarRepair
import MettapediaFourColor.BoundaryFanRepair
import Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

/-!
# Joint cap growth with one possible defective edge

Attach an ear to the old edge `a-b`, then absorb `a` with a boundary fan.
This auxiliary graph retains `a-b` and omits the new ear's edge to `c`.
Universal repair of the old disk supplies universal repair of this auxiliary
disk by the reverse four-neighbour law. Every resulting complete field is
proper on the actual subdivided-and-grown graph except possibly at that
one new interior edge. A distinct pair of endpoint colours finishes it.

No assertion that this last defect can always be released is made here.
The construction and its joint trace interpretation are uniform in the
entire old graph and the rest of the ordered interface.
-/

namespace FourColor.BoundaryCapNearRepair

open Color KempeBoundarySplit
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

variable {V : Type*}

def auxiliary (G : SimpleGraph V) (u a b : V) : SimpleGraph (Option (Option V)) :=
  BoundaryFanRepair.grow (BoundaryEarRepair.ear G a b) (some u) (some a) none

def target (G : SimpleGraph V) (u a b c : V) : SimpleGraph (Option (Option V)) :=
  BoundaryFanRepair.grow (subdivide G a b c) (some u) (some a) none

def oldPorts (u a b : V) (tail : List V) := u :: a :: b :: tail

def newPorts (u b : V) (tail : List V) : List (Option (Option V)) :=
  some (some u) :: none :: some none :: some (some b) ::
    tail.map (fun v => some (some v))

def restrict {G : SimpleGraph V} {u a b : V} {C : Type*}
    (k : (auxiliary G u a b).Coloring C) : G.Coloring C :=
  BoundaryEarRepair.restrict (BoundaryFanRepair.restrict k)

def extend {G : SimpleGraph V} {u a b : V} {C : Type*}
    (k : G.Coloring C) (ear fan : C)
    (ha : ear ≠ k a) (hb : ear ≠ k b)
    (hu : fan ≠ k u) (hf : fan ≠ k a) (hn : fan ≠ ear) :
    (auxiliary G u a b).Coloring C :=
  BoundaryFanRepair.extend (BoundaryEarRepair.extend k ear ha hb) fan hu hf hn

set_option synthInstance.maxSize 512 in
private theorem vertex_relation : ∀ u a b fan ear : Color,
    u ≠ a → a ≠ b → fan ≠ u → fan ≠ a → fan ≠ ear → ear ≠ a → ear ≠ b →
    KempeFourFan.Related (u+a) (a+b) (u+fan) (fan+ear) (ear+b) := by decide +kernel

private theorem vertex_lift : ∀ u a b c d e : Color,
    KempeFourFan.Related (u+a) (a+b) c d e →
    ∃ ear fan, ear ≠ a ∧ ear ≠ b ∧ fan ≠ u ∧ fan ≠ a ∧ fan ≠ ear ∧
      c = u+fan ∧ d = fan+ear ∧ e = ear+b := by decide +kernel

private theorem trace_short (u a b : Color) (tail : List Color) :
    trace (u :: a :: b :: tail) =
      (u+a) :: (a+b) :: pairmap (·+·) b (tail ++ [u]) := by
  simp only [trace_cons,List.cons_append,pairmap_cons]

private theorem trace_long (u fan ear b : Color) (tail : List Color) :
    trace (u :: fan :: ear :: b :: tail) =
      (u+fan) :: (fan+ear) :: (ear+b) :: pairmap (·+·) b (tail ++ [u]) := by
  simp only [trace_cons,List.cons_append,pairmap_cons]

/-- All old vertices, both new vertices and the exterior word have one
joint witness. In particular the old middle vertex is not forgotten. -/
theorem trace_exact (G : SimpleGraph V) (u a b : V) (tail : List V)
    (ua : G.Adj u a) (ab : G.Adj a b) (et : List Color) :
    GraphTrace (auxiliary G u a b) (newPorts u b tail) et ↔
      KempeFourExpansion.Expand (GraphTrace G (oldPorts u a b tail)) et := by
  constructor
  · rintro ⟨k,rfl⟩
    let old := restrict k
    let rest := pairmap (·+·) (old b) ((tail.map old) ++ [old u])
    refine ⟨old u+old a,old a+old b,k (some (some u))+k none,
      k none+k (some none),k (some none)+k (some (some b)),rest,?_,?_,old,?_⟩
    · simp only [newPorts,List.map_cons,List.map_map,trace_long]
      rfl
    · exact vertex_relation _ _ _ _ _ (old.valid ua) (old.valid ab)
        (k.valid (show (auxiliary G u a b).Adj none (some (some u)) from Or.inl rfl))
        (k.valid (show (auxiliary G u a b).Adj none (some (some a)) from Or.inr (Or.inl rfl)))
        (k.valid (show (auxiliary G u a b).Adj none (some none) from Or.inr (Or.inr rfl)))
        (k.valid (show (auxiliary G u a b).Adj (some none) (some (some a)) from Or.inl rfl))
        (k.valid (show (auxiliary G u a b).Adj (some none) (some (some b)) from Or.inr rfl))
    · simp only [oldPorts,List.map_cons,trace_short]
      rfl
  · rintro ⟨x,y,c,d,e,rest,rfl,rel,k,hk⟩
    have data : x = k u+k a ∧ y = k a+k b ∧
        rest = pairmap (·+·) (k b) ((tail.map k) ++ [k u]) := by
      simpa only [oldPorts,List.map_cons,trace_short,List.cons.injEq] using hk
    obtain ⟨rfl,rfl,rfl⟩ := data
    obtain ⟨ear,fan,ha,hb,hu,hf,hn,rfl,rfl,rfl⟩ := vertex_lift _ _ _ _ _ _ rel
    refine ⟨extend k ear fan ha hb hu hf hn,?_⟩
    simp only [newPorts,List.map_cons,List.map_map,trace_long]
    rfl

/-- Full source D-repair supplies full auxiliary D-repair, independently of
the size or colouring of the exterior. -/
theorem repair_auxiliary (G : SimpleGraph V) (u a b : V) (tail : List V)
    (ua : G.Adj u a) (ab : G.Adj a b)
    (base : Repairs (GraphTrace G (oldPorts u a b tail)) (tail.length + 3)) :
    Repairs (GraphTrace (auxiliary G u a b) (newPorts u b tail)) (tail.length + 4) := by
  have eq : GraphTrace (auxiliary G u a b) (newPorts u b tail) =
      KempeFourExpansion.Expand (GraphTrace G (oldPorts u a b tail)) :=
    funext fun et => propext (trace_exact G u a b tail ua ab et)
  rw [eq]
  exact KempeFourExpansion.repairs base

/-- The actual target adds only one edge absent in the auxiliary graph.
It may delete the old `a-b` edge, which causes no colouring conflict. -/
theorem target_edge (G : SimpleGraph V) (u a b c : V)
    {x y : Option (Option V)} (edge : (target G u a b c).Adj x y) :
    (auxiliary G u a b).Adj x y ∨ removed (some none) (some (some c)) x y := by
  cases x with
  | none => cases y <;> exact Or.inl edge
  | some x =>
    cases y with
    | none => exact Or.inl edge
    | some y =>
      cases x with
      | none =>
        cases y with
        | none => exact False.elim edge
        | some y =>
          rcases edge with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl ⟨rfl,congrArg some (congrArg some h)⟩)
      | some x =>
        cases y with
        | none =>
          rcases edge with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr ⟨congrArg some (congrArg some h),rfl⟩)
        | some y => exact Or.inl edge.1

/-- Every auxiliary colouring is a complete target field proper away from
the single possible new interior defect. -/
theorem valid_away {G : SimpleGraph V} {u a b c : V}
    (k : (auxiliary G u a b).Coloring Color) {x y : Option (Option V)}
    (edge : (target G u a b c).Adj x y)
    (away : ¬ removed (some none) (some (some c)) x y) : k x ≠ k y := by
  rcases target_edge G u a b c edge with old | defect
  · exact k.valid old
  · exact False.elim (away defect)

/-- Distinguishing the two defect endpoints completes this same field;
no new independent boundary choice is introduced. -/
def finish {G : SimpleGraph V} {u a b c : V}
    (k : (auxiliary G u a b).Coloring Color)
    (distinct : k (some none) ≠ k (some (some c))) :
    (target G u a b c).Coloring Color :=
  .mk k (by
    intro x y edge
    rcases target_edge G u a b c edge with old | defect
    · exact k.valid old
    · rcases defect with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact distinct
      · exact distinct.symm)

@[simp] theorem finish_trace {G : SimpleGraph V} {u a b c : V}
    (k : (auxiliary G u a b).Coloring Color)
    (distinct : k (some none) ≠ k (some (some c))) (tail : List V) :
    trace ((newPorts u b tail).map (finish k distinct)) =
      trace ((newPorts u b tail).map k) := rfl

/-- The complete near-repair and its outside trace share both inserted
colours and every retained old vertex. -/
theorem compatible_near_repair (G : SimpleGraph V) (u a b c : V) (tail : List V)
    (ua : G.Adj u a) (ab : G.Adj a b)
    (base : Repairs (GraphTrace G (oldPorts u a b tail)) (tail.length + 3))
    (et : List Color) (hlen : et.length = tail.length + 4)
    (hzero : (0 : Color) ∉ et) (hsum : et.sum = 0)
    (outside : List Color → Prop) (closed : KempeClosed outside) (start : outside et) :
    ∃ k : (auxiliary G u a b).Coloring Color,
      outside (trace ((newPorts u b tail).map k)) ∧
      ∀ x y, (target G u a b c).Adj x y →
        ¬ removed (some none) (some (some c)) x y → k x ≠ k y := by
  obtain ⟨es,⟨k,hk⟩,compatible⟩ :=
    repair_auxiliary G u a b tail ua ab base et hlen hzero hsum outside closed start
  exact ⟨k,hk ▸ compatible,fun _ _ edge away => valid_away k edge away⟩

end FourColor.BoundaryCapNearRepair
