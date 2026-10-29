import MettapediaFourColor.FanMiddleInitial

/-!
# Uniform repair of the auxiliary fan middle

For every boundary length at least three, the same cycle-and-leaf construction
followed by four-neighbour insertions and one triangular cap admits repair
against every Kempe-closed boundary relation. The result is one complete
colouring retaining the original joint predicate.

An affine colour permutation can align the final triangle with a prescribed
proper cap triangle. It acts on the entire middle observation at once.
This does not supply the zero-middle-sum premise in a larger fan obstruction.
-/

namespace FourColor.FanMiddleRepair

open Color SimpleGraph MiddleFrontierWitness FanMiddleConstruction KempeBoundarySplit

def built (r : ℕ) : Frontier r 0 :=
  Frontier.finish (r + 2) (FanMiddleInitial.initial r)

def graph (r : ℕ) := (built r).capGraph
def origin (r : ℕ) : Fin (r + 3) → Option (built r).V := (built r).capOrigin
def hub (r : ℕ) : Option (built r).V := some (built r).hub
def six (r : ℕ) : Option (built r).V := none
def boundary (r : ℕ) := List.ofFn (origin r)

instance (r : ℕ) : Fintype (Option (built r).V) := by
  letI := (built r).fintype
  infer_instance

instance (r : ℕ) : DecidableEq (Option (built r).V) := by
  letI := (built r).decEq
  infer_instance

instance (r : ℕ) : DecidableRel (graph r).Adj := by
  letI := (built r).decEq
  letI := (built r).decAdj
  rintro (a | _) (b | _) <;>
    dsimp only [graph,Frontier.capGraph,BoundaryFanRepair.grow] <;> infer_instance

theorem witness (r : ℕ) {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = r + 3 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) :
    ∃ C : (graph r).Coloring Color, P (trace (List.ofFn fun i => C (origin r i))) := by
  have start := FanMiddleInitial.compatible r domain closed live
  have finish := Frontier.finish_compatible P (r + 2) (FanMiddleInitial.initial r) start
  exact (built r).cap_nonempty finish

/-- Restriction to the proper trace domain is still a joint closed relation. -/
theorem domain_closed {P : List Color → Prop} (closed : KempeClosed P) (n : ℕ) :
    KempeClosed (fun et => P et ∧ et.length = n ∧ (0 : Color) ∉ et ∧ et.sum = 0) := by
  rintro et ⟨hp,hlen,hzero,hsum⟩
  obtain ⟨perms,w,hw,all⟩ := closed et hp
  refine ⟨?_,w,hw,?_⟩
  · intro g
    refine ⟨perms g,by simpa using hlen,?_,?_⟩
    · rintro hz
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp hz
      apply hzero
      have eqzero : c = 0 := g.apply_injective (eq.trans g.apply_zero.symm)
      simpa only [eqzero] using hc
    · rw [map_sum,hsum,g.apply_zero]
  · intro es hs
    refine ⟨all es hs,?_,matchg_notMem_zero _ [] _ hs,?_⟩
    · exact (matchg_length _ _ _ hs).symm.trans ((matchg_length _ _ _ hw).trans hlen)
    · have balanced : balanced 0 false w := by
        simpa [hsum,Color.lo] using (matchg_balanced hw).2
      exact sum_eq_zero_of_matchg balanced hs

/-- One repair scheme covers the entire arbitrary-length graph family. -/
theorem repairs (r : ℕ) : Repairs (GraphTrace (graph r) (boundary r)) (r + 3) := by
  intro et len nz sum P closed start
  let Q := fun es => P es ∧ es.length = r + 3 ∧ (0 : Color) ∉ es ∧ es.sum = 0
  have closedQ : KempeClosed Q := domain_closed closed (r + 3)
  obtain ⟨C,property⟩ := witness r (P := Q)
    (fun _ h => h.2) closedQ ⟨et,start,len,nz,sum⟩
  refine ⟨trace (List.ofFn fun i => C (origin r i)),⟨C,?_⟩,property.1⟩
  simp only [boundary,List.map_ofFn,Function.comp_def]

theorem triangle (r : ℕ) (C : (graph r).Coloring Color) :
    C (origin r 0) ≠ C (hub r) ∧ C (origin r 0) ≠ C (six r) ∧
      C (hub r) ≠ C (six r) := by
  refine ⟨(C.valid (show (graph r).Adj (hub r) (origin r 0)
    from (built r).rootEdge)).symm,?_,?_⟩
  · exact (C.valid (show (graph r).Adj (six r) (origin r 0)
      from Or.inr (Or.inr rfl))).symm
  · exact (C.valid (show (graph r).Adj (six r) (hub r) from Or.inl rfl)).symm

/-- Alignment keeps the same complete middle witness and its closed predicate. -/
theorem aligned (r : ℕ) {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = r + 3 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) (Q H S : Color)
    (qh : Q ≠ H) (qs : Q ≠ S) (hs : H ≠ S) :
    ∃ C : (graph r).Coloring Color,
      P (trace (List.ofFn fun i => C (origin r i))) ∧
      C (origin r 0) = Q ∧ C (hub r) = H ∧ C (six r) = S := by
  obtain ⟨C,hC⟩ := witness r domain closed live
  obtain ⟨qh',qs',hs'⟩ := triangle r C
  obtain ⟨g,one,two⟩ := align_triangle _ _ _ Q H S qh' qs' hs' qh qs hs
  let f := affine g (C (origin r 0)) Q
  let D : (graph r).Coloring Color := .mk (fun x => f (C x)) (by
    intro i j edge equal
    exact C.valid edge (affine_injective _ _ _ equal))
  refine ⟨D,?_,?_⟩
  · have same : List.ofFn (fun i => D (origin r i)) =
        (List.ofFn fun i => C (origin r i)).map f := by
      rw [List.map_ofFn]
      rfl
    rw [same,affine_trace]
    exact (closed _ hC).1 g
  · exact affine_triangle g _ _ _ Q H S one two

end FourColor.FanMiddleRepair
