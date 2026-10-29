import MettapediaFourColor.FanMiddleConstruction
import MettapediaFourColor.FanMiddleCycle

/-!
# Supplying the initial middle frontier

The boundary cycle, with one leaf at its root, supplies the initial frontier
for the auxiliary fan construction. Its joint observation is a shared cup,
rotated once. No colouring of the old graph is selected independently of
the original boundary predicate.
-/

namespace FourColor.FanMiddleInitial

open Color SimpleGraph MiddleFrontierWitness FanMiddleConstruction

theorem ring_cons (r : ℕ) :
    FanMiddleCycle.ring r = 0 :: (FanMiddleCycle.ring r).tail := by
  simp only [FanMiddleCycle.ring,List.ofFn_succ,List.tail_cons]
  rfl

/-- The geometry depends only on the boundary length. -/
def initial (r : ℕ) : Frontier r (r + 2) := by
  let G := BoundaryEarRepair.ear (FanMiddleCycle.graph r) 0 0
  have mapped : ((FanMiddleCycle.ring r ++ [0]).map some).IsChain G.Adj :=
    List.isChain_map_of_isChain (f := some) (fun _ _ h => h)
      (FanMiddleCycle.ring_chain r)
  refine {
    V := Option (Fin (r + 3))
    G := G
    fintype := inferInstance
    decEq := inferInstance
    decAdj := ?_
    origin := some
    hub := none
    middle := (FanMiddleCycle.ring r).map some
    length := by simp only [List.length_map,FanMiddleCycle.ring,List.length_ofFn]
    chain := ?_
    rootEdge := Or.inl rfl }
  · rintro (a | _) (b | _) <;>
      dsimp only [G,BoundaryEarRepair.ear,FanMiddleCycle.graph] <;> infer_instance
  · simp only [List.map_append,List.map_singleton] at mapped
    rw [ring_cons r,List.map_cons] at mapped ⊢
    exact List.isChain_cons_cons.mpr ⟨Or.inl rfl,mapped⟩

theorem ports (r : ℕ) :
    (initial r).ports =
      (BoundaryEarRepair.ports (0 : Fin (r + 3)) 0
        (FanMiddleCycle.ring r).tail).rotate 1 := by
  change none :: (FanMiddleCycle.ring r).map some ++ [some 0] = _
  rw [ring_cons r,List.map_cons]
  simp only [BoundaryEarRepair.ports,List.rotate_cons_succ,List.rotate_zero,
    List.cons_append,List.tail_cons]
  rfl

/-- The actual initial graph supplies closure and a complete witness. -/
theorem compatible (r : ℕ) {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = r + 3 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) : (initial r).Compatible P := by
  let allow := fun k : (FanMiddleCycle.graph r).Coloring Color =>
    P (trace (List.ofFn k))
  have observed : KempeClosed (Observed (FanMiddleCycle.graph r) allow
      (FanMiddleCycle.ring r)) := by
    rw [FanMiddleCycle.observed_eq r P domain]
    exact closed
  have observed' : KempeClosed (Observed (FanMiddleCycle.graph r) allow
      (0 :: (FanMiddleCycle.ring r).tail)) := by
    rwa [← ring_cons r]
  have leaf := leaf_closed (FanMiddleCycle.graph r) allow
    (FanMiddleCycle.ring r).tail 0 observed'
  have rotated := rotated_closed
    (BoundaryEarRepair.ear (FanMiddleCycle.graph r) 0 0)
    (fun k => allow (BoundaryEarRepair.restrict k))
    (BoundaryEarRepair.ports (0 : Fin (r + 3)) 0
      (FanMiddleCycle.ring r).tail) leaf
  constructor
  · change KempeClosed (Observed
      (BoundaryEarRepair.ear (FanMiddleCycle.graph r) 0 0)
      (fun k => P (trace (List.ofFn fun i => k (some i))))
      (initial r).ports)
    rw [ports]
    simpa only [allow,leaf_restrict_function] using rotated
  · obtain ⟨et,hp⟩ := live
    obtain ⟨len,nz,sum⟩ := domain et hp
    obtain ⟨C,word⟩ := FanMiddleCycle.from_trace r et len nz sum
    have unequal : c1 + C 0 ≠ C 0 := by
      intro equal
      have := add_right_cancel (equal.trans (zero_add (C 0)).symm)
      exact (by decide : (c1 : Color) ≠ 0) this
    let D := BoundaryEarRepair.extend (u := (0 : Fin (r + 3))) (v := 0)
      C (c1 + C 0) unequal unequal
    refine ⟨D,?_⟩
    change P (trace (List.ofFn C))
    rw [← word]
    exact hp

end FourColor.FanMiddleInitial
