import Mettapedia.GraphTheory.FourColor.FourPortCircuitGluing

/-! # The source path's visible circuit counts

For the canonical source word and its marked red/blue switch, retain the
actual two active path edges for each colour pair. Gluing an exterior
whose components all meet the four active ports gives circuit counts
`(2,1,2)` before the switch and `(2,2,2)` under the forced branch matchings.
The exterior graphs and their path lengths remain arbitrary.

These are component counts in the literal sewn graphs. Spherical parity,
the source-map transport and the supply of a useful closed component are
separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.L0PathCircuitCount

open GoertzelV24BoundaryEssentialGluing
open GoertzelV24BoundaryEssentialGluing.Multigraph
open BoundarySmallCutViability

def owner : Fin 6 → Fin 4 := ![0,2,3,3,1,0]

/-- Pair indices are red/blue, red/purple and blue/purple. -/
def activePort (after : Bool) : Fin 3 → Fin 4 → Fin 6 :=
  if after then ![![0,3,4,5],![0,1,2,4],![1,2,3,5]]
  else ![![0,3,4,5],![1,2,4,5],![0,1,2,3]]

def activeEdge : Fin 3 → Fin 2 → Fin 3 := ![![1,2],![0,2],![0,1]]

def pathPair (pair : Fin 3) : Multigraph (Fin 4) (Fin 2) where
  fst e := ⟨(activeEdge pair e).val,by omega⟩
  snd e := ⟨(activeEdge pair e).val+1,by omega⟩

def pathPort (after : Bool) (pair : Fin 3) (p : Fin 4) : Fin 4 :=
  owner (activePort after pair p)

def outsideIndex (after : Bool) : Fin 3 → Fin 3 :=
  if after then ![2,2,2] else ![2,2,0]

def pathIndex (after : Bool) : Fin 3 → Fin 3 :=
  if after then ![2,2,2] else ![2,0,0]

private def vertexLabel : Fin 3 → Fin 4 → Fin 2 :=
  ![![0,1,1,1],![0,0,1,1],![0,0,0,1]]

private instance (pair : Fin 3) : DecidableRel (pathPair pair).Step := by
  unfold Step StepAvoiding
  infer_instance

private theorem edge_label : ∀ pair e,
    vertexLabel pair ((pathPair pair).fst e) =
      vertexLabel pair ((pathPair pair).snd e) := by decide +kernel

private theorem path_cases : ∀ pair u v, vertexLabel pair u = vertexLabel pair v →
    u = v ∨ (pathPair pair).Step u v ∨
      ∃ w, (pathPair pair).Step u w ∧ (pathPair pair).Step w v := by decide +kernel

theorem path_reach_iff (pair : Fin 3) (u v : Fin 4) :
    (pathPair pair).Reach u v ↔ vertexLabel pair u = vertexLabel pair v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨e,_,ends⟩ := step
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ih.trans (edge_label pair e)
      · exact ih.trans (edge_label pair e).symm
  · intro equal
    rcases path_cases pair u v equal with rfl | step | ⟨w,first,last⟩
    · exact .refl
    · exact .single step
    · exact (Relation.ReflTransGen.single first).trans (.single last)

private theorem port_label_cases : ∀ after pair p q,
    vertexLabel pair (pathPort after pair p) = vertexLabel pair (pathPort after pair q) ↔
      q = p ∨ q = FourPortCircuitGluing.mate (pathIndex after pair) p := by decide +kernel

theorem path_port_profile (after : Bool) (pair : Fin 3) (p q : Fin 4) :
    (pathPair pair).Reach (pathPort after pair p) (pathPort after pair q) ↔
      q = p ∨ q = FourPortCircuitGluing.mate (pathIndex after pair) p := by
  rw [path_reach_iff]
  exact port_label_cases after pair p q

private theorem every_vertex_port_label : ∀ after pair v,
    ∃ p, vertexLabel pair v = vertexLabel pair (pathPort after pair p) := by decide +kernel

theorem path_visible (after : Bool) (pair : Fin 3) (v : Fin 4) :
    ∃ p, (pathPair pair).Reach v (pathPort after pair p) := by
  obtain ⟨p,hp⟩ := every_vertex_port_label after pair v
  exact ⟨p,(path_reach_iff pair _ _).mpr hp⟩

def expectedCount (after : Bool) (pair : Fin 3) : Nat :=
  if after then 2 else if pair = 1 then 1 else 2

private theorem index_count : ∀ after pair,
    (if outsideIndex after pair = pathIndex after pair then 2 else 1) =
      expectedCount after pair := by decide +kernel

variable {V E : Type*} (H : Multigraph V E) (ports : Fin 4 → V)

/-- The actual sewn graph retains arbitrary exterior paths and the two
literal active path edges. No hidden exterior component is discarded. -/
theorem source_component_count (after : Bool) (pair : Fin 3)
    (visible : ∀ v, ∃ p, H.Reach v (ports p))
    (profile : ∀ p q, H.Reach (ports p) (ports q) ↔
      q = p ∨ q = FourPortCircuitGluing.mate (outsideIndex after pair) p) :
    Nat.card (Quotient (componentSetoid
      (glue H (pathPair pair) ports (pathPort after pair)))) = expectedCount after pair := by
  have count := FourPortCircuitGluing.component_count H (pathPair pair) ports
    (pathPort after pair) (outsideIndex after pair) (pathIndex after pair)
    visible (path_visible after pair) profile (path_port_profile after pair)
  rw [index_count] at count
  exact count

section ThreePairs
variable {V : Type*} {E : Fin 3 → Type*}
  (H : ∀ pair, Multigraph V (E pair)) (ports : Fin 3 → Fin 4 → V)

/-- A transparent exterior has five visible source circuits initially,
but six under the forced post-switch matchings. This is the count to
compare with the independently proved spherical formation parity. -/
theorem three_pair_sum (after : Bool)
    (visible : ∀ pair v, ∃ p, (H pair).Reach v (ports pair p))
    (profile : ∀ pair p q, (H pair).Reach (ports pair p) (ports pair q) ↔
      q = p ∨ q = FourPortCircuitGluing.mate (outsideIndex after pair) p) :
    ∑ pair : Fin 3, Nat.card (Quotient (componentSetoid
      (glue (H pair) (pathPair pair) (ports pair) (pathPort after pair)))) =
        if after then 6 else 5 := by
  calc
    _ = ∑ pair : Fin 3, expectedCount after pair := by
      apply Finset.sum_congr rfl
      intro pair _
      exact source_component_count (H pair) (ports pair) after pair (visible pair) (profile pair)
    _ = _ := by cases after <;> decide +kernel

end ThreePairs
end Mettapedia.GraphTheory.FourColor.L0PathCircuitCount
