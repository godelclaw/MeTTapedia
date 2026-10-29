import MettapediaFourColor.BoundaryTriangleContractRepair

/-!
# The retained triangle of a contracted fan

A fan source retains a proper triangle consisting of the hub, the six-petal
and the last five-petal. When the two ends of the middle boundary path have
the same colour, the same complete assignment colours the nine-vertex disk
whose three interior vertices all have degree five. The ordered six-edge
observation is read from that single field.

This is an obstruction-exclusion law for actual sources. It does not prove
that the terminal fan obstruction is contained in the proposed cap relation.
-/

namespace FourColor.FanCapProjection

open Color SimpleGraph KempeBoundarySplit BoundaryTriangleContractRepair

def rows : Fin 9 → List (Fin 9) :=
  ![[1,5,6,8],[0,2,6],[1,3,6,7],[2,4,7],[3,5,7,8],
    [0,4,8],[0,1,2,7,8],[2,3,4,6,8],[0,4,5,6,7]]

def graph : SimpleGraph (Fin 9) where
  Adj i j := j ∈ rows i
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def ring : List (Fin 9) := [0,1,2,3,4,5]

/-- Only two cap edges use the far copy of boundary vertex two. -/
def endpoint {V : Type*} (atVertex : Fin 9 → V) (far : V) (i j : Fin 9) : V :=
  if i = 2 ∧ (j = 3 ∨ j = 7) then far else atVertex i

/-- An exact source interpretation, including every cap edge and its mark. -/
structure Seed {V : Type*} (G : SimpleGraph V) (marked : V → V → Prop) where
  atVertex : Fin 9 → V
  far : V
  edges : ∀ i j, graph.Adj i j →
    G.Adj (endpoint atVertex far i j) (endpoint atVertex far j i) ∧
      ¬ marked (endpoint atVertex far i j) (endpoint atVertex far j i)

variable {V : Type*} {G : SimpleGraph V} {marked : V → V → Prop}

def boundary (s : Seed G marked) : List V := ring.map s.atVertex

def fullBoundary (s : Seed G marked) (middle : List V) : List V :=
  s.atVertex 0 :: s.atVertex 1 :: s.atVertex 2 ::
    (middle ++ [s.far,s.atVertex 3,s.atVertex 4,s.atVertex 5])

def middleTrace (s : Seed G marked) (middle : List V) (k : V → Color) : List Color :=
  partialTrace (k (s.atVertex 2) :: middle.map k ++ [k s.far])

private theorem split_path (a b : Color) (xs ys : List Color) :
    pairmap (· + ·) a (xs ++ b :: ys) =
      pairmap (· + ·) a (xs ++ [b]) ++ pairmap (· + ·) b ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,pairmap_cons,ih]

/-- The exact edge word splits into the two-edge cap, the whole middle path,
and the four-edge cap. Both end observations use one common vertex field. -/
theorem word_decomposition (s : Seed G marked) (middle : List V) (k : V → Color) :
    trace ((fullBoundary s middle).map k) =
      [k (s.atVertex 0) + k (s.atVertex 1),k (s.atVertex 1) + k (s.atVertex 2)] ++
      middleTrace s middle k ++
      [k s.far + k (s.atVertex 3),k (s.atVertex 3) + k (s.atVertex 4),
       k (s.atVertex 4) + k (s.atVertex 5),k (s.atVertex 5) + k (s.atVertex 0)] := by
  simp only [fullBoundary,List.map_cons,List.map_append,List.map_nil,trace_cons,
    List.cons_append,List.nil_append,List.append_assoc,pairmap_cons]
  rw [split_path]
  rfl

def capWord (et : List Color) : List Color := et.take 2 ++ et.drop (et.length - 4)

/-- No middle edge is silently retained or reordered by the cap observation. -/
theorem cap_word (s : Seed G marked) (middle : List V) (k : V → Color)
    (gap : k (s.atVertex 2) = k s.far) :
    capWord (trace ((fullBoundary s middle).map k)) = trace ((boundary s).map k) := by
  rw [word_decomposition]
  have length : (middleTrace s middle k).length = middle.length + 1 := by
    simp [middleTrace,partialTrace]
  simp [capWord,length,boundary,ring,trace_cons,← gap]

/-- The middle sum is the actual difference between the two endpoint colours. -/
theorem middle_sum (s : Seed G marked) (middle : List V) (k : V → Color) :
    (middleTrace s middle k).sum = k (s.atVertex 2) + k s.far := by
  simp [middleTrace,partialTrace,sum_pairmap]

theorem zero_gap_iff (s : Seed G marked) (middle : List V) (k : V → Color) :
    (middleTrace s middle k).sum = 0 ↔ k (s.atVertex 2) = k s.far := by
  rw [middle_sum,Color.add_eq_zero_iff]

private theorem endpoint_colour (s : Seed G marked) (k : V → Color)
    (gap : k (s.atVertex 2) = k s.far) (i j : Fin 9) :
    k (endpoint s.atVertex s.far i j) = k (s.atVertex i) := by
  unfold endpoint
  split
  · rename_i h
    rw [h.1]
    exact gap.symm
  · rfl

/-- Reconstruct one entire cap colouring from the same complete source. -/
def project (s : Seed G marked) (k : Assignment G marked)
    (gap : k.val (s.atVertex 2) = k.val s.far) : graph.Coloring Color :=
  ⟨k.val ∘ s.atVertex, by
    intro i j edge
    obtain ⟨adj,off⟩ := s.edges i j edge
    change k.val (s.atVertex i) ≠ k.val (s.atVertex j)
    rw [← endpoint_colour s k.val gap i j,← endpoint_colour s k.val gap j i]
    exact fun eq => off ((k.property _ _ adj).mp eq)⟩

/-- The ordered six-edge trace retains the reconstructed colouring witness. -/
theorem source_cap (s : Seed G marked) (middle : List V) (k : Assignment G marked)
    (zero : (middleTrace s middle k.val).sum = 0) :
    GraphTrace graph ring (trace ((boundary s).map k.val)) := by
  refine ⟨project s k ((zero_gap_iff s middle k.val).mp zero),?_⟩
  simp only [boundary,List.map_map]
  rfl

/-- Every actual source avoids the proposed zero-gap noncolourable-cap relation.
The containment of a fan's terminal bad set in this relation is not assumed. -/
theorem source_avoids (s : Seed G marked) (middle : List V) (k : Assignment G marked) :
    ¬ ((middleTrace s middle k.val).sum = 0 ∧
      ¬ GraphTrace graph ring (trace ((boundary s).map k.val))) := by
  rintro ⟨zero,bad⟩
  exact bad (source_cap s middle k zero)

/-- All three retained interior vertices of the small disk have degree five. -/
theorem interior_degrees :
    ([6,7,8] : List (Fin 9)).map (fun i => graph.degree i) = [5,5,5] := by
  decide +kernel

end FourColor.FanCapProjection
