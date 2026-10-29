import MettapediaFourColor.FanMiddleGlue
import MettapediaFourColor.GraphRotationRows

/-!
# Exact fan consumers of uniform middle repair

The five one-six fan disks have hub degrees seven through eleven. Their
complete adjacencies, prescribed interior degrees, shared cap triangle and
ordered middle boundary enter one arbitrary-length constructor theorem.
These are geometric input data, not independent colouring certificates.

The vertex order is the ring-first free completion of the fan. The full
ambient fan law additionally needs a proved supply of the conserved middle
domain; that assertion is not assumed to follow from these consumers.
-/

namespace FourColor.FanMiddleNative

open Color SimpleGraph

set_option maxRecDepth 32768

namespace Degree7

def rows : Fin 14 → List (Fin 14) :=
  ![
  [1,8,9,13],
  [0,2,9],
  [1,3,9,10],
  [2,4,10],
  [3,5,10,11],
  [4,6,11,12],
  [5,7,12],
  [6,8,12,13],
  [0,7,13],
  [0,1,2,10,11,12,13],
  [2,3,4,9,11],
  [4,5,9,10,12],
  [5,6,7,9,11,13],
  [0,7,8,9,12]]
def graph : SimpleGraph (Fin 14) where
  Adj i j := j ∈ rows i
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def rotationRows : GraphRotationRows.Rows graph :=
  ⟨rows,by decide +kernel,fun _ _ => Iff.rfl⟩

def vertex : Fin 7 → Option (FanMiddleRepair.built 0).V :=
  ![
  some (some (some (some (0)))),
  some (some (some (some (1)))),
  some (some (some (some (2)))),
  some (some (some (none))),
  some (some (none)),
  some (none),
  none]
def capIndex : Fin 14 → Option (Fin 9) :=
  ![
  some 0,
  some 1,
  some 2,
  none,
  none,
  some 2,
  some 3,
  some 4,
  some 5,
  some 6,
  none,
  none,
  some 7,
  some 8]
def middleIndex : Fin 14 → Option (Option (FanMiddleRepair.built 0).V) :=
  ![
  none,
  none,
  some (vertex 0),
  some (vertex 1),
  some (vertex 2),
  some (vertex 0),
  none,
  none,
  none,
  some (vertex 3),
  some (vertex 4),
  some (vertex 5),
  some (vertex 6),
  none]
def middleBoundary : Fin 3 → Fin 14 := ![
  2,
  3,
  4]

set_option maxHeartbeats 2000000 in
-- Check every vertex, overlap and target edge in this finite geometric cover.
def cover : FanMiddleGlue.Cover graph 0 where
  capIndex := capIndex
  middleIndex := middleIndex
  covered := by decide +kernel
  overlap := by decide +kernel
  edges := by decide +kernel

theorem middle_order : ∀ i, middleIndex (middleBoundary i) =
    some (FanMiddleRepair.origin 0 i) := by decide +kernel
theorem equal_ends : middleIndex 5 = some (FanMiddleRepair.origin 0 0) := by
  decide +kernel
theorem triangle_order : capIndex 9 = some 6 ∧
    middleIndex 9 = some (FanMiddleRepair.hub 0) ∧
    capIndex 12 = some 7 ∧
    middleIndex 12 = some (FanMiddleRepair.six 0) := by decide +kernel

private theorem degree_row (v : Fin 14) : graph.degree v = (rows v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  have h := rotationRows.degree v
  rw [← graph.card_neighborSet_eq_degree] at h
  simpa only [← Nat.card_eq_fintype_card,rotationRows] using h

theorem prescribed_degrees :
    ([9,10,11,12,13] : List (Fin 14)).map (fun v => graph.degree v) =
      [7,5,5,6,5] := by
  simp_rw [degree_row]
  decide +kernel

/-- Complete target repair retains the actual cap and ordered middle. -/
theorem reconstruct (cap : FanCapProjection.graph.Coloring Color)
    {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = 3 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) :
    ∃ C : graph.Coloring Color,
      P (trace (List.ofFn fun i => C (middleBoundary i))) ∧
      (∀ v i, capIndex v = some i → C v = cap i) ∧ C 5 = C 2 := by
  obtain ⟨C,D,property,cap_kept,middle_kept⟩ := cover.reconstruct cap domain closed live
  refine ⟨C,?_,cap_kept,?_⟩
  · have same : (fun i => C (middleBoundary i)) =
        (fun i => D (FanMiddleRepair.origin 0 i)) := by
      funext i
      exact middle_kept _ _ (middle_order i)
    rw [same]
    exact property
  · exact (middle_kept 5 (FanMiddleRepair.origin 0 0) equal_ends).trans
      (middle_kept 2 (FanMiddleRepair.origin 0 0) (by decide +kernel)).symm

end Degree7

namespace Degree8

def rows : Fin 16 → List (Fin 16) :=
  ![
  [1,9,10,15],
  [0,2,10],
  [1,3,10,11],
  [2,4,11],
  [3,5,11,12],
  [4,6,12,13],
  [5,7,13,14],
  [6,8,14],
  [7,9,14,15],
  [0,8,15],
  [0,1,2,11,12,13,14,15],
  [2,3,4,10,12],
  [4,5,10,11,13],
  [5,6,10,12,14],
  [6,7,8,10,13,15],
  [0,8,9,10,14]]
def graph : SimpleGraph (Fin 16) where
  Adj i j := j ∈ rows i
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def rotationRows : GraphRotationRows.Rows graph :=
  ⟨rows,by decide +kernel,fun _ _ => Iff.rfl⟩

def vertex : Fin 9 → Option (FanMiddleRepair.built 1).V :=
  ![
  some (some (some (some (some (0))))),
  some (some (some (some (some (1))))),
  some (some (some (some (some (2))))),
  some (some (some (some (some (3))))),
  some (some (some (some (none)))),
  some (some (some (none))),
  some (some (none)),
  some (none),
  none]
def capIndex : Fin 16 → Option (Fin 9) :=
  ![
  some 0,
  some 1,
  some 2,
  none,
  none,
  none,
  some 2,
  some 3,
  some 4,
  some 5,
  some 6,
  none,
  none,
  none,
  some 7,
  some 8]
def middleIndex : Fin 16 → Option (Option (FanMiddleRepair.built 1).V) :=
  ![
  none,
  none,
  some (vertex 0),
  some (vertex 1),
  some (vertex 2),
  some (vertex 3),
  some (vertex 0),
  none,
  none,
  none,
  some (vertex 4),
  some (vertex 5),
  some (vertex 6),
  some (vertex 7),
  some (vertex 8),
  none]
def middleBoundary : Fin 4 → Fin 16 := ![
  2,
  3,
  4,
  5]

set_option maxHeartbeats 2000000 in
-- Check every vertex, overlap and target edge in this finite geometric cover.
def cover : FanMiddleGlue.Cover graph 1 where
  capIndex := capIndex
  middleIndex := middleIndex
  covered := by decide +kernel
  overlap := by decide +kernel
  edges := by decide +kernel

theorem middle_order : ∀ i, middleIndex (middleBoundary i) =
    some (FanMiddleRepair.origin 1 i) := by decide +kernel
theorem equal_ends : middleIndex 6 = some (FanMiddleRepair.origin 1 0) := by
  decide +kernel
theorem triangle_order : capIndex 10 = some 6 ∧
    middleIndex 10 = some (FanMiddleRepair.hub 1) ∧
    capIndex 14 = some 7 ∧
    middleIndex 14 = some (FanMiddleRepair.six 1) := by decide +kernel

private theorem degree_row (v : Fin 16) : graph.degree v = (rows v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  have h := rotationRows.degree v
  rw [← graph.card_neighborSet_eq_degree] at h
  simpa only [← Nat.card_eq_fintype_card,rotationRows] using h

theorem prescribed_degrees :
    ([10,11,12,13,14,15] : List (Fin 16)).map (fun v => graph.degree v) =
      [8,5,5,5,6,5] := by
  simp_rw [degree_row]
  decide +kernel

/-- Complete target repair retains the actual cap and ordered middle. -/
theorem reconstruct (cap : FanCapProjection.graph.Coloring Color)
    {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = 4 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) :
    ∃ C : graph.Coloring Color,
      P (trace (List.ofFn fun i => C (middleBoundary i))) ∧
      (∀ v i, capIndex v = some i → C v = cap i) ∧ C 6 = C 2 := by
  obtain ⟨C,D,property,cap_kept,middle_kept⟩ := cover.reconstruct cap domain closed live
  refine ⟨C,?_,cap_kept,?_⟩
  · have same : (fun i => C (middleBoundary i)) =
        (fun i => D (FanMiddleRepair.origin 1 i)) := by
      funext i
      exact middle_kept _ _ (middle_order i)
    rw [same]
    exact property
  · exact (middle_kept 6 (FanMiddleRepair.origin 1 0) equal_ends).trans
      (middle_kept 2 (FanMiddleRepair.origin 1 0) (by decide +kernel)).symm

end Degree8

namespace Degree9

def rows : Fin 18 → List (Fin 18) :=
  ![
  [1,10,11,17],
  [0,2,11],
  [1,3,11,12],
  [2,4,12],
  [3,5,12,13],
  [4,6,13,14],
  [5,7,14,15],
  [6,8,15,16],
  [7,9,16],
  [8,10,16,17],
  [0,9,17],
  [0,1,2,12,13,14,15,16,17],
  [2,3,4,11,13],
  [4,5,11,12,14],
  [5,6,11,13,15],
  [6,7,11,14,16],
  [7,8,9,11,15,17],
  [0,9,10,11,16]]
def graph : SimpleGraph (Fin 18) where
  Adj i j := j ∈ rows i
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def rotationRows : GraphRotationRows.Rows graph :=
  ⟨rows,by decide +kernel,fun _ _ => Iff.rfl⟩

def vertex : Fin 11 → Option (FanMiddleRepair.built 2).V :=
  ![
  some (some (some (some (some (some (0)))))),
  some (some (some (some (some (some (1)))))),
  some (some (some (some (some (some (2)))))),
  some (some (some (some (some (some (3)))))),
  some (some (some (some (some (some (4)))))),
  some (some (some (some (some (none))))),
  some (some (some (some (none)))),
  some (some (some (none))),
  some (some (none)),
  some (none),
  none]
def capIndex : Fin 18 → Option (Fin 9) :=
  ![
  some 0,
  some 1,
  some 2,
  none,
  none,
  none,
  none,
  some 2,
  some 3,
  some 4,
  some 5,
  some 6,
  none,
  none,
  none,
  none,
  some 7,
  some 8]
def middleIndex : Fin 18 → Option (Option (FanMiddleRepair.built 2).V) :=
  ![
  none,
  none,
  some (vertex 0),
  some (vertex 1),
  some (vertex 2),
  some (vertex 3),
  some (vertex 4),
  some (vertex 0),
  none,
  none,
  none,
  some (vertex 5),
  some (vertex 6),
  some (vertex 7),
  some (vertex 8),
  some (vertex 9),
  some (vertex 10),
  none]
def middleBoundary : Fin 5 → Fin 18 := ![
  2,
  3,
  4,
  5,
  6]

set_option maxHeartbeats 2000000 in
-- Check every vertex, overlap and target edge in this finite geometric cover.
def cover : FanMiddleGlue.Cover graph 2 where
  capIndex := capIndex
  middleIndex := middleIndex
  covered := by decide +kernel
  overlap := by decide +kernel
  edges := by decide +kernel

theorem middle_order : ∀ i, middleIndex (middleBoundary i) =
    some (FanMiddleRepair.origin 2 i) := by decide +kernel
theorem equal_ends : middleIndex 7 = some (FanMiddleRepair.origin 2 0) := by
  decide +kernel
theorem triangle_order : capIndex 11 = some 6 ∧
    middleIndex 11 = some (FanMiddleRepair.hub 2) ∧
    capIndex 16 = some 7 ∧
    middleIndex 16 = some (FanMiddleRepair.six 2) := by decide +kernel

private theorem degree_row (v : Fin 18) : graph.degree v = (rows v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  have h := rotationRows.degree v
  rw [← graph.card_neighborSet_eq_degree] at h
  simpa only [← Nat.card_eq_fintype_card,rotationRows] using h

theorem prescribed_degrees :
    ([11,12,13,14,15,16,17] : List (Fin 18)).map (fun v => graph.degree v) =
      [9,5,5,5,5,6,5] := by
  simp_rw [degree_row]
  decide +kernel

/-- Complete target repair retains the actual cap and ordered middle. -/
theorem reconstruct (cap : FanCapProjection.graph.Coloring Color)
    {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = 5 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) :
    ∃ C : graph.Coloring Color,
      P (trace (List.ofFn fun i => C (middleBoundary i))) ∧
      (∀ v i, capIndex v = some i → C v = cap i) ∧ C 7 = C 2 := by
  obtain ⟨C,D,property,cap_kept,middle_kept⟩ := cover.reconstruct cap domain closed live
  refine ⟨C,?_,cap_kept,?_⟩
  · have same : (fun i => C (middleBoundary i)) =
        (fun i => D (FanMiddleRepair.origin 2 i)) := by
      funext i
      exact middle_kept _ _ (middle_order i)
    rw [same]
    exact property
  · exact (middle_kept 7 (FanMiddleRepair.origin 2 0) equal_ends).trans
      (middle_kept 2 (FanMiddleRepair.origin 2 0) (by decide +kernel)).symm

end Degree9

namespace Degree10

def rows : Fin 20 → List (Fin 20) :=
  ![
  [1,11,12,19],
  [0,2,12],
  [1,3,12,13],
  [2,4,13],
  [3,5,13,14],
  [4,6,14,15],
  [5,7,15,16],
  [6,8,16,17],
  [7,9,17,18],
  [8,10,18],
  [9,11,18,19],
  [0,10,19],
  [0,1,2,13,14,15,16,17,18,19],
  [2,3,4,12,14],
  [4,5,12,13,15],
  [5,6,12,14,16],
  [6,7,12,15,17],
  [7,8,12,16,18],
  [8,9,10,12,17,19],
  [0,10,11,12,18]]
def graph : SimpleGraph (Fin 20) where
  Adj i j := j ∈ rows i
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def rotationRows : GraphRotationRows.Rows graph :=
  ⟨rows,by decide +kernel,fun _ _ => Iff.rfl⟩

def vertex : Fin 13 → Option (FanMiddleRepair.built 3).V :=
  ![
  some (some (some (some (some (some (some (0))))))),
  some (some (some (some (some (some (some (1))))))),
  some (some (some (some (some (some (some (2))))))),
  some (some (some (some (some (some (some (3))))))),
  some (some (some (some (some (some (some (4))))))),
  some (some (some (some (some (some (some (5))))))),
  some (some (some (some (some (some (none)))))),
  some (some (some (some (some (none))))),
  some (some (some (some (none)))),
  some (some (some (none))),
  some (some (none)),
  some (none),
  none]
def capIndex : Fin 20 → Option (Fin 9) :=
  ![
  some 0,
  some 1,
  some 2,
  none,
  none,
  none,
  none,
  none,
  some 2,
  some 3,
  some 4,
  some 5,
  some 6,
  none,
  none,
  none,
  none,
  none,
  some 7,
  some 8]
def middleIndex : Fin 20 → Option (Option (FanMiddleRepair.built 3).V) :=
  ![
  none,
  none,
  some (vertex 0),
  some (vertex 1),
  some (vertex 2),
  some (vertex 3),
  some (vertex 4),
  some (vertex 5),
  some (vertex 0),
  none,
  none,
  none,
  some (vertex 6),
  some (vertex 7),
  some (vertex 8),
  some (vertex 9),
  some (vertex 10),
  some (vertex 11),
  some (vertex 12),
  none]
def middleBoundary : Fin 6 → Fin 20 := ![
  2,
  3,
  4,
  5,
  6,
  7]

set_option maxHeartbeats 2000000 in
-- Check every vertex, overlap and target edge in this finite geometric cover.
def cover : FanMiddleGlue.Cover graph 3 where
  capIndex := capIndex
  middleIndex := middleIndex
  covered := by decide +kernel
  overlap := by decide +kernel
  edges := by decide +kernel

theorem middle_order : ∀ i, middleIndex (middleBoundary i) =
    some (FanMiddleRepair.origin 3 i) := by decide +kernel
theorem equal_ends : middleIndex 8 = some (FanMiddleRepair.origin 3 0) := by
  decide +kernel
theorem triangle_order : capIndex 12 = some 6 ∧
    middleIndex 12 = some (FanMiddleRepair.hub 3) ∧
    capIndex 18 = some 7 ∧
    middleIndex 18 = some (FanMiddleRepair.six 3) := by decide +kernel

private theorem degree_row (v : Fin 20) : graph.degree v = (rows v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  have h := rotationRows.degree v
  rw [← graph.card_neighborSet_eq_degree] at h
  simpa only [← Nat.card_eq_fintype_card,rotationRows] using h

theorem prescribed_degrees :
    ([12,13,14,15,16,17,18,19] : List (Fin 20)).map (fun v => graph.degree v) =
      [10,5,5,5,5,5,6,5] := by
  simp_rw [degree_row]
  decide +kernel

/-- Complete target repair retains the actual cap and ordered middle. -/
theorem reconstruct (cap : FanCapProjection.graph.Coloring Color)
    {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = 6 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) :
    ∃ C : graph.Coloring Color,
      P (trace (List.ofFn fun i => C (middleBoundary i))) ∧
      (∀ v i, capIndex v = some i → C v = cap i) ∧ C 8 = C 2 := by
  obtain ⟨C,D,property,cap_kept,middle_kept⟩ := cover.reconstruct cap domain closed live
  refine ⟨C,?_,cap_kept,?_⟩
  · have same : (fun i => C (middleBoundary i)) =
        (fun i => D (FanMiddleRepair.origin 3 i)) := by
      funext i
      exact middle_kept _ _ (middle_order i)
    rw [same]
    exact property
  · exact (middle_kept 8 (FanMiddleRepair.origin 3 0) equal_ends).trans
      (middle_kept 2 (FanMiddleRepair.origin 3 0) (by decide +kernel)).symm

end Degree10

namespace Degree11

def rows : Fin 22 → List (Fin 22) :=
  ![
  [1,12,13,21],
  [0,2,13],
  [1,3,13,14],
  [2,4,14],
  [3,5,14,15],
  [4,6,15,16],
  [5,7,16,17],
  [6,8,17,18],
  [7,9,18,19],
  [8,10,19,20],
  [9,11,20],
  [10,12,20,21],
  [0,11,21],
  [0,1,2,14,15,16,17,18,19,20,21],
  [2,3,4,13,15],
  [4,5,13,14,16],
  [5,6,13,15,17],
  [6,7,13,16,18],
  [7,8,13,17,19],
  [8,9,13,18,20],
  [9,10,11,13,19,21],
  [0,11,12,13,20]]
def graph : SimpleGraph (Fin 22) where
  Adj i j := j ∈ rows i
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def rotationRows : GraphRotationRows.Rows graph :=
  ⟨rows,by decide +kernel,fun _ _ => Iff.rfl⟩

def vertex : Fin 15 → Option (FanMiddleRepair.built 4).V :=
  ![
  some (some (some (some (some (some (some (some (0)))))))),
  some (some (some (some (some (some (some (some (1)))))))),
  some (some (some (some (some (some (some (some (2)))))))),
  some (some (some (some (some (some (some (some (3)))))))),
  some (some (some (some (some (some (some (some (4)))))))),
  some (some (some (some (some (some (some (some (5)))))))),
  some (some (some (some (some (some (some (some (6)))))))),
  some (some (some (some (some (some (some (none))))))),
  some (some (some (some (some (some (none)))))),
  some (some (some (some (some (none))))),
  some (some (some (some (none)))),
  some (some (some (none))),
  some (some (none)),
  some (none),
  none]
def capIndex : Fin 22 → Option (Fin 9) :=
  ![
  some 0,
  some 1,
  some 2,
  none,
  none,
  none,
  none,
  none,
  none,
  some 2,
  some 3,
  some 4,
  some 5,
  some 6,
  none,
  none,
  none,
  none,
  none,
  none,
  some 7,
  some 8]
def middleIndex : Fin 22 → Option (Option (FanMiddleRepair.built 4).V) :=
  ![
  none,
  none,
  some (vertex 0),
  some (vertex 1),
  some (vertex 2),
  some (vertex 3),
  some (vertex 4),
  some (vertex 5),
  some (vertex 6),
  some (vertex 0),
  none,
  none,
  none,
  some (vertex 7),
  some (vertex 8),
  some (vertex 9),
  some (vertex 10),
  some (vertex 11),
  some (vertex 12),
  some (vertex 13),
  some (vertex 14),
  none]
def middleBoundary : Fin 7 → Fin 22 := ![
  2,
  3,
  4,
  5,
  6,
  7,
  8]

set_option maxHeartbeats 2000000 in
-- Check every vertex, overlap and target edge in this finite geometric cover.
def cover : FanMiddleGlue.Cover graph 4 where
  capIndex := capIndex
  middleIndex := middleIndex
  covered := by decide +kernel
  overlap := by decide +kernel
  edges := by decide +kernel

theorem middle_order : ∀ i, middleIndex (middleBoundary i) =
    some (FanMiddleRepair.origin 4 i) := by decide +kernel
theorem equal_ends : middleIndex 9 = some (FanMiddleRepair.origin 4 0) := by
  decide +kernel
theorem triangle_order : capIndex 13 = some 6 ∧
    middleIndex 13 = some (FanMiddleRepair.hub 4) ∧
    capIndex 20 = some 7 ∧
    middleIndex 20 = some (FanMiddleRepair.six 4) := by decide +kernel

private theorem degree_row (v : Fin 22) : graph.degree v = (rows v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  have h := rotationRows.degree v
  rw [← graph.card_neighborSet_eq_degree] at h
  simpa only [← Nat.card_eq_fintype_card,rotationRows] using h

theorem prescribed_degrees :
    ([13,14,15,16,17,18,19,20,21] : List (Fin 22)).map (fun v => graph.degree v) =
      [11,5,5,5,5,5,5,6,5] := by
  simp_rw [degree_row]
  decide +kernel

/-- Complete target repair retains the actual cap and ordered middle. -/
theorem reconstruct (cap : FanCapProjection.graph.Coloring Color)
    {P : List Color → Prop}
    (domain : ∀ et, P et → et.length = 7 ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) :
    ∃ C : graph.Coloring Color,
      P (trace (List.ofFn fun i => C (middleBoundary i))) ∧
      (∀ v i, capIndex v = some i → C v = cap i) ∧ C 9 = C 2 := by
  obtain ⟨C,D,property,cap_kept,middle_kept⟩ := cover.reconstruct cap domain closed live
  refine ⟨C,?_,cap_kept,?_⟩
  · have same : (fun i => C (middleBoundary i)) =
        (fun i => D (FanMiddleRepair.origin 4 i)) := by
      funext i
      exact middle_kept _ _ (middle_order i)
    rw [same]
    exact property
  · exact (middle_kept 9 (FanMiddleRepair.origin 4 0) equal_ends).trans
      (middle_kept 2 (FanMiddleRepair.origin 4 0) (by decide +kernel)).symm

end Degree11

end FourColor.FanMiddleNative
