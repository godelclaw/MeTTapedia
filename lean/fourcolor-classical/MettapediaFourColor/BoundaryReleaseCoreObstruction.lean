import Mathlib.Tactic

/-!
# A finite obstruction to forced boundary release

The constraints come from actual paths of length one, two and three
across a region boundary. Four cases and neighbour support prove that
their complete joint relation is empty. No assignment search is replayed.
The occurrence and minimum-region computation on the accompanying
spherical example are independently checked programs, not this theorem.
-/

namespace FourColor.BoundaryReleaseCoreObstruction

abbrev Vertex := Fin 20
abbrev Colour := Fin 4
abbrev Constraint := Vertex × Colour × Vertex × Colour

def constraints : List Constraint := [
  (0,0,1,0), (0,0,1,1), (0,0,1,3), (0,1,1,1), (0,1,1,2),
  (0,1,1,3), (0,2,1,2), (0,3,1,0), (0,3,1,1), (0,3,1,3),
  (2,0,1,0), (2,0,1,2), (2,1,1,0), (2,1,1,1), (2,1,1,3),
  (2,2,1,1), (2,2,1,2), (2,2,1,3), (2,3,1,1), (2,3,1,2),
  (2,3,1,3), (3,0,2,0), (3,0,2,2), (3,0,2,3), (3,1,2,0),
  (3,1,2,1), (3,2,1,1), (3,2,2,1), (3,2,2,2), (3,2,2,3),
  (3,3,2,0), (3,3,2,2), (3,3,2,3), (4,0,0,0), (4,0,0,3),
  (4,0,1,1), (4,0,1,3), (4,1,5,0), (4,1,5,1), (4,1,5,2),
  (4,1,5,3), (4,2,0,2), (4,3,0,0), (4,3,0,3), (5,0,12,1),
  (5,2,4,1), (5,2,4,2), (5,3,12,1), (6,0,5,0), (6,0,5,1),
  (6,0,5,2), (6,0,5,3), (6,1,5,1), (6,2,5,0), (6,2,5,1),
  (6,2,5,2), (6,2,5,3), (6,3,7,0), (6,3,7,2), (6,3,7,3),
  (7,1,8,0), (7,1,8,1), (7,1,8,2), (7,1,8,3), (10,0,9,0),
  (10,0,9,1), (10,0,9,2), (10,0,9,3), (11,1,4,3), (11,3,10,1),
  (11,3,10,2), (11,3,10,3), (12,0,0,0), (12,0,0,1), (12,0,0,3),
  (12,0,11,0), (12,0,11,2), (12,1,4,1), (12,1,4,3), (12,2,0,0),
  (12,2,0,2), (12,2,4,2), (12,3,0,0), (12,3,0,3), (12,3,4,1),
  (12,3,4,3), (14,1,13,0), (14,1,13,1), (14,1,13,2), (14,1,13,3),
  (15,0,14,0), (15,0,14,1), (15,0,14,2), (15,0,14,3), (15,2,14,0),
  (15,2,14,1), (15,2,14,2), (15,2,14,3), (15,3,14,0), (15,3,14,2),
  (15,3,14,3), (16,0,19,0), (16,0,19,2), (16,0,19,3), (16,1,15,1),
  (16,2,17,0), (16,2,17,2), (16,2,17,3), (16,3,17,1), (16,3,17,2),
  (16,3,17,3), (17,0,3,1), (17,1,18,1), (17,1,18,2), (18,0,3,1),
  (18,3,3,1), (19,1,17,2), (19,1,17,3)
]

def Admitted (f : Vertex → Colour) : Prop :=
  ∀ q ∈ constraints, ¬(f q.1 = q.2.1 ∧ f q.2.2.1 = q.2.2.2)

private theorem palette (x : Colour) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide +kernel

private theorem empty (x : Colour)
    (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) : False := by
  rcases palette x with h | h | h | h
  · exact h0 h
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-- The specified joint boundary relation is empty. -/
theorem no_field (f : Vertex → Colour) (valid : Admitted f) : False := by
  have b0 : ¬(f 0 = 0 ∧ f 1 = 0) := valid (0,0,1,0) (by decide +kernel)
  have b1 : ¬(f 0 = 0 ∧ f 1 = 1) := valid (0,0,1,1) (by decide +kernel)
  have b2 : ¬(f 0 = 0 ∧ f 1 = 3) := valid (0,0,1,3) (by decide +kernel)
  have b3 : ¬(f 0 = 1 ∧ f 1 = 1) := valid (0,1,1,1) (by decide +kernel)
  have b4 : ¬(f 0 = 1 ∧ f 1 = 2) := valid (0,1,1,2) (by decide +kernel)
  have b5 : ¬(f 0 = 1 ∧ f 1 = 3) := valid (0,1,1,3) (by decide +kernel)
  have b6 : ¬(f 0 = 2 ∧ f 1 = 2) := valid (0,2,1,2) (by decide +kernel)
  have b7 : ¬(f 0 = 3 ∧ f 1 = 0) := valid (0,3,1,0) (by decide +kernel)
  have b8 : ¬(f 0 = 3 ∧ f 1 = 1) := valid (0,3,1,1) (by decide +kernel)
  have b9 : ¬(f 0 = 3 ∧ f 1 = 3) := valid (0,3,1,3) (by decide +kernel)
  have b10 : ¬(f 2 = 0 ∧ f 1 = 0) := valid (2,0,1,0) (by decide +kernel)
  have b11 : ¬(f 2 = 0 ∧ f 1 = 2) := valid (2,0,1,2) (by decide +kernel)
  have b12 : ¬(f 2 = 1 ∧ f 1 = 0) := valid (2,1,1,0) (by decide +kernel)
  have b13 : ¬(f 2 = 1 ∧ f 1 = 1) := valid (2,1,1,1) (by decide +kernel)
  have b14 : ¬(f 2 = 1 ∧ f 1 = 3) := valid (2,1,1,3) (by decide +kernel)
  have b15 : ¬(f 2 = 2 ∧ f 1 = 1) := valid (2,2,1,1) (by decide +kernel)
  have b16 : ¬(f 2 = 2 ∧ f 1 = 2) := valid (2,2,1,2) (by decide +kernel)
  have b17 : ¬(f 2 = 2 ∧ f 1 = 3) := valid (2,2,1,3) (by decide +kernel)
  have b18 : ¬(f 2 = 3 ∧ f 1 = 1) := valid (2,3,1,1) (by decide +kernel)
  have b19 : ¬(f 2 = 3 ∧ f 1 = 2) := valid (2,3,1,2) (by decide +kernel)
  have b20 : ¬(f 2 = 3 ∧ f 1 = 3) := valid (2,3,1,3) (by decide +kernel)
  have b21 : ¬(f 3 = 0 ∧ f 2 = 0) := valid (3,0,2,0) (by decide +kernel)
  have b22 : ¬(f 3 = 0 ∧ f 2 = 2) := valid (3,0,2,2) (by decide +kernel)
  have b23 : ¬(f 3 = 0 ∧ f 2 = 3) := valid (3,0,2,3) (by decide +kernel)
  have b24 : ¬(f 3 = 1 ∧ f 2 = 0) := valid (3,1,2,0) (by decide +kernel)
  have b25 : ¬(f 3 = 1 ∧ f 2 = 1) := valid (3,1,2,1) (by decide +kernel)
  have b26 : ¬(f 3 = 2 ∧ f 1 = 1) := valid (3,2,1,1) (by decide +kernel)
  have b27 : ¬(f 3 = 2 ∧ f 2 = 1) := valid (3,2,2,1) (by decide +kernel)
  have b28 : ¬(f 3 = 2 ∧ f 2 = 2) := valid (3,2,2,2) (by decide +kernel)
  have b29 : ¬(f 3 = 2 ∧ f 2 = 3) := valid (3,2,2,3) (by decide +kernel)
  have b30 : ¬(f 3 = 3 ∧ f 2 = 0) := valid (3,3,2,0) (by decide +kernel)
  have b31 : ¬(f 3 = 3 ∧ f 2 = 2) := valid (3,3,2,2) (by decide +kernel)
  have b32 : ¬(f 3 = 3 ∧ f 2 = 3) := valid (3,3,2,3) (by decide +kernel)
  have b33 : ¬(f 4 = 0 ∧ f 0 = 0) := valid (4,0,0,0) (by decide +kernel)
  have b34 : ¬(f 4 = 0 ∧ f 0 = 3) := valid (4,0,0,3) (by decide +kernel)
  have b35 : ¬(f 4 = 0 ∧ f 1 = 1) := valid (4,0,1,1) (by decide +kernel)
  have b36 : ¬(f 4 = 0 ∧ f 1 = 3) := valid (4,0,1,3) (by decide +kernel)
  have b37 : ¬(f 4 = 1 ∧ f 5 = 0) := valid (4,1,5,0) (by decide +kernel)
  have b38 : ¬(f 4 = 1 ∧ f 5 = 1) := valid (4,1,5,1) (by decide +kernel)
  have b39 : ¬(f 4 = 1 ∧ f 5 = 2) := valid (4,1,5,2) (by decide +kernel)
  have b40 : ¬(f 4 = 1 ∧ f 5 = 3) := valid (4,1,5,3) (by decide +kernel)
  have b41 : ¬(f 4 = 2 ∧ f 0 = 2) := valid (4,2,0,2) (by decide +kernel)
  have b42 : ¬(f 4 = 3 ∧ f 0 = 0) := valid (4,3,0,0) (by decide +kernel)
  have b43 : ¬(f 4 = 3 ∧ f 0 = 3) := valid (4,3,0,3) (by decide +kernel)
  have b44 : ¬(f 5 = 0 ∧ f 12 = 1) := valid (5,0,12,1) (by decide +kernel)
  have b45 : ¬(f 5 = 2 ∧ f 4 = 1) := valid (5,2,4,1) (by decide +kernel)
  have b46 : ¬(f 5 = 2 ∧ f 4 = 2) := valid (5,2,4,2) (by decide +kernel)
  have b47 : ¬(f 5 = 3 ∧ f 12 = 1) := valid (5,3,12,1) (by decide +kernel)
  have b48 : ¬(f 6 = 0 ∧ f 5 = 0) := valid (6,0,5,0) (by decide +kernel)
  have b49 : ¬(f 6 = 0 ∧ f 5 = 1) := valid (6,0,5,1) (by decide +kernel)
  have b50 : ¬(f 6 = 0 ∧ f 5 = 2) := valid (6,0,5,2) (by decide +kernel)
  have b51 : ¬(f 6 = 0 ∧ f 5 = 3) := valid (6,0,5,3) (by decide +kernel)
  have b52 : ¬(f 6 = 1 ∧ f 5 = 1) := valid (6,1,5,1) (by decide +kernel)
  have b53 : ¬(f 6 = 2 ∧ f 5 = 0) := valid (6,2,5,0) (by decide +kernel)
  have b54 : ¬(f 6 = 2 ∧ f 5 = 1) := valid (6,2,5,1) (by decide +kernel)
  have b55 : ¬(f 6 = 2 ∧ f 5 = 2) := valid (6,2,5,2) (by decide +kernel)
  have b56 : ¬(f 6 = 2 ∧ f 5 = 3) := valid (6,2,5,3) (by decide +kernel)
  have b57 : ¬(f 6 = 3 ∧ f 7 = 0) := valid (6,3,7,0) (by decide +kernel)
  have b58 : ¬(f 6 = 3 ∧ f 7 = 2) := valid (6,3,7,2) (by decide +kernel)
  have b59 : ¬(f 6 = 3 ∧ f 7 = 3) := valid (6,3,7,3) (by decide +kernel)
  have b60 : ¬(f 7 = 1 ∧ f 8 = 0) := valid (7,1,8,0) (by decide +kernel)
  have b61 : ¬(f 7 = 1 ∧ f 8 = 1) := valid (7,1,8,1) (by decide +kernel)
  have b62 : ¬(f 7 = 1 ∧ f 8 = 2) := valid (7,1,8,2) (by decide +kernel)
  have b63 : ¬(f 7 = 1 ∧ f 8 = 3) := valid (7,1,8,3) (by decide +kernel)
  have b64 : ¬(f 10 = 0 ∧ f 9 = 0) := valid (10,0,9,0) (by decide +kernel)
  have b65 : ¬(f 10 = 0 ∧ f 9 = 1) := valid (10,0,9,1) (by decide +kernel)
  have b66 : ¬(f 10 = 0 ∧ f 9 = 2) := valid (10,0,9,2) (by decide +kernel)
  have b67 : ¬(f 10 = 0 ∧ f 9 = 3) := valid (10,0,9,3) (by decide +kernel)
  have b68 : ¬(f 11 = 1 ∧ f 4 = 3) := valid (11,1,4,3) (by decide +kernel)
  have b69 : ¬(f 11 = 3 ∧ f 10 = 1) := valid (11,3,10,1) (by decide +kernel)
  have b70 : ¬(f 11 = 3 ∧ f 10 = 2) := valid (11,3,10,2) (by decide +kernel)
  have b71 : ¬(f 11 = 3 ∧ f 10 = 3) := valid (11,3,10,3) (by decide +kernel)
  have b72 : ¬(f 12 = 0 ∧ f 0 = 0) := valid (12,0,0,0) (by decide +kernel)
  have b73 : ¬(f 12 = 0 ∧ f 0 = 1) := valid (12,0,0,1) (by decide +kernel)
  have b74 : ¬(f 12 = 0 ∧ f 0 = 3) := valid (12,0,0,3) (by decide +kernel)
  have b75 : ¬(f 12 = 0 ∧ f 11 = 0) := valid (12,0,11,0) (by decide +kernel)
  have b76 : ¬(f 12 = 0 ∧ f 11 = 2) := valid (12,0,11,2) (by decide +kernel)
  have b77 : ¬(f 12 = 1 ∧ f 4 = 1) := valid (12,1,4,1) (by decide +kernel)
  have b78 : ¬(f 12 = 1 ∧ f 4 = 3) := valid (12,1,4,3) (by decide +kernel)
  have b79 : ¬(f 12 = 2 ∧ f 0 = 0) := valid (12,2,0,0) (by decide +kernel)
  have b80 : ¬(f 12 = 2 ∧ f 0 = 2) := valid (12,2,0,2) (by decide +kernel)
  have b81 : ¬(f 12 = 2 ∧ f 4 = 2) := valid (12,2,4,2) (by decide +kernel)
  have b82 : ¬(f 12 = 3 ∧ f 0 = 0) := valid (12,3,0,0) (by decide +kernel)
  have b83 : ¬(f 12 = 3 ∧ f 0 = 3) := valid (12,3,0,3) (by decide +kernel)
  have b84 : ¬(f 12 = 3 ∧ f 4 = 1) := valid (12,3,4,1) (by decide +kernel)
  have b85 : ¬(f 12 = 3 ∧ f 4 = 3) := valid (12,3,4,3) (by decide +kernel)
  have b86 : ¬(f 14 = 1 ∧ f 13 = 0) := valid (14,1,13,0) (by decide +kernel)
  have b87 : ¬(f 14 = 1 ∧ f 13 = 1) := valid (14,1,13,1) (by decide +kernel)
  have b88 : ¬(f 14 = 1 ∧ f 13 = 2) := valid (14,1,13,2) (by decide +kernel)
  have b89 : ¬(f 14 = 1 ∧ f 13 = 3) := valid (14,1,13,3) (by decide +kernel)
  have b90 : ¬(f 15 = 0 ∧ f 14 = 0) := valid (15,0,14,0) (by decide +kernel)
  have b91 : ¬(f 15 = 0 ∧ f 14 = 1) := valid (15,0,14,1) (by decide +kernel)
  have b92 : ¬(f 15 = 0 ∧ f 14 = 2) := valid (15,0,14,2) (by decide +kernel)
  have b93 : ¬(f 15 = 0 ∧ f 14 = 3) := valid (15,0,14,3) (by decide +kernel)
  have b94 : ¬(f 15 = 2 ∧ f 14 = 0) := valid (15,2,14,0) (by decide +kernel)
  have b95 : ¬(f 15 = 2 ∧ f 14 = 1) := valid (15,2,14,1) (by decide +kernel)
  have b96 : ¬(f 15 = 2 ∧ f 14 = 2) := valid (15,2,14,2) (by decide +kernel)
  have b97 : ¬(f 15 = 2 ∧ f 14 = 3) := valid (15,2,14,3) (by decide +kernel)
  have b98 : ¬(f 15 = 3 ∧ f 14 = 0) := valid (15,3,14,0) (by decide +kernel)
  have b99 : ¬(f 15 = 3 ∧ f 14 = 2) := valid (15,3,14,2) (by decide +kernel)
  have b100 : ¬(f 15 = 3 ∧ f 14 = 3) := valid (15,3,14,3) (by decide +kernel)
  have b101 : ¬(f 16 = 0 ∧ f 19 = 0) := valid (16,0,19,0) (by decide +kernel)
  have b102 : ¬(f 16 = 0 ∧ f 19 = 2) := valid (16,0,19,2) (by decide +kernel)
  have b103 : ¬(f 16 = 0 ∧ f 19 = 3) := valid (16,0,19,3) (by decide +kernel)
  have b104 : ¬(f 16 = 1 ∧ f 15 = 1) := valid (16,1,15,1) (by decide +kernel)
  have b105 : ¬(f 16 = 2 ∧ f 17 = 0) := valid (16,2,17,0) (by decide +kernel)
  have b106 : ¬(f 16 = 2 ∧ f 17 = 2) := valid (16,2,17,2) (by decide +kernel)
  have b107 : ¬(f 16 = 2 ∧ f 17 = 3) := valid (16,2,17,3) (by decide +kernel)
  have b108 : ¬(f 16 = 3 ∧ f 17 = 1) := valid (16,3,17,1) (by decide +kernel)
  have b109 : ¬(f 16 = 3 ∧ f 17 = 2) := valid (16,3,17,2) (by decide +kernel)
  have b110 : ¬(f 16 = 3 ∧ f 17 = 3) := valid (16,3,17,3) (by decide +kernel)
  have b111 : ¬(f 17 = 0 ∧ f 3 = 1) := valid (17,0,3,1) (by decide +kernel)
  have b112 : ¬(f 17 = 1 ∧ f 18 = 1) := valid (17,1,18,1) (by decide +kernel)
  have b113 : ¬(f 17 = 1 ∧ f 18 = 2) := valid (17,1,18,2) (by decide +kernel)
  have b114 : ¬(f 18 = 0 ∧ f 3 = 1) := valid (18,0,3,1) (by decide +kernel)
  have b115 : ¬(f 18 = 3 ∧ f 3 = 1) := valid (18,3,3,1) (by decide +kernel)
  have b116 : ¬(f 19 = 1 ∧ f 17 = 2) := valid (19,1,17,2) (by decide +kernel)
  have b117 : ¬(f 19 = 1 ∧ f 17 = 3) := valid (19,1,17,3) (by decide +kernel)
  rcases palette (f 1) with choice | choice | choice | choice
  · have h1_1 : f 1 ≠ 1 := by
      rw [choice]; decide
    have h1_2 : f 1 ≠ 2 := by
      rw [choice]; decide
    have h1_3 : f 1 ≠ 3 := by
      rw [choice]; decide
    have h2_0 : f 2 ≠ 0 := by
      intro same
      exact empty (f 1) (fun eq => b10 ⟨same,eq⟩) h1_1 (fun eq => b11 ⟨same,eq⟩) h1_3
    have h2_1 : f 2 ≠ 1 := by
      intro same
      exact empty (f 1)
        (fun eq => b12 ⟨same,eq⟩) (fun eq => b13 ⟨same,eq⟩) h1_2 (fun eq => b14 ⟨same,eq⟩)
    have h3_0 : f 3 ≠ 0 := by
      intro same
      exact empty (f 2)
        (fun eq => b21 ⟨same,eq⟩) h2_1 (fun eq => b22 ⟨same,eq⟩) (fun eq => b23 ⟨same,eq⟩)
    have h3_2 : f 3 ≠ 2 := by
      intro same
      exact empty (f 2)
        h2_0 (fun eq => b27 ⟨same,eq⟩) (fun eq => b28 ⟨same,eq⟩) (fun eq => b29 ⟨same,eq⟩)
    have h3_3 : f 3 ≠ 3 := by
      intro same
      exact empty (f 2)
        (fun eq => b30 ⟨same,eq⟩) h2_1 (fun eq => b31 ⟨same,eq⟩) (fun eq => b32 ⟨same,eq⟩)
    have h4040_1 : f 14 ≠ 1 := by
      intro same
      exact empty (f 13)
        (fun eq => b86 ⟨same,eq⟩)
        (fun eq => b87 ⟨same,eq⟩)
        (fun eq => b88 ⟨same,eq⟩)
        (fun eq => b89 ⟨same,eq⟩)
    have h4083_0 : f 15 ≠ 0 := by
      intro same
      exact empty (f 14)
        (fun eq => b90 ⟨same,eq⟩)
        (fun eq => b91 ⟨same,eq⟩)
        (fun eq => b92 ⟨same,eq⟩)
        (fun eq => b93 ⟨same,eq⟩)
    have h4083_2 : f 15 ≠ 2 := by
      intro same
      exact empty (f 14)
        (fun eq => b94 ⟨same,eq⟩)
        (fun eq => b95 ⟨same,eq⟩)
        (fun eq => b96 ⟨same,eq⟩)
        (fun eq => b97 ⟨same,eq⟩)
    have h4083_3 : f 15 ≠ 3 := by
      intro same
      exact empty (f 14)
        (fun eq => b98 ⟨same,eq⟩) h4040_1 (fun eq => b99 ⟨same,eq⟩) (fun eq => b100 ⟨same,eq⟩)
    have h4125_1 : f 16 ≠ 1 := by
      intro same
      exact empty (f 15) h4083_0 (fun eq => b104 ⟨same,eq⟩) h4083_2 h4083_3
    have h4126_0 : f 17 ≠ 0 := by
      intro same
      exact empty (f 3) h3_0 (fun eq => b111 ⟨same,eq⟩) h3_2 h3_3
    have h4127_0 : f 18 ≠ 0 := by
      intro same
      exact empty (f 3) h3_0 (fun eq => b114 ⟨same,eq⟩) h3_2 h3_3
    have h4127_3 : f 18 ≠ 3 := by
      intro same
      exact empty (f 3) h3_0 (fun eq => b115 ⟨same,eq⟩) h3_2 h3_3
    have h4125_3 : f 16 ≠ 3 := by
      intro same
      exact empty (f 17)
        h4126_0 (fun eq => b108 ⟨same,eq⟩) (fun eq => b109 ⟨same,eq⟩) (fun eq => b110 ⟨same,eq⟩)
    have h4126_1 : f 17 ≠ 1 := by
      intro same
      exact empty (f 18) h4127_0 (fun eq => b112 ⟨same,eq⟩) (fun eq => b113 ⟨same,eq⟩) h4127_3
    have h4165_1 : f 19 ≠ 1 := by
      intro same
      exact empty (f 17) h4126_0 h4126_1 (fun eq => b116 ⟨same,eq⟩) (fun eq => b117 ⟨same,eq⟩)
    have h4125_0 : f 16 ≠ 0 := by
      intro same
      exact empty (f 19)
        (fun eq => b101 ⟨same,eq⟩) h4165_1 (fun eq => b102 ⟨same,eq⟩) (fun eq => b103 ⟨same,eq⟩)
    have h4125_2 : f 16 ≠ 2 := by
      intro same
      exact empty (f 17)
        (fun eq => b105 ⟨same,eq⟩) h4126_1 (fun eq => b106 ⟨same,eq⟩) (fun eq => b107 ⟨same,eq⟩)
    exact empty (f 16) h4125_0 h4125_1 h4125_2 h4125_3
  · have h1_0 : f 1 ≠ 0 := by
      rw [choice]; decide
    have h1_2 : f 1 ≠ 2 := by
      rw [choice]; decide
    have h1_3 : f 1 ≠ 3 := by
      rw [choice]; decide
    have h2_1 : f 2 ≠ 1 := by
      intro same
      exact empty (f 1)
        (fun eq => b12 ⟨same,eq⟩) (fun eq => b13 ⟨same,eq⟩) h1_2 (fun eq => b14 ⟨same,eq⟩)
    have h2_2 : f 2 ≠ 2 := by
      intro same
      exact empty (f 1)
        h1_0 (fun eq => b15 ⟨same,eq⟩) (fun eq => b16 ⟨same,eq⟩) (fun eq => b17 ⟨same,eq⟩)
    have h2_3 : f 2 ≠ 3 := by
      intro same
      exact empty (f 1)
        h1_0 (fun eq => b18 ⟨same,eq⟩) (fun eq => b19 ⟨same,eq⟩) (fun eq => b20 ⟨same,eq⟩)
    have h3_0 : f 3 ≠ 0 := by
      intro same
      exact empty (f 2)
        (fun eq => b21 ⟨same,eq⟩) h2_1 (fun eq => b22 ⟨same,eq⟩) (fun eq => b23 ⟨same,eq⟩)
    have h3_1 : f 3 ≠ 1 := by
      intro same
      exact empty (f 2) (fun eq => b24 ⟨same,eq⟩) (fun eq => b25 ⟨same,eq⟩) h2_2 h2_3
    have h3_2 : f 3 ≠ 2 := by
      intro same
      exact empty (f 1) h1_0 (fun eq => b26 ⟨same,eq⟩) h1_2 h1_3
    have h3_3 : f 3 ≠ 3 := by
      intro same
      exact empty (f 2)
        (fun eq => b30 ⟨same,eq⟩) h2_1 (fun eq => b31 ⟨same,eq⟩) (fun eq => b32 ⟨same,eq⟩)
    exact empty (f 3) h3_0 h3_1 h3_2 h3_3
  · have h1_0 : f 1 ≠ 0 := by
      rw [choice]; decide
    have h1_1 : f 1 ≠ 1 := by
      rw [choice]; decide
    have h1_3 : f 1 ≠ 3 := by
      rw [choice]; decide
    have h0_1 : f 0 ≠ 1 := by
      intro same
      exact empty (f 1)
        h1_0 (fun eq => b3 ⟨same,eq⟩) (fun eq => b4 ⟨same,eq⟩) (fun eq => b5 ⟨same,eq⟩)
    have h0_2 : f 0 ≠ 2 := by
      intro same
      exact empty (f 1) h1_0 h1_1 (fun eq => b6 ⟨same,eq⟩) h1_3
    have h10_0 : f 4 ≠ 0 := by
      intro same
      exact empty (f 0) (fun eq => b33 ⟨same,eq⟩) h0_1 h0_2 (fun eq => b34 ⟨same,eq⟩)
    have h10_1 : f 4 ≠ 1 := by
      intro same
      exact empty (f 5)
        (fun eq => b37 ⟨same,eq⟩)
        (fun eq => b38 ⟨same,eq⟩)
        (fun eq => b39 ⟨same,eq⟩)
        (fun eq => b40 ⟨same,eq⟩)
    have h10_3 : f 4 ≠ 3 := by
      intro same
      exact empty (f 0) (fun eq => b42 ⟨same,eq⟩) h0_1 h0_2 (fun eq => b43 ⟨same,eq⟩)
    have h22_2 : f 5 ≠ 2 := by
      intro same
      exact empty (f 4) h10_0 (fun eq => b45 ⟨same,eq⟩) (fun eq => b46 ⟨same,eq⟩) h10_3
    have h36_0 : f 6 ≠ 0 := by
      intro same
      exact empty (f 5)
        (fun eq => b48 ⟨same,eq⟩)
        (fun eq => b49 ⟨same,eq⟩)
        (fun eq => b50 ⟨same,eq⟩)
        (fun eq => b51 ⟨same,eq⟩)
    have h36_2 : f 6 ≠ 2 := by
      intro same
      exact empty (f 5)
        (fun eq => b53 ⟨same,eq⟩)
        (fun eq => b54 ⟨same,eq⟩)
        (fun eq => b55 ⟨same,eq⟩)
        (fun eq => b56 ⟨same,eq⟩)
    have h52_1 : f 7 ≠ 1 := by
      intro same
      exact empty (f 8)
        (fun eq => b60 ⟨same,eq⟩)
        (fun eq => b61 ⟨same,eq⟩)
        (fun eq => b62 ⟨same,eq⟩)
        (fun eq => b63 ⟨same,eq⟩)
    have h3618_0 : f 12 ≠ 0 := by
      intro same
      exact empty (f 0)
        (fun eq => b72 ⟨same,eq⟩) (fun eq => b73 ⟨same,eq⟩) h0_2 (fun eq => b74 ⟨same,eq⟩)
    have h3618_2 : f 12 ≠ 2 := by
      intro same
      exact empty (f 4) h10_0 h10_1 (fun eq => b81 ⟨same,eq⟩) h10_3
    have h3618_3 : f 12 ≠ 3 := by
      intro same
      exact empty (f 0) (fun eq => b82 ⟨same,eq⟩) h0_1 h0_2 (fun eq => b83 ⟨same,eq⟩)
    have h22_0 : f 5 ≠ 0 := by
      intro same
      exact empty (f 12) h3618_0 (fun eq => b44 ⟨same,eq⟩) h3618_2 h3618_3
    have h22_3 : f 5 ≠ 3 := by
      intro same
      exact empty (f 12) h3618_0 (fun eq => b47 ⟨same,eq⟩) h3618_2 h3618_3
    have h36_1 : f 6 ≠ 1 := by
      intro same
      exact empty (f 5) h22_0 (fun eq => b52 ⟨same,eq⟩) h22_2 h22_3
    have h36_3 : f 6 ≠ 3 := by
      intro same
      exact empty (f 7)
        (fun eq => b57 ⟨same,eq⟩) h52_1 (fun eq => b58 ⟨same,eq⟩) (fun eq => b59 ⟨same,eq⟩)
    exact empty (f 6) h36_0 h36_1 h36_2 h36_3
  · have h1_0 : f 1 ≠ 0 := by
      rw [choice]; decide
    have h1_2 : f 1 ≠ 2 := by
      rw [choice]; decide
    have h0_0 : f 0 ≠ 0 := by
      intro same
      exact empty (f 1)
        (fun eq => b0 ⟨same,eq⟩) (fun eq => b1 ⟨same,eq⟩) h1_2 (fun eq => b2 ⟨same,eq⟩)
    have h0_1 : f 0 ≠ 1 := by
      intro same
      exact empty (f 1)
        h1_0 (fun eq => b3 ⟨same,eq⟩) (fun eq => b4 ⟨same,eq⟩) (fun eq => b5 ⟨same,eq⟩)
    have h0_3 : f 0 ≠ 3 := by
      intro same
      exact empty (f 1)
        (fun eq => b7 ⟨same,eq⟩) (fun eq => b8 ⟨same,eq⟩) h1_2 (fun eq => b9 ⟨same,eq⟩)
    have h10_0 : f 4 ≠ 0 := by
      intro same
      exact empty (f 1) h1_0 (fun eq => b35 ⟨same,eq⟩) h1_2 (fun eq => b36 ⟨same,eq⟩)
    have h10_1 : f 4 ≠ 1 := by
      intro same
      exact empty (f 5)
        (fun eq => b37 ⟨same,eq⟩)
        (fun eq => b38 ⟨same,eq⟩)
        (fun eq => b39 ⟨same,eq⟩)
        (fun eq => b40 ⟨same,eq⟩)
    have h10_2 : f 4 ≠ 2 := by
      intro same
      exact empty (f 0) h0_0 h0_1 (fun eq => b41 ⟨same,eq⟩) h0_3
    have h3523_0 : f 10 ≠ 0 := by
      intro same
      exact empty (f 9)
        (fun eq => b64 ⟨same,eq⟩)
        (fun eq => b65 ⟨same,eq⟩)
        (fun eq => b66 ⟨same,eq⟩)
        (fun eq => b67 ⟨same,eq⟩)
    have h3571_1 : f 11 ≠ 1 := by
      intro same
      exact empty (f 4) h10_0 h10_1 h10_2 (fun eq => b68 ⟨same,eq⟩)
    have h3571_3 : f 11 ≠ 3 := by
      intro same
      exact empty (f 10)
        h3523_0 (fun eq => b69 ⟨same,eq⟩) (fun eq => b70 ⟨same,eq⟩) (fun eq => b71 ⟨same,eq⟩)
    have h3618_0 : f 12 ≠ 0 := by
      intro same
      exact empty (f 11) (fun eq => b75 ⟨same,eq⟩) h3571_1 (fun eq => b76 ⟨same,eq⟩) h3571_3
    have h3618_1 : f 12 ≠ 1 := by
      intro same
      exact empty (f 4) h10_0 (fun eq => b77 ⟨same,eq⟩) h10_2 (fun eq => b78 ⟨same,eq⟩)
    have h3618_2 : f 12 ≠ 2 := by
      intro same
      exact empty (f 0) (fun eq => b79 ⟨same,eq⟩) h0_1 (fun eq => b80 ⟨same,eq⟩) h0_3
    have h3618_3 : f 12 ≠ 3 := by
      intro same
      exact empty (f 4) h10_0 (fun eq => b84 ⟨same,eq⟩) h10_2 (fun eq => b85 ⟨same,eq⟩)
    exact empty (f 12) h3618_0 h3618_1 h3618_2 h3618_3

end FourColor.BoundaryReleaseCoreObstruction
