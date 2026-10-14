import Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract

/-! # Exact face-sector semantics of the L₀ boundary

The six observations are face colours, with port colours their successive
Klein-group differences. The smaller path consists of four triangles; the
larger rim introduces two adjacent face colours. Both interpretations retain
the same ordered joint boundary and reconstruct literal edge colourings.

Every path input has at most two sectors of any face colour. In particular,
the three equal boundary corners in Florek's Lemma 3.1(2), arXiv:2511.00485v1,
cannot be supplied directly by such an input. This is an interface and
literature-hypothesis result, not useful Kempe-history selection.
-/

namespace Mettapedia.GraphTheory.FourColor.L0BoundarySectorSemantics

open FullereneL0ColourContract
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle

set_option maxHeartbeats 800000

abbrev Boundary := Fin 6 → Color

def edgeWord (b : Boundary) : Word := fun p => b p + b (p + 1)

def Triangle (a b c : Color) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c
  deriving Decidable

def PathTriangles (b : Boundary) : Prop :=
  Triangle (b 0) (b 1) (b 5) ∧ Triangle (b 5) (b 1) (b 4) ∧
  Triangle (b 4) (b 1) (b 2) ∧ Triangle (b 4) (b 2) (b 3)
  deriving Decidable

def pathEdges (b : Boundary) : Fin 3 → Color :=
  ![b 1 + b 5, b 1 + b 4, b 2 + b 4]

private theorem difference_cancel : ∀ a b c : Color,
    (a + b) + (b + c) = a + c := by decide +kernel

private theorem same_first_cancel (a b c : Color) :
    (a + b) + (a + c) = b + c := by
  rw [add_comm a b]
  exact difference_cancel b a c

private theorem duplicate_cancel (a b : Color) : a + (a + b) = b := by
  rw [← add_assoc, color_add_self, zero_add]

private theorem final_duplicate_cancel (a b : Color) : (a + b) + b = a := by
  rw [add_assoc, color_add_self, add_zero]

private theorem difference_triangle : ∀ a b c : Color,
    ProperColorTriple (a + b) (b + c) (a + c) ↔ Triangle a b c := by
  decide +kernel

private theorem difference_triangle_alt : ∀ a b c : Color,
    ProperColorTriple (a + c) (a + b) (b + c) ↔ Triangle a b c := by
  decide +kernel

private theorem difference_triangle_alt_comm : ∀ a b c : Color,
    ProperColorTriple (a + c) (b + a) (b + c) ↔ Triangle a b c := by
  decide +kernel

theorem path_interpretation (b : Boundary) :
    OldExtension (edgeWord b) (pathEdges b) ↔ PathTriangles b := by
  dsimp [OldExtension, edgeWord, pathEdges, PathTriangles]
  have t0 := difference_triangle (b 0) (b 1) (b 5)
  have t1 := difference_triangle (b 5) (b 1) (b 4)
  have t2 := difference_triangle (b 4) (b 1) (b 2)
  have t3 := difference_triangle (b 4) (b 2) (b 3)
  simpa only [add_comm] using and_congr t0 (and_congr t1 (and_congr t2 t3))

/-- The boundary potential is determined by the path input, with sector
zero anchored at zero. It introduces no independent colouring choices. -/
def boundaryOfPath (w : Word) : Boundary :=
  ![0, w 0, w 0 + w 1, (w 0 + w 1) + w 2, w 5 + w 4, w 5]

private theorem recover_internal : ∀ a b c : Color,
    ProperColorTriple a b c → b = a + c := by decide +kernel

theorem path_word_recovered {w : Word} {x : Fin 3 → Color}
    (old : OldExtension w x) : edgeWord (boundaryOfPath w) = w := by
  have h0 := recover_internal _ _ _ old.1
  have h1 := recover_internal _ _ _ old.2.1
  have h2 := triple_third old.2.2.1
  have h3 := triple_third old.2.2.2
  have last : ((w 0 + w 1) + w 2) + (w 5 + w 4) = w 3 := by
    rw [h3, h2, h1, h0]
    abel
  funext p
  fin_cases p <;> simp [edgeWord, boundaryOfPath, duplicate_cancel, last]
  rw [add_right_comm, color_add_self, zero_add]

theorem path_edges_recovered {w : Word} {x : Fin 3 → Color}
    (old : OldExtension w x) : pathEdges (boundaryOfPath w) = x := by
  have h0 := recover_internal _ _ _ old.1
  have h1 := recover_internal _ _ _ old.2.1
  have h2 := triple_third old.2.2.1
  funext i
  fin_cases i <;> simp [pathEdges, boundaryOfPath, h0, h1, h2] <;> abel

theorem path_sectors {w : Word} {x : Fin 3 → Color}
    (old : OldExtension w x) : PathTriangles (boundaryOfPath w) := by
  apply (path_interpretation _).mp
  rw [path_word_recovered old, path_edges_recovered old]
  exact old

private def half (i : Fin 6) : Bool := decide (i = 0 ∨ i = 1 ∨ i = 5)

private theorem same_colour_half_injective (b : Boundary) (proper : PathTriangles b)
    (i j : Fin 6) (sameHalf : half i = half j) (sameColour : b i = b j) : i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [half, PathTriangles, Triangle, ne_comm]

/-- The two end triangles cover all six sectors, so each colour occurs at
most once in each half. No boundary-word table is used. -/
theorem path_colour_multiplicity (b : Boundary) (proper : PathTriangles b) (a : Color) :
    (Finset.univ.filter fun i => b i = a).card ≤ 2 := by
  have bound := Finset.card_le_card_of_injOn half
    (s := Finset.univ.filter fun i => b i = a) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
    (fun i hi j hj equal => same_colour_half_injective b proper i j equal
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  simpa using bound

/-- Three distinct same-coloured corners of Florek's initial high-p case
cannot occur among the ordered sectors of any proper smaller path. -/
theorem path_no_three_equal_corners (b : Boundary) (proper : PathTriangles b)
    (i j k : Fin 6) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬ (b i = b j ∧ b i = b k) := by
  rintro ⟨sameJ, sameK⟩
  have halfPair : half i = half j ∨ half i = half k ∨ half j = half k := by
    cases hI : half i <;> cases hJ : half j <;> cases hK : half k <;> simp
  rcases halfPair with first | second | third
  · exact ij (same_colour_half_injective b proper i j first sameJ)
  · exact ik (same_colour_half_injective b proper i k second sameK)
  · exact jk (same_colour_half_injective b proper j k third (sameJ.symm.trans sameK))

def RimFaces (b : Boundary) (u v : Color) : Prop :=
  Triangle u (b 0) (b 1) ∧ Triangle u v (b 1) ∧
  Triangle v (b 1) (b 2) ∧ Triangle v (b 2) (b 3) ∧
  Triangle v (b 3) (b 4) ∧ Triangle v u (b 4) ∧
  Triangle u (b 4) (b 5) ∧ Triangle u (b 5) (b 0)
  deriving Decidable

def rimEdges (b : Boundary) (u v : Color) : Fin 9 → Color :=
  ![u + b 1, v + b 1, v + b 2, v + b 3, v + b 4,
    u + b 4, u + b 5, u + b 0, u + v]

theorem rim_interpretation (b : Boundary) (u v : Color) :
    NewExtension (edgeWord b) (rimEdges b u v) ↔ RimFaces b u v := by
  dsimp [NewExtension, edgeWord, rimEdges, RimFaces]
  rw [difference_triangle, difference_triangle_alt, difference_triangle,
    difference_triangle, difference_triangle, difference_triangle_alt_comm,
    difference_triangle, difference_triangle]

private theorem seeds_are_faces (b : Boundary) (u v : Color) :
    seedEdges (edgeWord b) (u + b 0) (u + v) = rimEdges b u v := by
  funext i
  fin_cases i <;> dsimp [seedEdges, edgeWord, rimEdges] <;>
    simp only [difference_cancel, same_first_cancel] <;> simp [add_comm]
  all_goals simp only [difference_cancel]

theorem rim_exists_iff (b : Boundary) :
    (∃ x, NewExtension (edgeWord b) x) ↔ ∃ u v, RimFaces b u v := by
  constructor
  · rintro ⟨x, extension⟩
    have recovered := seeds_are_faces b (x 7 + b 0) (x 7 + b 0 + x 8)
    simp only [duplicate_cancel, final_duplicate_cancel] at recovered
    have form := extension_seed extension
    refine ⟨x 7 + b 0, x 7 + b 0 + x 8, (rim_interpretation _ _ _).mp ?_⟩
    rw [← recovered, ← form]
    exact extension
  · rintro ⟨u, v, faces⟩
    exact ⟨rimEdges b u v, (rim_interpretation _ _ _).mpr faces⟩

private theorem fourth_unique : ∀ a b c d : Color, Triangle a b c →
    d ≠ a → d ≠ b → d ≠ c → d = a + b + c := by decide +kernel

private theorem fourth_distinct : ∀ a b c : Color, Triangle a b c →
    a + b + c ≠ a ∧ a + b + c ≠ b ∧ a + b + c ≠ c := by decide +kernel

private theorem fourth_exclusion : ∀ a b c d : Color, Triangle a b c →
    d ≠ b → d ≠ c → d ≠ a + b + c → d = a := by
  unfold Triangle
  decide +kernel

/-- On a path input there is exactly one joint equality pattern that
allows identity-boundary extension. This neither asserts nor assumes that
an exterior Kempe class can reach the pattern. -/
theorem path_rim_iff (b : Boundary) (proper : PathTriangles b) :
    (∃ u v, RimFaces b u v) ↔ b 0 = b 4 ∧ b 1 = b 3 ∧ b 2 ≠ b 5 := by
  rcases proper with ⟨t0, t1, t2, t3⟩
  constructor
  · rintro ⟨u, v, faces⟩
    rcases faces with ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩
    have hu := fourth_unique _ _ _ u t0 f0.1 f0.2.1 f6.2.1
    have hv := fourth_unique _ _ _ v t3 f4.2.1 f3.1 f3.2.1
    have eq4 : b 4 = b 0 := fourth_exclusion _ _ _ _ t0
      t1.2.2.symm t1.2.1.symm (by simpa [hu] using f5.2.2.symm)
    have eq1 : b 1 = b 3 := fourth_exclusion (b 3) (b 2) (b 4) (b 1)
      ⟨t3.2.2.symm, t3.2.1.symm, t3.1.symm⟩ t2.2.2 t2.1.symm
      (by simpa [hv, add_comm, add_left_comm, add_assoc] using f2.1.symm)
    refine ⟨eq4.symm, eq1, ?_⟩
    intro equal
    apply f1.1
    rw [hu, hv, eq4, ← eq1, equal]
    abel
  · rintro ⟨eq4, eq1, different⟩
    let u := b 0 + b 1 + b 5
    let v := b 4 + b 2 + b 3
    have hu := fourth_distinct _ _ _ t0
    have hv := fourth_distinct _ _ _ t3
    have distinct : u ≠ v := by
      intro same
      have cancel : b 5 = b 2 := by
        change b 0 + b 1 + b 5 = b 4 + b 2 + b 3 at same
        rw [← eq4, ← eq1, add_right_comm (b 0) (b 2) (b 1)] at same
        exact add_left_cancel same
      exact different cancel.symm
    refine ⟨u, v, ?_⟩
    dsimp [RimFaces, Triangle, u, v] at *
    simp_all [ne_comm]

theorem path_literal_rim_iff (b : Boundary) (proper : PathTriangles b) :
    Nonempty (Col expanded (edgeWord b)) ↔ b 0 = b 4 ∧ b 1 = b 3 ∧ b 2 ≠ b 5 := by
  rw [← path_rim_iff b proper, ← rim_exists_iff]
  constructor
  · rintro ⟨c⟩
    exact ⟨_, extension_of_new_col c⟩
  · rintro ⟨x, extension⟩
    exact ⟨⟨newField _ x, (new_proper_iff _ _).mpr extension, rfl⟩⟩

end Mettapedia.GraphTheory.FourColor.L0BoundarySectorSemantics
