import MettapediaFourColor.StripSourceExtension
import MettapediaFourColor.StripPartialColouring
import MettapediaFourColor.StripSpinePreparation
import MettapediaFourColor.PatchBoundaryGluing
import Mettapedia.GraphTheory.Kempe.JointTriangleBlocking

/-!
# The final triangle's common obstruction and ambient reconstruction

The retained relation contains joint colours of core vertices five and six,
including witnesses for the preceding piece. Closing at core vertex seven
is exactly the generic joint triangle operation. If it fails, every colour
allowed at vertex seven occurs in every retained pair. Two such colours
force one unordered pair across all those witnesses.

An unblocked available colour reconstructs the actual ambient graph when
the source reading has complete core stars. Selecting such a colour from
induction and deriving its geometric supply remain separate obligations.
-/

namespace FourColor.StripTriangleBlocking

open SimpleGraph Color TriangleStripAnchors StripResponseSummary StripSourceExtension
open SimpleGraph.BinaryConstraints.JointTriangle
open StripPartialColouring

/-- Each retained pair has one common witness for the actual seven-vertex
piece. The colour at the omitted eighth vertex is irrelevant. -/
theorem prefix_iff (b : Boundary) (a5 a6 : Color) :
    r4 b a5 a6 ↔ ∃ f, ValidExcept b {7} f ∧ f 5 = a5 ∧ f 6 = a6 := by
  constructor
  · rintro ⟨h5,h6,h56,a2,h2,h52,h3⟩
    rcases h3 with ⟨_,_,h26,a4,h4,hR2,h46⟩
    rcases hR2 with ⟨_,_,h24,a1,h1,hR1,h14⟩
    rcases hR1 with ⟨_,_,h12,a3,h3,hR0,h32⟩
    rcases hR0 with ⟨_,_,h13,a0,h0,h10,h03⟩
    refine ⟨![a0,a1,a2,a3,a4,a5,a6,c0],?_,rfl,rfl⟩
    simp [ValidExcept,edges,Fin.forall_fin_succ,h0,h1,h2,h3,h4,h5,h6,
      h56,h52,h26,h46,h24,h14,h12,h32.symm,h13,h10,h03,ne_comm]
  · rintro ⟨f,⟨hU,hE⟩,h5,h6⟩
    rw [← h5,← h6]
    have u (i : Fin 8) (hi : i ≠ 7) : unary b i (f i) := hU i (by simpa using hi)
    have e {i j : Fin 8} (he : (i,j) ∈ edges) (hi : i ≠ 7) (hj : j ≠ 7) :
        f i ≠ f j := hE _ he (by simpa using hi) (by simpa using hj)
    refine ⟨u 5 (by decide),u 6 (by decide),e (by decide) (by decide) (by decide),
      f 2,u 2 (by decide),(e (i := 2) (j := 5) (by decide) (by decide) (by decide)).symm,?_⟩
    refine ⟨u 2 (by decide),u 6 (by decide),e (by decide) (by decide) (by decide),
      f 4,u 4 (by decide),?_,e (by decide) (by decide) (by decide)⟩
    refine ⟨u 2 (by decide),u 4 (by decide),e (by decide) (by decide) (by decide),
      f 1,u 1 (by decide),?_,e (by decide) (by decide) (by decide)⟩
    refine ⟨u 1 (by decide),u 2 (by decide),e (by decide) (by decide) (by decide),
      f 3,u 3 (by decide),?_,
      (e (i := 2) (j := 3) (by decide) (by decide) (by decide)).symm⟩
    exact ⟨u 1 (by decide),u 3 (by decide),e (by decide) (by decide) (by decide),
      f 0,u 0 (by decide),(e (i := 0) (j := 1) (by decide) (by decide) (by decide)).symm,
      e (by decide) (by decide) (by decide)⟩

/-- The ordered relation still retains both core colours and their witnesses. -/
theorem terminal_iff_close (b : Boundary) :
    (∃ a c, r5 b a c) ↔ Close (r4 b) (unary b 7) := by
  constructor
  · rintro ⟨a6,a7,_,h7,h67,a5,_,h4,h57⟩
    exact ⟨a5,a6,h4,a7,h7,h57.symm,h67.symm⟩
  · rintro ⟨a5,a6,h4,a7,h7,h75,h76⟩
    exact ⟨a6,a7,h4.2.1,h7,h76.symm,a5,h4.1,h4,h75.symm⟩

theorem graphTrace_iff_close (b : Boundary) (proper : ProperBoundary b) :
    KempeBoundarySplit.GraphTrace input0099.graph input0099.boundary
      (trace (List.ofFn b)) ↔ Close (r4 b) (unary b 7) :=
  (terminal_iff_graphTrace b proper).symm.trans (terminal_iff_close b)

/-- A failed terminal relation supplies the obstruction, rather than
assuming a chosen pair is the only possible witness. -/
theorem terminal_failure (b : Boundary) (no : ¬ ∃ a c, r5 b a c) :
    ∀ c, unary b 7 c → Blocks (r4 b) c :=
  (no_close_iff _ _).mp (fun close => no ((terminal_iff_close b).mpr close))

theorem rigid_pair (b : Boundary) (no : ¬ ∃ a c, r5 b a c)
    {u v : Color} (hu : unary b 7 u) (hv : unary b 7 v) (ne : u ≠ v) :
    ∀ a d, r4 b a d → (a = u ∧ d = v) ∨ (a = v ∧ d = u) :=
  (two_blockers_iff (r4 b) ne).mp
    ⟨terminal_failure b no u hu,terminal_failure b no v hv⟩

/-- The retained piece may fail earlier. When it has a joint witness,
terminal failure has one of the two exact generic forms. -/
theorem failure_cases (b : Boundary) (retained : ∃ a d, r4 b a d)
    (no : ¬ ∃ a c, r5 b a c) :
    (∃ u, (∀ c, unary b 7 c ↔ c = u) ∧ Blocks (r4 b) u) ∨
    (∃ u v, u ≠ v ∧ (∀ c, unary b 7 c ↔ c = u ∨ c = v) ∧
      ∀ a d, r4 b a d → (a = u ∧ d = v) ∨ (a = v ∧ d = u)) := by
  have fresh : ∃ c, unary b 7 c := by
    refine ⟨avoid (b 0) (b 1) (b 10),?_⟩
    simpa [unary,attachments] using avoid_spec (b 0) (b 1) (b 10)
  exact SimpleGraph.BinaryConstraints.JointTriangle.failure_cases retained fresh
    (fun close => no ((terminal_iff_close b).mpr close))

/-- A specified seven-vertex witness supplies an unblocked colour when
its two closing neighbours avoid that colour. -/
theorem unblocked_of_prefix (b : Boundary) (f : Fin 8 → Color)
    (valid : ValidExcept b {7} f) {c : Color}
    (five : c ≠ f 5) (six : c ≠ f 6) : ¬ Blocks (r4 b) c := by
  have pair := (prefix_iff b (f 5) (f 6)).mpr ⟨f,valid,rfl,rfl⟩
  exact fun blocked => (blocked (f 5) (f 6) pair).elim five six

/-- One jointly compatible pair avoiding the selected colour reconstructs
all eight core vertices and every ordered boundary colour. -/
theorem source_selected (b : Boundary) (proper : ProperBoundary b)
    {c : Color} (available : unary b 7 c) (unblocked : ¬ Blocks (r4 b) c) :
    ∃ k : input0099.graph.Coloring Color, ∀ i, k (port i) = b i := by
  have close := (close_iff_unblocked (r4 b) (unary b 7)).mpr ⟨c,available,unblocked⟩
  obtain ⟨f,hf⟩ := (terminal_iff b).mp ((terminal_iff_close b).mpr close)
  exact ⟨colouring b f proper hf,fun i => colour_port b f i⟩

section Ambient

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (read : input0099.graph →g G) (injective : Function.Injective read)
    (covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, G.Adj (read i) v →
      ∃ j, input0099.graph.Adj i j ∧ read j = v)

abbrev Exterior := StripSpinePreparation.restricted G (StripSpinePreparation.exterior G read)
def boundary (C : (Exterior G read).Coloring Color) : Boundary := fun i => C (read (port i))

omit [DecidableRel G.Adj] in
theorem exterior_iff (v : V) : v ∈ StripSpinePreparation.exterior G read ↔
    v ∉ read '' (StripSpinePreparation.core : Set (Fin 19)) := by
  simp [StripSpinePreparation.exterior]

include injective in
omit [DecidableRel G.Adj] in
theorem boundary_proper (C : (Exterior G read).Coloring Color) :
    ProperBoundary (boundary G read C) := by
  have live (i : Fin 11) : read (port i) ∈ StripSpinePreparation.exterior G read := by
    rw [exterior_iff]
    rintro ⟨j,hj,same⟩
    have absent : port i ∉ StripSpinePreparation.core :=
      (by decide +kernel : ∀ i : Fin 11, port i ∉ StripSpinePreparation.core) i
    exact absent (injective same ▸ hj)
  intro i j edge
  exact C.valid ⟨live i,live j,read.map_adj edge⟩

include injective covers in
omit [DecidableRel G.Adj] in
/-- Successful selection consumes the entire current exterior colouring,
and the resulting ambient witness fixes that exterior pointwise. -/
theorem reconstruct (C : (Exterior G read).Coloring Color)
    {c : Color} (available : unary (boundary G read C) 7 c)
    (unblocked : ¬ Blocks (r4 (boundary G read C)) c) :
    ∃ whole : G.Coloring Color,
      ∀ x ∈ StripSpinePreparation.exterior G read, whole x = C x := by
  obtain ⟨k,agreement⟩ := source_selected (boundary G read C)
    (boundary_proper G read injective C) available unblocked
  have outside_valid {x y} (hx : x ∉ read '' (StripSpinePreparation.core : Set (Fin 19)))
      (hy : y ∉ read '' (StripSpinePreparation.core : Set (Fin 19))) (edge : G.Adj x y) :
      C x ≠ C y :=
    C.valid ⟨(exterior_iff G read x).mpr hx,(exterior_iff G read y).mpr hy,edge⟩
  have align (a : Fin 19) (ha : a ∉ StripSpinePreparation.core) : k a = C (read a) := by
    have bound : a.val < 11 := by
      by_contra h
      exact ha ((by decide +kernel : ∀ a : Fin 19, 11 ≤ a.val →
        a ∈ StripSpinePreparation.core) a (by omega))
    let i : Fin 11 := ⟨a.val,bound⟩
    have same : port i = a := Fin.ext rfl
    simpa only [boundary,same] using agreement i
  obtain ⟨whole,_,outside⟩ := PatchBoundaryGluing.reconstruct read
    (StripSpinePreparation.core : Set (Fin 19)) (fun _ _ _ _ h => injective h)
    (fun a ha ⟨j,hj,eq⟩ => ha (injective eq ▸ hj)) covers k C outside_valid align
  exact ⟨whole,fun x hx => outside x ((exterior_iff G read x).mp hx)⟩

include injective covers in
omit [DecidableRel G.Adj] in
/-- In a counterexample every available closing colour blocks every
compatible retained pair. This is a necessary condition, not a supply law. -/
theorem counterexample_blockers (C : (Exterior G read).Coloring Color)
    (no : ¬ Nonempty (G.Coloring Color)) :
    ∀ c, unary (boundary G read C) 7 c → Blocks (r4 (boundary G read C)) c := by
  classical
  intro c available
  by_contra unblocked
  obtain ⟨whole,_⟩ := reconstruct G read injective covers C available unblocked
  exact no ⟨whole⟩

end Ambient

end FourColor.StripTriangleBlocking
