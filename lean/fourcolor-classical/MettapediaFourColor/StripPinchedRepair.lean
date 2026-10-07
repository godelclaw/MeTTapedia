import MettapediaFourColor.KempeRetainedMatching
import MettapediaFourColor.StripSymbolicRepair

/-!
# One repair law for a variable cap beside a forced triangle

The right-hand boundary fixes three triangle colours and prevents direct
source extension. The left cap varies. When its last two colours retain
the far boundary colour, a successful original component can be switched,
or the two anchor components at edges 0 and 10 can be switched together.
Both alternatives continue through symbolic source reconstruction or an
already proved symbolic repair in the same exterior.

The selector checks colour and partner constraints, not a stored list of
exterior matchings or source colourings. The ambient exterior is arbitrary.
Strict ambient reduction and geometric supply are separate obligations.
-/

namespace FourColor.StripPinchedRepair

open Color TriangleStripAnchors StripResponseSummary StripSourceExtension
open KempeRetainedMatching KempeIntervalRepair

abbrev Terminal := StripSymbolicRepair.Terminal

def boundary (x y z q : Color) : Boundary :=
  ![c0,c1,c0,c2,c3,x,y,z,c2,q,c1]

/-- The variable cap avoids 2; the far colour is retained on that cap. -/
def Guard (x y z q : Color) : Prop :=
  x ≠ c2 ∧ x ≠ c3 ∧ y ≠ c2 ∧ z ≠ c2 ∧ x ≠ y ∧ y ≠ z ∧
    q ≠ c1 ∧ q ≠ c2 ∧ (q = y ∨ q = z)

instance (x y z q : Color) : Decidable (Guard x y z q) := by
  unfold Guard
  infer_instance

def word (x y z q : Color) (i : Fin 11) : Color :=
  boundary x y z q i + boundary x y z q ⟨(i.val + 1) % 11, by omega⟩

def colour (x y z q : Color) (i : Fin 11) : Color :=
  EdgePerm.e321 (word x y z q i)

theorem word_trace : ∀ x y z q,
    List.ofFn (word x y z q) = trace (List.ofFn (boundary x y z q)) := by
  decide +kernel

theorem input_valid : ∀ x y z q, Guard x y z q →
    ProperBoundary (boundary x y z q) ∧
      (∀ i, colour x y z q i ≠ 0) ∧
      colour x y z q 0 ≠ c1 ∧ colour x y z q 10 ≠ c1 := by
  decide +kernel

/-- The forced right triangle blocks extension independently of the left cap. -/
theorem no_core (x y z q : Color) (hq : q = c0 ∨ q = c3) :
    ¬ ∃ f, ValidCore (boundary x y z q) f := by
  rintro ⟨f, hu, he⟩
  have edge {a b : Fin 8} (h : (a,b) ∈ edges) : f a ≠ f b := he _ h
  have h50 : f 5 ≠ c0 := hu 5 2 (by decide)
  have h51 : f 5 ≠ c1 := hu 5 1 (by decide)
  have h52 : f 5 ≠ c2 := hu 5 3 (by decide)
  have h5 : f 5 = c3 := by cases h : f 5 <;> simp_all
  have h70 : f 7 ≠ c0 := hu 7 0 (by decide)
  have h71 : f 7 ≠ c1 := hu 7 1 (by decide)
  have h73 : f 7 ≠ c3 := by simpa [h5] using (edge (a := 5) (b := 7) (by decide)).symm
  have h7 : f 7 = c2 := by cases h : f 7 <;> simp_all
  have h61 : f 6 ≠ c1 := hu 6 10 (by decide)
  have h62 : f 6 ≠ c2 := by simpa [h7] using edge (a := 6) (b := 7) (by decide)
  have h63 : f 6 ≠ c3 := by simpa [h5] using (edge (a := 5) (b := 6) (by decide)).symm
  have h6 : f 6 = c0 := by cases h : f 6 <;> simp_all
  rcases hq with rfl | rfl
  · exact hu 6 9 (by decide) h6
  · have h20 : f 2 ≠ c0 := by simpa [h6] using edge (a := 2) (b := 6) (by decide)
    have h22 : f 2 ≠ c2 := hu 2 3 (by decide)
    have h23 : f 2 ≠ c3 := hu 2 4 (by decide)
    have h2 : f 2 = c1 := by cases h : f 2 <;> simp_all
    have h40 : f 4 ≠ c0 := by simpa [h6] using edge (a := 4) (b := 6) (by decide)
    have h41 : f 4 ≠ c1 := by simpa [h2] using (edge (a := 2) (b := 4) (by decide)).symm
    have h42 : f 4 ≠ c2 := hu 4 8 (by decide)
    have h43 : f 4 ≠ c3 := hu 4 9 (by decide)
    cases h : f 4 <;> simp_all

theorem input_nonextension (x y z q : Color) (h : Guard x y z q) :
    ¬ Terminal (List.ofFn (word x y z q)) := by
  have hq : q = c0 ∨ q = c3 := by
    have no1 := h.2.2.2.2.2.2.1
    have no2 := h.2.2.2.2.2.2.2.1
    cases q <;> simp_all
  rw [word_trace]
  apply no_trace
  intro terminal
  exact no_core x y z q hq ((terminal_iff _).mp terminal)

/-- Only previously proved symbolic inputs are admitted as continuations. -/
def Symbolic (et : List Color) : Prop :=
  ∃ g : EdgePerm,
    (∃ s phase : Bool, et.map g = List.ofFn (StripSymbolicRepair.word s phase)) ∨
      et.map g = StripSymbolicRepair.residual ∨
        ∃ s : Bool, et.map g = StripSymbolicRepair.residualAnswer s

instance (et : List Color) : Decidable (Symbolic et) := by
  unfold Symbolic
  infer_instance

def Ready (et : List Color) : Prop := StripSymbolicRepair.Direct et ∨ Symbolic et

instance (et : List Color) : Decidable (Ready et) := by
  unfold Ready
  infer_instance

/-- Palette transport and each continuation retain the same closed exterior. -/
theorem ready_coclosure {et : List Color} (h : Ready et) : KempeCoclosure Terminal et := by
  rcases h with direct | ⟨g, symbolic⟩
  · exact StripSymbolicRepair.direct_coclosure direct
  apply kempeCoclosure_of_map g
  rcases symbolic with ⟨s, phase, same⟩ | same | ⟨s, same⟩
  · rw [same]
    cases phase with
    | false => exact StripSymbolicRepair.source_repair s
    | true => exact StripSymbolicRepair.majority_coclosure s
  · rw [same]
    exact StripSymbolicRepair.residual_repair
  · rw [same]
    exact StripSymbolicRepair.residual_continuation s

def single (x y z q : Color) (i j : Fin 11) : Bool :=
  decide (Ready ((List.ofFn (switch (colour x y z q) i j)).map EdgePerm.e321))

def double (x y z q : Color) (p r : Fin 11) : Bool :=
  decide (Ready ((List.ofFn (switch (switch (colour x y z q) 0 p) 10 r)).map
    EdgePerm.e321))

/-- The guard excludes a noncrossing matching whose single and joint
anchor choices all fail. Only partner and source-relation checks are finite. -/
theorem select : ∀ x y z q, Guard x y z q → ∀ p r,
    double x y z q p r = false →
      KempeIntervalMatching.possible (active (colour x y z q))
        (allowed (single x y z q) 0 p 10 r) 0 11 = false := by
  decide +kernel

/-- One structural argument repairs every guarded variable cap in an
arbitrary Kempe-closed exterior, reconstructing the entire source. -/
theorem source_repair (x y z q : Color) (h : Guard x y z q) :
    KempeCoclosure Terminal (List.ofFn (word x y z q)) := by
  apply kempeCoclosure_of_map EdgePerm.e321
  change KempeCoclosure Terminal (List.ofFn (colour x y z q))
  apply two_anchor_coclosure (colour x y z q) (input_valid x y z q h).2.1 0 10
    (input_valid x y z q h).2.2.1 (input_valid x y z q h).2.2.2
    (single x y z q) (double x y z q)
  · intro i j ready
    apply kempeCoclosure_of_map EdgePerm.e321
    exact ready_coclosure (of_decide_eq_true ready)
  · intro p r ready
    apply kempeCoclosure_of_map EdgePerm.e321
    exact ready_coclosure (of_decide_eq_true ready)
  · exact select x y z q h

theorem boundary_repair (x y z q : Color) (h : Guard x y z q) :
    KempeCoclosure Terminal (trace (List.ofFn (boundary x y z q))) := by
  rw [← word_trace]
  exact source_repair x y z q h

end FourColor.StripPinchedRepair
