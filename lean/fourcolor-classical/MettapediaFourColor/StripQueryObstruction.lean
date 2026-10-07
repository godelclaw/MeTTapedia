import MettapediaFourColor.StripQueryChoices

/-!
# Static repair obstruction and adaptive reconstruction

Connected-chain readback exhausts the one-pair and complementary-pair
choices on the high-port sphere. Arbitrary corner preparation before and
after still cannot extend the source. A fresh component interpretation
supplies the successful sequential history and whole-map reconstruction.
-/

namespace FourColor.StripQueryObstruction

open Color SimpleGraph StripHighPortExample

def cornersOnly (C D : exterior.Coloring Color) : Prop :=
  ∀ v, v ≠ 1 → v ≠ 4 → D v = C v

theorem corners_admissible (C D : exterior.Coloring Color) (h : cornersOnly C D) :
    admissible C (D 1) (D 4) := by
  have apart (u v : Fin 31) (edge : exterior.Adj u v) (h1 : v ≠ 1) (h4 : v ≠ 4) :
      D u ≠ C v := by
    rw [← h v h1 h4]
    exact D.valid edge
  exact ⟨apart 1 0 (by decide) (by decide) (by decide),
    apart 1 2 (by decide) (by decide) (by decide),
    apart 1 15 (by decide) (by decide) (by decide),
    apart 4 3 (by decide) (by decide) (by decide),
    apart 4 5 (by decide) (by decide) (by decide),
    apart 4 24 (by decide) (by decide) (by decide)⟩

theorem preparation_options (P : exterior.Coloring Color) (h : cornersOnly (state 0) P) :
    ∃ p : Bool, P = prepared p := by
  have guards := corners_admissible (state 0) P h
  have options : (P 1 = c1 ∨ P 1 = c3) ∧ P 4 = c1 :=
    (by decide +kernel : ∀ x y : Color,
      admissible (state 0) x y → (x = c1 ∨ x = c3) ∧ y = c1) (P 1) (P 4) guards
  rcases options with ⟨one,four⟩
  rcases one with one | one
  · refine ⟨false,?_⟩
    ext v
    by_cases h1 : v = 1
    · subst v; exact one
    · by_cases h4 : v = 4
      · subst v; exact four
      · change P v = preparedValues false v
        simpa only [preparedValues,ite_eq_right h1] using h v h1 h4
  · refine ⟨true,?_⟩
    ext v
    by_cases h1 : v = 1
    · subst v; exact one
    · by_cases h4 : v = 4
      · subst v; exact four
      · change P v = preparedValues true v
        simpa only [preparedValues,ite_eq_right h1] using h v h1 h4

/-- This proper starting colouring defeats every one-pair union, even with
arbitrary preparation of the two corners before and after. The same theorem
also excludes static complementary-pair unions: modes six through eight
represent the three matchings on the original prepared palette. -/
theorem no_static_repair (P D E : exterior.Coloring Color) (m : Fin 9)
    (before : cornersOnly (state 0) P)
    (hpair : ∀ v, D v = P v ∨ D v = scheme m (P v))
    (after : cornersOnly D E) :
    ¬ ∃ K : TriangleStripAnchors.input0099.graph.Coloring Color,
      ∀ i, K (StripResponseSummary.port i) = E (port i) := by
  obtain ⟨p,rfl⟩ := preparation_options P before
  obtain ⟨bits,values⟩ := compact_readback p m D hpair
  let q := queryValues p m (compactBits m bits)
  have readValue (v : Fin 31) (seen : v ∈ observed) : D v = q v := values v seen
  have guards : admissible q (E 1) (E 4) := by
    have h := corners_admissible D E after
    change admissible q (E 1) (E 4)
    unfold admissible at h ⊢
    simpa only [readValue 0 (by decide),readValue 2 (by decide),readValue 15 (by decide),
      readValue 3 (by decide),readValue 5 (by decide),readValue 24 (by decide)] using h
  have sameBoundary : (fun i => E (port i)) = endBoundary q (E 1) (E 4) := by
    funext i
    by_cases h1 : i = 1
    · subst i; rfl
    · by_cases h4 : i = 4
      · subst i; rfl
      · have p1 : port i ≠ 1 := fun h => h1 (Fin.ext (congrArg (fun v : Fin 31 => v.val) h))
        have p4 : port i ≠ 4 := fun h => h4 (Fin.ext (congrArg (fun v : Fin 31 => v.val) h))
        have seen : port i ∈ observed :=
          (by decide +kernel : ∀ i : Fin 11, i ≠ 1 → i ≠ 4 → port i ∈ observed) i h1 h4
        simpa only [endBoundary,ite_eq_right h1,ite_eq_right h4] using
          (after (port i) p1 p4).trans (readValue (port i) seen)
  rintro ⟨K,agree⟩
  have valid := StripResponseSummary.valid_of_colouring _ K agree
  have terminal := (StripResponseSummary.terminal_iff _).mpr ⟨_,valid⟩
  have accepted := (StripSourceDecision.accepts_correct _).mpr terminal
  rw [sameBoundary] at accepted
  have rejected := blocked_checked p m bits (E 1) (E 4) guards
  exact Bool.false_ne_true (rejected.symm.trans accepted)

/-- The failed static policies do not obstruct an adaptive physical history.
The endpoint is glued to the same exterior assignment on every vertex. -/
theorem adaptive_repair : ∃ K : ambient.Coloring Color,
    Nonempty (Mettapedia.GraphTheory.FourColor.KempeChainCertificate.History (state 0) (state 3)) ∧
    ∀ v, K (includeExterior v) = state 3 v := by
  obtain ⟨K,agree⟩ := reconstructed
  exact ⟨K,⟨repair⟩,agree⟩

end FourColor.StripQueryObstruction
