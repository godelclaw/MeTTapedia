import MettapediaFourColor.JunctionFiveGeometry

/-!
# One complete field supplies both outgoing strip states

The incoming state and all three exterior palettes are fixed. Both output
states are selected together from a single proper colouring of the actual
triangular-grid patch. Every boundary vertex retains its prescribed colour.
-/
namespace FourColor.JunctionFive
open TriangularColourFlux JunctionStripPatterns JunctionFiveData

lemma allFin_iff (n : ℕ) (f : Fin n → Bool) :
    allFin n f = true ↔ ∀ i, f i = true := by simp [allFin]

lemma row_checked (c : Context) (s : State) :
    PackedColourChecker.proper (witnessCode (row c s)) 249 edgeWord = true ∧
    PackedColourChecker.agrees 97 (witnessCode (row c s)) (requiredCode (row c s)) = true := by
  have checked := JunctionFiveChecked.checked
    ⟨row c s,by unfold row; exact Nat.mod_lt _ (by decide)⟩
  simpa only [JunctionFiveChecked.valid,Bool.and_eq_true] using checked

lemma witness_on_edge (c : Context) (s : State) (i : Fin 249) :
    witness c s (edge i).1 ≠ witness c s (edge i).2 := by
  have distinct := PackedColourChecker.proper_sound _ _ _ (row_checked c s).1 i.val i.isLt
  intro same
  apply distinct
  have values := congrArg Fin.val same
  simpa only [witness,edge,Nat.mod_eq_of_lt (endpoint_bounds i).1,
    Nat.mod_eq_of_lt (endpoint_bounds i).2,PackedColourChecker.colour,
    PackedColourChecker.digit] using values

def colouring (c : Context) (s : State) : graph.Coloring Colour :=
  .mk (witness c s) (by
    intro v w adjacent
    have ne := witness_on_edge c s ⟨locate v w % 249,Nat.mod_lt _ (by decide)⟩
    rcases edge_complete v w adjacent with same | same
    · change edge _ = (v,w) at same
      simpa only [same] using ne
    · change edge _ = (w,v) at same
      exact (show witness c s w ≠ witness c s v by simpa only [same] using ne).symm)

lemma required_value (c : Context) (s : State) (v : Vertex) (a : Colour)
    (same : required c s v = a.val) : witness c s v = a := by
  have small : PackedColourChecker.digit 5 (requiredCode (row c s)) v.val ≠ 4 := by
    change required c s v ≠ 4
    rw [same]
    omega
  have actual := PackedColourChecker.agrees_sound _ _ _ (row_checked c s).2 v.val v.isLt small
  apply Fin.ext
  exact actual.trans same

lemma boundary_contract (c : Context) (s : State) (admitted : phase s = portPhase c 0) :
    (∀ v : Vertex, sector v < 3 → required c s v = (exterior c v).val) ∧
    (∀ j : Fin 7, required c s (atPort 0 j) = (expected c 0 s j).val) ∧
    (∀ p : Fin 2, phase (output c s p) = portPhase c p.succ ∧
      ∀ j : Fin 7, required c s (atPort p.succ j) =
        (expected c p.succ (output c s p) j).val) := by
  have checked := (allFin_iff 13 _).mp (boundaryChecked c) s
  have result :
      (∀ v : Vertex, 3 ≤ sector v ∨ required c s v = (exterior c v).val) ∧
      (∀ j : Fin 7, required c s (atPort 0 j) = (expected c 0 s j).val) ∧
      (∀ p : Fin 2, phase (output c s p) = portPhase c p.succ ∧
        ∀ j : Fin 7, required c s (atPort p.succ j) =
          (expected c p.succ (output c s p) j).val) := by
    simpa [checkBoundary,admitted,allFin_iff,Bool.and_eq_true,and_assoc] using checked
  exact ⟨fun v hv => (result.1 v).resolve_left (by omega),result.2⟩

/-- No independently chosen marginal port colourings occur in this result. -/
theorem joint_repair (c : Context) (s : State) (admitted : phase s = portPhase c 0) :
    ∃ (out : Fin 2 → State) (C : graph.Coloring Colour),
      (∀ v : Vertex, sector v < 3 → C v = exterior c v) ∧
      (∀ j : Fin 7, C (atPort 0 j) = expected c 0 s j) ∧
      (∀ p : Fin 2, phase (out p) = portPhase c p.succ ∧
        ∀ j : Fin 7, C (atPort p.succ j) = expected c p.succ (out p) j) := by
  have boundary := boundary_contract c s admitted
  refine ⟨output c s,colouring c s,?_,?_,?_⟩
  · intro v exterior
    exact required_value c s v _ (boundary.1 v exterior)
  · intro j
    exact required_value c s _ _ (boundary.2.1 j)
  · intro p
    refine ⟨(boundary.2.2 p).1,?_⟩
    intro j
    exact required_value c s _ _ ((boundary.2.2 p).2 j)

end FourColor.JunctionFive
