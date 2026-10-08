import MettapediaFourColor.StripSourceExtension
import Mettapedia.GraphTheory.Kempe.NeighborRelease

/-!
# A neighbour-controlled repair of the path-fold strip

One actual one/zero component changes three neighbours of boundary port
two. Its old neighbours have colours one or two, so no zero-coloured
neighbour can enter. Port two becomes a singleton one/three component.
The second switch and one common core formula reconstruct the source over
the stated colour-list domain. Intermediate colourings need not remain
compatible with the auxiliary fold.

The component connections are explicit. A five-neighbour reading derives
the release conditions, but universal selection and occurrence supply
remain separate obligations.
-/

namespace FourColor.StripNeighbourRepair

open SimpleGraph Color StripResponseSummary StripSourceExtension
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

def before : Fin 11 → Finset Color :=
  ![{c0,c1,c3},{c1},{c3},{c1},{c3},{c2,c3},{c1},
    {c0,c1,c2},{c1},{c0,c2},{c3}]
def after : Fin 11 → Finset Color :=
  ![{c0,c1,c3},{c0},{c1},{c0},{c3},{c2,c3},{c0},
    {c0,c1,c2},{c1},{c0,c2},{c3}]
def moving : List (Fin 11) := [1,3,6]
def retained : List (Fin 11) := [8,9]
def coreColour : Fin 8 → Color := ![c3,c0,c2,c1,c3,c3,c1,c2]

theorem list_step : ∀ (i : Fin 11) (x : Color) (switching : Bool),
    i ≠ 2 → x ∈ before i → (i ∈ moving → switching = true) →
    (i ∈ retained → switching = false) →
    (if switching then Equiv.swap c1 c0 x else x) ∈ after i := by
  decide +kernel

theorem core_edges : ∀ e ∈ edges, coreColour e.1 ≠ coreColour e.2 := by
  decide +kernel
theorem core_lists : ∀ v i, i ∈ attachments v →
    ∀ x ∈ after i, coreColour v ≠ x := by decide +kernel

theorem core_valid (b : Boundary) (fits : ∀ i, b i ∈ after i) : ValidCore b coreColour :=
  ⟨fun v i hi => core_lists v i hi _ (fits i),core_edges⟩

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]
  (C : G.Coloring Color) (ports : Fin 11 → V)
  (initial : ∀ i, C (ports i) ∈ before i)
  (K : (C.bicoloredSubgraph c1 c0).ConnectedComponent)
  (m1 : ports 1 ∈ C.kempeComponentSet c1 c0 K)
  (m3 : ports 3 ∈ C.kempeComponentSet c1 c0 K)
  (m6 : ports 6 ∈ C.kempeComponentSet c1 c0 K)
  (n8 : ports 8 ∉ C.kempeComponentSet c1 c0 K)
  (embedding : ∀ i j, TriangleStripAnchors.input0099.graph.Adj (port i) (port j) →
    G.Adj (ports i) (ports j))

include initial n8 embedding in
omit [DecidableEq V] in
theorem nine_outside : ports 9 ∉ C.kempeComponentSet c1 c0 K := by
  intro hit
  have active := C.mem_bicoloredSet_of_mem_kempeComponentSet hit
  have choices : C (ports 9) = c0 ∨ C (ports 9) = c2 := by
    simpa [before] using initial 9
  have nine : C (ports 9) = c0 := by
    rcases choices with h | h
    · exact h
    · rcases active with h' | h' <;> simp_all
  have eight : C (ports 8) = c1 := by simpa [before] using initial 8
  exact n8 (C.mem_kempeComponentSet_of_adj hit
    (embedding 9 8 (by decide +kernel)) (Or.inl eight))

include initial m1 m3 m6 n8 embedding in
omit [DecidableEq V] in
theorem port_guards : (∀ i ∈ moving, ports i ∈ C.kempeComponentSet c1 c0 K) ∧
    ∀ i ∈ retained, ports i ∉ C.kempeComponentSet c1 c0 K := by
  constructor
  · intro i hi
    simp only [moving,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact m1
    · exact m3
    · exact m6
  · intro i hi
    simp only [retained,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact n8
    · exact nine_outside C ports initial K n8 embedding

variable
  (exits : ∀ y, G.Adj (ports 2) y → C y = c1 → y ∈ C.kempeComponentSet c1 c0 K)
  (no_entry : ∀ y ∈ C.kempeComponentSet c1 c0 K, G.Adj (ports 2) y → C y ≠ c0)

include initial in
omit [DecidableEq V] in
theorem root_colour : C (ports 2) = c3 := by simpa [before] using initial 2

noncomputable def released : G.Coloring Color :=
  (KempeNeighborRelease.second C c1 c0 c3 K (ports 2) (root_colour C ports initial)
    (by decide) (by decide) (by decide) exits no_entry).swap

noncomputable def history : History C (released C ports initial K exits no_entry) :=
  KempeNeighborRelease.history C c1 c0 c3 K (ports 2) (root_colour C ports initial)
    (by decide) (by decide) (by decide) exits no_entry

omit [DecidableEq V] in
theorem history_length : (history C ports initial K exits no_entry).length = 2 := rfl

theorem released_apply (x : V) : released C ports initial K exits no_entry x =
    if x = ports 2 then c1 else (C.swapOnKempeComponent c1 c0 K) x :=
  KempeNeighborRelease.endpoint C c1 c0 c3 K (ports 2) (root_colour C ports initial)
    (by decide) (by decide) (by decide) exits no_entry x

include m1 m3 m6 n8 embedding in
theorem after_lists (injective : Function.Injective ports) (i : Fin 11) :
    released C ports initial K exits no_entry (ports i) ∈ after i := by
  classical
  have guards := port_guards C ports initial K m1 m3 m6 n8 embedding
  by_cases root : i = 2
  · subst i
    simp only [released_apply,ite_true]
    simp [after]
  · have apart : ports i ≠ ports 2 := fun h => root (injective h)
    rw [released_apply,ite_eq_right apart]
    by_cases hit : ports i ∈ C.kempeComponentSet c1 c0 K
    · rw [C.swapOnKempeComponent_apply_of_mem hit]
      exact list_step i _ true root (initial i) (fun _ => rfl)
        (fun hi => (guards.2 i hi hit).elim)
    · rw [C.swapOnKempeComponent_apply_of_not_mem hit]
      exact list_step i _ false root (initial i)
        (fun hi => (hit (guards.1 i hi)).elim) (fun _ => rfl)

include initial m1 m3 m6 n8 embedding exits no_entry in
theorem repair (injective : Function.Injective ports) :
    ∃ D : G.Coloring Color, ∃ h : History C D, h.length = 2 ∧
      ∃ k : TriangleStripAnchors.input0099.graph.Coloring Color,
        ∀ i, k (port i) = D (ports i) := by
  classical
  let D := released C ports initial K exits no_entry
  have fits := after_lists C ports initial K m1 m3 m6 n8 embedding exits no_entry injective
  let k := colouring (fun i => D (ports i)) coreColour
    (fun i j edge => D.valid (embedding i j edge)) (core_valid _ fits)
  refine ⟨D,history C ports initial K exits no_entry,rfl,k,?_⟩
  intro i
  change completeColour (fun j => D (ports j)) coreColour (port i) = D (ports i)
  exact colour_port _ _ i

include initial m1 m3 in
omit m6 n8 embedding exits no_entry in
omit [DecidableEq V] in
/-- A literal five-neighbour reading supplies both old-state release
conditions. The two colour-two neighbours are unaffected by the switch. -/
theorem guards_of_five_neighbours (u w z : V)
    (covers : ∀ y, G.Adj (ports 2) y →
      y = ports 1 ∨ y = ports 3 ∨ y = u ∨ y = w ∨ y = z)
    (cu : C u = c1) (cw : C w = c2) (cz : C z = c2)
    (mu : u ∈ C.kempeComponentSet c1 c0 K) :
    (∀ y, G.Adj (ports 2) y → C y = c1 → y ∈ C.kempeComponentSet c1 c0 K) ∧
    (∀ y ∈ C.kempeComponentSet c1 c0 K, G.Adj (ports 2) y → C y ≠ c0) := by
  have one : C (ports 1) = c1 := by simpa [before] using initial 1
  have three : C (ports 3) = c1 := by simpa [before] using initial 3
  constructor
  · intro y edge colour
    rcases covers y edge with rfl | rfl | rfl | rfl | rfl
    · exact m1
    · exact m3
    · exact mu
    · simp_all
    · simp_all
  · intro y _ edge
    rcases covers y edge with rfl | rfl | rfl | rfl | rfl <;> simp_all

end FourColor.StripNeighbourRepair
