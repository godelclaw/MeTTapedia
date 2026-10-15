import Mettapedia.GraphTheory.FourColor.L0BoundaryMotionObstruction
import Mettapedia.GraphTheory.FourColor.IncidenceKempeSwitch
import Mettapedia.GraphTheory.Kempe.PairHistory
import Mettapedia.GraphTheory.Kempe.Boundary
import Mettapedia.GraphTheory.Kempe.Chain

/-! # Failure of an initial absorbed-hexagon supplier

A literal native L₀ shore has a Locked path colouring whose every current
bichromatic component meets a port. No boundary-avoiding preparation can
move it. Nevertheless every two-phase endpoint misses Ready, whereas three
actual current component switches reconstruct the larger rim.

The source replay checks the 40/44-vertex rotations and native endpoint
hypotheses. The statements here certify the actual incidence fields,
unrestricted lengths within each fixed-pair phase, and the explicit repair.
They refute neither persistent classwise blocking nor unrestricted L₀.
-/

namespace Mettapedia.GraphTheory.FourColor.L0HexagonSupplierObstruction

open FullereneL0ColourContract IncidenceKempeSwitch
open GoertzelV24ForkInterfaceSupport GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Vertex := Fin 36
abbrev Edge := Fin 57

def inc : Edge → Finset Vertex := ![{0, 1}, {0, 9}, {0, 18}, {1, 11}, {1, 16}, {2, 22}, {2, 30}, {3, 4}, {3, 23}, {4, 5}, {4, 12}, {5, 6}, {5, 10}, {6, 8}, {7, 8}, {7, 19}, {8, 9}, {9, 10}, {10, 14}, {11, 14}, {11, 35}, {12, 13}, {12, 24}, {13, 14}, {13, 26}, {15, 16}, {15, 22}, {15, 28}, {16, 17}, {17, 18}, {17, 21}, {18, 19}, {19, 20}, {20, 21}, {21, 22}, {23, 24}, {23, 27}, {24, 25}, {25, 26}, {25, 32}, {26, 34}, {27, 31}, {28, 29}, {28, 35}, {29, 30}, {29, 33}, {30, 31}, {31, 32}, {32, 33}, {33, 34}, {34, 35}, {20}, {7}, {6}, {3}, {27}, {2}]

def port : Fin 6 → Edge := ![51,52,53,54,55,56]

abbrev exterior := graph inc Finset.univ
abbrev Field := exterior.Coloring (Fin 3)

instance : DecidableRel exterior.Adj := by
  unfold exterior graph
  infer_instance

def initialAssignment : Edge → Fin 3 := ![1, 0, 2, 2, 0, 2, 1, 0, 2, 2, 1, 1, 0, 2, 0, 2, 1, 2, 1, 0, 1, 0, 2, 2, 1, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 0, 1, 1, 0, 2, 2, 0, 1, 2, 0, 2, 2, 1, 0, 1, 0, 2, 1, 0, 1, 2, 0]
def initial : Field := colouring inc Finset.univ initialAssignment (by decide +kernel)

def colour (c : Fin 3) : Color := ![red,blue,purple] c
def word (c : Edge → Fin 3) : Word := fun p => colour (c (port p))

private def pair : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]

private def initialChains : Fin 3 → Fin 2 → List Edge := ![![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54]], ![[55, 41, 46, 44, 45, 48, 39, 38, 40, 50, 43, 27, 25, 4, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53]], ![[51, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 13, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 15, 52], [54, 8, 36, 55]]]

private def bit (m : Fin 4) (i : Fin 2) : Bool := m.val.testBit i.val

private def firstLabel (j : Fin 3) (e : Edge) : Fin 2 :=
  if e ∈ initialChains j 0 then 0 else 1

private def firstAssignment (f : Fin 12) (e : Edge) : Fin 3 :=
  let j : Fin 3 := ⟨f.val / 4, by omega⟩
  let m : Fin 4 := ⟨f.val % 4, by omega⟩
  if bit m (firstLabel j e) then
    Equiv.swap (pair j).1 (pair j).2 (initialAssignment e)
  else initialAssignment e

private theorem first_proper : ∀ f, Proper inc Finset.univ (firstAssignment f) := by
  decide +kernel

private def first (f : Fin 12) : Field :=
  colouring inc Finset.univ (firstAssignment f) (first_proper f)

private def secondChains : Fin 12 → Fin 3 → Fin 3 → List Edge := ![![![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54], []], ![[55, 41, 46, 44, 45, 48, 39, 38, 40, 50, 43, 27, 25, 4, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53], []], ![[51, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 13, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 15, 52], [54, 8, 36, 55], []]], ![![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54], []], ![[52, 15, 31, 2, 0, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 16, 13, 53], [51, 33, 30, 28, 25, 26, 5, 6, 46, 41, 55], []], ![[51, 32, 15, 14, 13, 11, 9, 10, 22, 37, 39, 47, 46, 44, 45, 49, 40, 24, 23, 18, 17, 1, 2, 29, 30, 34, 5, 56], [54, 8, 36, 55], []]], ![![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54], []], ![[51, 32, 15, 14, 13, 11, 9, 10, 22, 37, 39, 47, 46, 44, 45, 49, 40, 24, 23, 18, 17, 1, 2, 29, 30, 34, 5, 56], [54, 8, 36, 55], []], ![[52, 15, 31, 2, 0, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 16, 13, 53], [51, 33, 30, 28, 25, 26, 5, 6, 46, 41, 55], []]], ![![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54], []], ![[51, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 13, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 15, 52], [54, 8, 36, 55], []], ![[55, 41, 46, 44, 45, 48, 39, 38, 40, 50, 43, 27, 25, 4, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53], []]], ![![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54], []], ![[55, 41, 46, 44, 45, 48, 39, 38, 40, 50, 43, 27, 25, 4, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53], []], ![[51, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 13, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 15, 52], [54, 8, 36, 55], []]], ![![[52, 14, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 32, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 53], [54, 8, 36, 55], []], ![[55, 41, 46, 44, 45, 48, 39, 38, 40, 50, 43, 27, 25, 4, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53], []], ![[52, 15, 31, 29, 28, 4, 0, 1, 16, 13, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54], [51, 33, 34, 26, 27, 42, 44, 6, 56], []]], ![![[52, 15, 31, 29, 28, 4, 0, 1, 16, 13, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54], [51, 33, 34, 26, 27, 42, 44, 6, 56], []], ![[55, 41, 46, 44, 45, 48, 39, 38, 40, 50, 43, 27, 25, 4, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53], []], ![[52, 14, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 32, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 53], [54, 8, 36, 55], []]], ![![[51, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 13, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 15, 52], [54, 8, 36, 55], []], ![[55, 41, 46, 44, 45, 48, 39, 38, 40, 50, 43, 27, 25, 4, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53], []], ![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54], []]], ![![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54], []], ![[55, 41, 46, 44, 45, 48, 39, 38, 40, 50, 43, 27, 25, 4, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53], []], ![[51, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 13, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 15, 52], [54, 8, 36, 55], []]], ![![[54, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53], []], ![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 55], []], ![[51, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 13, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 15, 52], [54, 8, 36, 55], []]], ![![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 55], []], ![[54, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53], []], ![[51, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 13, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 15, 52], [54, 8, 36, 55], []]], ![![[55, 41, 46, 44, 45, 48, 39, 38, 40, 50, 43, 27, 25, 4, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 1, 2, 29, 30, 34, 5, 56], [51, 32, 15, 14, 13, 53], []], ![[52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56], [53, 11, 12, 18, 19, 20, 50, 49, 48, 47, 41, 36, 35, 37, 38, 24, 21, 10, 7, 54], []], ![[51, 33, 30, 28, 25, 26, 5, 6, 46, 47, 39, 37, 22, 10, 9, 11, 13, 16, 17, 18, 23, 24, 40, 49, 45, 42, 43, 20, 3, 0, 2, 31, 15, 52], [54, 8, 36, 55], []]]]

private def secondLabel (f : Fin 12) (j : Fin 3) (p : Fin 6) : Fin 3 :=
  if port p ∈ secondChains f j 0 then 0
  else if port p ∈ secondChains f j 1 then 1 else 2

private theorem initial_chains : ∀ j i,
    (initialChains j i).IsChain exterior.Adj ∧
    (∀ e ∈ initialChains j i, initial e = (pair j).1 ∨ initial e = (pair j).2) ∧
    (∀ e ∈ initialChains j i, ∀ z, exterior.Adj e z →
      (initial z = (pair j).1 ∨ initial z = (pair j).2) → z ∈ initialChains j i) := by
  have connected : ∀ j i, (initialChains j i).IsChain exterior.Adj := by decide +kernel
  have active : ∀ j i, ∀ e ∈ initialChains j i,
      initial e = (pair j).1 ∨ initial e = (pair j).2 := by decide +kernel
  have saturated : ∀ j i, ∀ e ∈ initialChains j i, ∀ z, exterior.Adj e z →
      (initial z = (pair j).1 ∨ initial z = (pair j).2) → z ∈ initialChains j i := by
    unfold exterior graph
    decide +kernel
  exact fun j i => ⟨connected j i,active j i,saturated j i⟩

private theorem initial_coverage : ∀ j e,
    (initial e = (pair j).1 ∨ initial e = (pair j).2) →
    e ∈ initialChains j (firstLabel j e) := by decide +kernel

private theorem initial_ports : ∀ j i, ∃ p, port p ∈ initialChains j i := by
  decide +kernel

private theorem second_chains : ∀ f j i,
    (secondChains f j i).IsChain exterior.Adj ∧
    (∀ e ∈ secondChains f j i, first f e = (pair j).1 ∨ first f e = (pair j).2) := by
  decide +kernel

private theorem second_coverage : ∀ f j p,
    (first f (port p) = (pair j).1 ∨ first f (port p) = (pair j).2) →
    port p ∈ secondChains f j (secondLabel f j p) := by decide +kernel

private theorem normalize_pair (C D : Field) (r s : Fin 3)
    (pointwise : ∀ e, D e = C e ∨ D e = Equiv.swap r s (C e)) :
    ∃ j : Fin 3, ∀ e, D e = C e ∨ D e = Equiv.swap (pair j).1 (pair j).2 (C e) := by
  have choices : ∀ r s : Fin 3, r = s ∨
      ∃ j : Fin 3, ∀ c, Equiv.swap r s c = Equiv.swap (pair j).1 (pair j).2 c := by
    decide +kernel
  rcases choices r s with same | ⟨j,same⟩
  · subst s
    exact ⟨0,fun e => Or.inl (by simpa using pointwise e)⟩
  · exact ⟨j,fun e => (pointwise e).imp id (fun h => h.trans (same (C e)))⟩

private theorem changed_chain (C D : Field) (r s : Fin 3)
    (pointwise : ∀ e, D e = C e ∨ D e = Equiv.swap r s (C e))
    (xs : List Edge) (connected : xs.IsChain exterior.Adj)
    (active : ∀ e ∈ xs, C e = r ∨ C e = s) {e : Edge} (member : e ∈ xs) :
    D e ≠ C e ↔ D (xs.headD 0) ≠ C (xs.headD 0) := by
  have chain : xs.IsChain (fun x y => (D x ≠ C x ↔ D y ≠ C y)) :=
    connected.imp_of_mem_imp fun u v hu hv edge =>
      ⟨fun h => C.changed_neighbour_of_pointwise_swap D r s pointwise h edge (active v hv),
       fun h => C.changed_neighbour_of_pointwise_swap D r s pointwise h edge.symm (active u hu)⟩
  cases xs with
  | nil => simp at member
  | cons root rest =>
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact (chain.rel_cons member).symm

private theorem chain_endpoint {I P : Type*} (C D : Field) (r s : Fin 3)
    (pointwise : ∀ e, D e = C e ∨ D e = Equiv.swap r s (C e))
    (chains : I → List Edge) (ports : P → Edge) (labels : P → I)
    (connected : ∀ i, (chains i).IsChain exterior.Adj)
    (active : ∀ i e, e ∈ chains i → C e = r ∨ C e = s)
    (covered : ∀ p, (C (ports p) = r ∨ C (ports p) = s) → ports p ∈ chains (labels p)) :
    ∃ bits : I → Bool, ∀ p, D (ports p) =
      if bits (labels p) then Equiv.swap r s (C (ports p)) else C (ports p) := by
  classical
  refine ⟨fun i => decide (D ((chains i).headD 0) ≠ C ((chains i).headD 0)),?_⟩
  intro p
  by_cases ha : C (ports p) = r ∨ C (ports p) = s
  · have same := changed_chain C D r s pointwise _ (connected _) (active _) (covered p ha)
    split_ifs with h
    · exact (pointwise (ports p)).resolve_left (same.mpr (of_decide_eq_true h))
    · by_contra changed
      apply h
      exact decide_eq_true (same.mp changed)
  · have h1 : C (ports p) ≠ r := fun h => ha (Or.inl h)
    have h2 : C (ports p) ≠ s := fun h => ha (Or.inr h)
    have fixed := pointwise (ports p)
    simp only [Equiv.swap_apply_of_ne_of_ne h1 h2, or_self] at fixed
    simp only [Equiv.swap_apply_of_ne_of_ne h1 h2, ite_self]
    exact fixed

private theorem first_endpoint (D : Field) (r s : Fin 3)
    (pointwise : ∀ e, D e = initial e ∨ D e = Equiv.swap r s (initial e)) :
    ∃ f, D = first f := by
  obtain ⟨j,pointwise⟩ := normalize_pair initial D r s pointwise
  obtain ⟨bits,values⟩ := chain_endpoint initial D (pair j).1 (pair j).2 pointwise
    (initialChains j) id (firstLabel j)
    (fun i => (initial_chains j i).1) (fun i => (initial_chains j i).2.1)
    (initial_coverage j)
  have encodes : ∀ bits : Fin 2 → Bool, ∃ m : Fin 4, ∀ i, bits i = bit m i := by
    decide +kernel
  obtain ⟨m,encoded⟩ := encodes bits
  change ∀ e, D e = if bits (firstLabel j e) then
    Equiv.swap (pair j).1 (pair j).2 (initial e) else initial e at values
  refine ⟨⟨j.val*4+m.val,by omega⟩,?_⟩
  apply DFunLike.ext
  intro e
  rw [values e,encoded]
  have certificate : ∀ (j : Fin 3) (m : Fin 4) (e : Edge),
      first ⟨j.val*4+m.val,by omega⟩ e =
        if bit m (firstLabel j e) then Equiv.swap (pair j).1 (pair j).2 (initial e)
        else initial e := by decide +kernel
  exact (certificate j m e).symm

private def SeedReady (w : Word) : Prop :=
  (∃ s z, NewExtension w (seedEdges w s z)) ∨
    ∃ pair reversed kind, w = L0RimCoclosure.patternWord pair reversed kind
  deriving Decidable

private theorem seedReady_iff (w : Word) : SeedReady w ↔ L0RimCoclosure.Ready w := by
  constructor
  · rintro (⟨s,z,h⟩ | h)
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr h
  · rintro (⟨x,h⟩ | h)
    · exact Or.inl ⟨x 7,x 8,by simpa only [← extension_seed h] using h⟩
    · exact Or.inr h

private def secondWord (f : Fin 12) (j : Fin 3) (bits : Fin 3 → Bool) : Word :=
  fun p => colour (if bits (secondLabel f j p) then
    Equiv.swap (pair j).1 (pair j).2 (first f (port p)) else first f (port p))

private theorem all_second_words_fail : ∀ f j bits, ¬ SeedReady (secondWord f j bits) := by
  decide +kernel

/-- Each phase has arbitrary finite length and may switch closed components.
The actual complete intermediate colouring is shared by the two phases. -/
theorem no_two_phases (D E : Field) (a b r s : Fin 3)
    (firstPhase : Relation.ReflTransGen (SimpleGraph.KempePairHistory.Step a b) initial D)
    (secondPhase : Relation.ReflTransGen (SimpleGraph.KempePairHistory.Step r s) D E) :
    ¬ L0RimCoclosure.Ready (word E) := by
  obtain ⟨f,rfl⟩ := first_endpoint D a b (SimpleGraph.KempePairHistory.pointwise firstPhase)
  obtain ⟨j,pointwise⟩ := normalize_pair (first f) E r s
    (SimpleGraph.KempePairHistory.pointwise secondPhase)
  obtain ⟨bits,values⟩ := chain_endpoint (first f) E (pair j).1 (pair j).2 pointwise
    (secondChains f j) port (secondLabel f j)
    (fun i => (second_chains f j i).1) (fun i => (second_chains f j i).2)
    (second_coverage f j)
  have same : word E = secondWord f j bits := by
    funext p
    exact congrArg colour (values p)
  rw [same]
  exact fun ready => all_second_words_fail f j bits ((seedReady_iff _).mpr ready)

def boundary : Set Edge := Set.range port

/-- All actual maximal current components meet the six ports. In particular
there is no wholly internal alternating facial hexagon. -/
theorem initial_transparent : initial.IsTransparent boundary := by
  intro r s distinct K
  have choices : ∀ r s : Fin 3, r ≠ s → ∃ j : Fin 3,
      ∀ c, (c = r ∨ c = s) ↔ (c = (pair j).1 ∨ c = (pair j).2) := by decide +kernel
  obtain ⟨j,same⟩ := choices r s distinct
  obtain ⟨x,hx,rfl⟩ := initial.exists_eq_mk_of_kempeComponent K
  obtain ⟨p,hp⟩ := initial_ports j (firstLabel j x)
  have member := initial_coverage j x ((same _).mp hx)
  obtain ⟨hc,ha,hs⟩ := initial_chains j (firstLabel j x)
  have active : ∀ e ∈ initialChains j (firstLabel j x), initial e = r ∨ initial e = s :=
    fun e he => (same _).mpr (ha e he)
  have saturated : ∀ e ∈ initialChains j (firstLabel j x), ∀ z, exterior.Adj e z →
      (initial z = r ∨ initial z = s) → z ∈ initialChains j (firstLabel j x) :=
    fun e he z edge hz => hs e he z edge ((same _).mp hz)
  refine ⟨port p,?_,⟨p,rfl⟩⟩
  exact (initial.kempe_component_iff_mem_chain r s _ _ hc active saturated member
    (initial.mem_kempeComponentSet_self hx) (port p)).mpr hp

theorem no_boundary_avoiding_preparation {D : Field}
    (history : Relation.ReflTransGen (exterior.KempeStepAvoiding boundary) initial D) : D = initial :=
  initial_transparent.eq_of_reflTransGen (Set.Subset.refl _) history

theorem initial_locked : word initial = L0BoundaryMotionObstruction.lockedWord := by decide +kernel

theorem initial_extends_path : OldExtension (word initial) ![blue,red,purple] := by decide +kernel

def after1Chain : List Edge := [52, 14, 16, 1, 0, 4, 28, 29, 31, 32, 33, 34, 26, 27, 42, 44, 6, 56]
def after1Assignment (e : Edge) : Fin 3 :=
  if e ∈ after1Chain then Equiv.swap 0 1 (initialAssignment e) else initialAssignment e
def after1 : Field := colouring inc Finset.univ after1Assignment (by decide +kernel)
def after1Component : (initial.bicoloredSubgraph 0 1).ConnectedComponent :=
  (initial.bicoloredSubgraph 0 1).connectedComponentMk ⟨52,Or.inr rfl⟩

theorem after1_is_actual : after1 = initial.swapOnKempeComponent 0 1 after1Component := by
  apply DFunLike.ext
  intro e
  rw [initial.swap_apply_of_chain 0 1 after1Component after1Chain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (52 : Edge) ∈ after1Chain)
    (initial.mem_kempeComponentSet_self (Or.inr rfl)) e]
  revert e
  decide +kernel

def after2Chain : List Edge := [52, 15, 31, 2, 0, 3, 19, 23, 21, 22, 35, 8, 7, 9, 12, 17, 16, 13, 53]
def after2Assignment (e : Edge) : Fin 3 :=
  if e ∈ after2Chain then Equiv.swap 0 2 (after1Assignment e) else after1Assignment e
def after2 : Field := colouring inc Finset.univ after2Assignment (by decide +kernel)
def after2Component : (after1.bicoloredSubgraph 0 2).ConnectedComponent :=
  (after1.bicoloredSubgraph 0 2).connectedComponentMk ⟨52,Or.inl rfl⟩

theorem after2_is_actual : after2 = after1.swapOnKempeComponent 0 2 after2Component := by
  apply DFunLike.ext
  intro e
  rw [after1.swap_apply_of_chain 0 2 after2Component after2Chain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (52 : Edge) ∈ after2Chain)
    (after1.mem_kempeComponentSet_self (Or.inl rfl)) e]
  revert e
  decide +kernel

def after3Chain : List Edge := [51, 32, 31, 29, 30, 34, 5, 56]
def after3Assignment (e : Edge) : Fin 3 :=
  if e ∈ after3Chain then Equiv.swap 1 2 (after2Assignment e) else after2Assignment e
def after3 : Field := colouring inc Finset.univ after3Assignment (by decide +kernel)
def after3Component : (after2.bicoloredSubgraph 1 2).ConnectedComponent :=
  (after2.bicoloredSubgraph 1 2).connectedComponentMk ⟨51,Or.inr rfl⟩

theorem after3_is_actual : after3 = after2.swapOnKempeComponent 1 2 after3Component := by
  apply DFunLike.ext
  intro e
  rw [after2.swap_apply_of_chain 1 2 after3Component after3Chain
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (51 : Edge) ∈ after3Chain)
    (after2.mem_kempeComponentSet_self (Or.inr rfl)) e]
  revert e
  decide +kernel

theorem physical_history : Relation.ReflTransGen exterior.KempeStep initial after3 := by
  have h1 : exterior.KempeStep initial after1 := ⟨0,1,after1Component,after1_is_actual⟩
  have h2 : exterior.KempeStep after1 after2 := ⟨0,2,after2Component,after2_is_actual⟩
  have h3 : exterior.KempeStep after2 after3 := ⟨1,2,after3Component,after3_is_actual⟩
  exact ((Relation.ReflTransGen.single h1).tail h2).tail h3

theorem terminal_extension : NewExtension (word after3)
    ![purple,red,blue,red,purple,red,blue,red,blue] := by decide +kernel

theorem literal_rim_reconstruction : Nonempty (Col expanded (word after3)) :=
  L0RimCoclosure.literal_rim terminal_extension

end Mettapedia.GraphTheory.FourColor.L0HexagonSupplierObstruction
