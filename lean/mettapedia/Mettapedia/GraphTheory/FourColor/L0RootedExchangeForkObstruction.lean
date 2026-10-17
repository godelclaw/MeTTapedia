import Mettapedia.GraphTheory.FourColor.L0CanonicalObstruction
import Mettapedia.GraphTheory.FourColor.IncidenceKempeSwitch
import Mettapedia.GraphTheory.Kempe.PairHistory
import Mettapedia.GraphTheory.Kempe.Chain

/-! # Both rooted exchange orders can miss the finishing domain

One proper canonical shore field has an actual two-pentagon marked side.
Neither of the two rooted mixed-pair orders reaches Ready. Their endpoints
share all six port colours while differing on twenty-eight literal edges.
Every initial fixed-pair phase also misses Ready, including arbitrarily
many switches and closed components.

The accompanying replay verifies the original 58-vertex rotation, the
62-vertex replacement and the marked region. This module certifies the
same incidence fields and four actual maximal-component operations. No
permanent class trap or unrestricted L0 refutation is asserted. A different
colour pair at the same first intermediate field reconstructs the larger
rim; that successful choice is certified here as well.
-/
namespace Mettapedia.GraphTheory.FourColor.L0RootedExchangeForkObstruction

open _root_.SimpleGraph FullereneL0ColourContract IncidenceKempeSwitch
open L0CanonicalObstruction L0RimCoclosure

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192

abbrev Vertex := Fin 58
abbrev Edge := Fin 84

def inc : Edge → Finset Vertex := ![{0, 7}, {0, 44}, {0, 46}, {1, 3}, {1, 20}, {2, 5}, {2, 12}, {2, 27}, {3, 18}, {3, 33}, {4, 5}, {4, 14}, {4, 23}, {5, 25}, {6, 7}, {6, 14}, {6, 21}, {7, 8}, {8, 9}, {8, 13}, {9, 10}, {9, 57}, {10, 11}, {10, 28}, {11, 12}, {11, 38}, {12, 13}, {13, 14}, {15, 16}, {15, 26}, {15, 35}, {16, 17}, {16, 34}, {17, 18}, {17, 24}, {18, 19}, {19, 20}, {19, 22}, {20, 29}, {21, 22}, {21, 45}, {22, 23}, {23, 24}, {24, 25}, {25, 26}, {26, 27}, {27, 37}, {28, 39}, {28, 55}, {29, 30}, {29, 45}, {30, 43}, {33, 34}, {34, 51}, {35, 36}, {35, 52}, {36, 37}, {36, 40}, {37, 38}, {38, 39}, {39, 40}, {40, 54}, {42, 43}, {42, 47}, {43, 44}, {44, 45}, {46, 47}, {46, 57}, {47, 48}, {48, 49}, {48, 56}, {49, 53}, {51, 52}, {52, 53}, {53, 54}, {54, 55}, {55, 56}, {56, 57}, {30}, {42}, {49}, {51}, {33}, {1}]
def neighbours : Edge → List Edge := ![[1, 2, 14, 17], [0, 2, 64, 65], [0, 1, 66, 67], [4, 8, 9, 83], [3, 36, 38, 83], [6, 7, 10, 13], [5, 7, 24, 26], [5, 6, 45, 46], [3, 9, 33, 35], [3, 8, 52, 82], [5, 11, 12, 13], [10, 12, 15, 27], [10, 11, 41, 42], [5, 10, 43, 44], [0, 15, 16, 17], [11, 14, 16, 27], [14, 15, 39, 40], [0, 14, 18, 19], [17, 19, 20, 21], [17, 18, 26, 27], [18, 21, 22, 23], [18, 20, 67, 77], [20, 23, 24, 25], [20, 22, 47, 48], [6, 22, 25, 26], [22, 24, 58, 59], [6, 19, 24, 27], [11, 15, 19, 26], [29, 30, 31, 32], [28, 30, 44, 45], [28, 29, 54, 55], [28, 32, 33, 34], [28, 31, 52, 53], [8, 31, 34, 35], [31, 33, 42, 43], [8, 33, 36, 37], [4, 35, 37, 38], [35, 36, 39, 41], [4, 36, 49, 50], [16, 37, 40, 41], [16, 39, 50, 65], [12, 37, 39, 42], [12, 34, 41, 43], [13, 34, 42, 44], [13, 29, 43, 45], [7, 29, 44, 46], [7, 45, 56, 58], [23, 48, 59, 60], [23, 47, 75, 76], [38, 50, 51, 78], [38, 40, 49, 65], [49, 62, 64, 78], [9, 32, 53, 82], [32, 52, 72, 81], [30, 55, 56, 57], [30, 54, 72, 73], [46, 54, 57, 58], [54, 56, 60, 61], [25, 46, 56, 59], [25, 47, 58, 60], [47, 57, 59, 61], [57, 60, 74, 75], [51, 63, 64, 79], [62, 66, 68, 79], [1, 51, 62, 65], [1, 40, 50, 64], [2, 63, 67, 68], [2, 21, 66, 77], [63, 66, 69, 70], [68, 70, 71, 80], [68, 69, 76, 77], [69, 73, 74, 80], [53, 55, 73, 81], [55, 71, 72, 74], [61, 71, 73, 75], [48, 61, 74, 76], [48, 70, 75, 77], [21, 67, 70, 76], [49, 51], [62, 63], [69, 71], [53, 72], [9, 52], [3, 4]]
abbrev exterior := graph inc Finset.univ
abbrev Field := exterior.Coloring (Fin 3)
instance : DecidableRel exterior.Adj := by unfold exterior graph; infer_instance
private theorem neighbours_iff : ∀ e f, exterior.Adj e f ↔ f ∈ neighbours e := by decide +kernel
def assignments : Fin 5 → Edge → Fin 3 := ![![0, 2, 1, 1, 2, 1, 0, 2, 0, 2, 0, 2, 1, 2, 1, 0, 2, 2, 1, 0, 0, 2, 2, 1, 1, 0, 2, 1, 1, 2, 0, 0, 2, 2, 1, 1, 0, 2, 1, 1, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 2, 2, 1, 0, 2, 1, 0, 1, 2, 1, 2, 0, 1, 0, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 1, 2, 2, 1, 0, 0], ![0, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 2, 1, 0, 2, 2, 1, 0, 0, 2, 2, 1, 1, 0, 2, 1, 1, 2, 0, 0, 2, 2, 1, 0, 1, 2, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 2, 1, 2, 2, 1, 0, 2, 1, 0, 1, 2, 1, 2, 0, 1, 0, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 0, 2, 2, 1, 0, 1], ![0, 1, 2, 2, 1, 2, 0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 1, 1, 2, 0, 0, 1, 1, 2, 2, 0, 1, 2, 2, 1, 0, 0, 1, 1, 2, 2, 0, 1, 2, 2, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 2, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 1, 2, 0, 0], ![0, 2, 1, 0, 2, 2, 0, 1, 2, 1, 0, 1, 2, 1, 1, 0, 2, 2, 1, 0, 0, 2, 1, 2, 2, 0, 1, 2, 2, 1, 0, 0, 1, 1, 2, 0, 1, 2, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1, 1, 2, 2, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 1, 0, 0, 1, 2, 0, 1, 0, 2, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1], ![0, 1, 2, 2, 0, 2, 0, 1, 0, 1, 1, 0, 2, 0, 2, 1, 0, 1, 2, 0, 0, 1, 1, 2, 2, 0, 1, 2, 2, 1, 0, 0, 1, 1, 2, 2, 1, 0, 2, 2, 1, 1, 0, 1, 2, 0, 2, 0, 1, 1, 0, 2, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 0, 2, 1, 2, 0, 1]]
def port (p : Fin 6) : Edge := ⟨78+p.val,by omega⟩
def taitWord (a : Edge → Fin 3) : Word := fun p => ![red,blue,purple] (a (port p))
def pairs : Fin 4 → Fin 3 × Fin 3 := ![(0,1), (1,2), (1,2), (0,1)]
def before : Fin 4 → Fin 5 := ![0, 1, 0, 2]
def after : Fin 4 → Fin 5 := ![1, 3, 2, 4]
def rootPort : Fin 4 → Fin 6 := ![0, 2, 2, 0]
def chains : Fin 4 → List Edge := ![[78, 49, 38, 36, 35, 8, 3, 83], [80, 71, 74, 75, 48, 23, 22, 24, 26, 27, 11, 12, 42, 34, 33, 8, 9, 52, 32, 28, 29, 44, 13, 5, 7, 46, 58, 59, 60, 57, 54, 55, 72, 81], [80, 71, 74, 75, 48, 23, 22, 24, 26, 27, 11, 12, 42, 34, 33, 35, 37, 39, 16, 14, 17, 18, 21, 77, 70, 68, 66, 2, 1, 65, 50, 38, 4, 3, 9, 52, 32, 28, 29, 44, 13, 5, 7, 46, 58, 59, 60, 57, 54, 55, 72, 81], [78, 49, 50, 40, 16, 15, 11, 10, 13, 43, 42, 41, 37, 36, 4, 83]]
private def phasePair : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
private def boundaryChains : Fin 3 → Fin 2 → List Edge := ![![[78, 49, 38, 36, 35, 8, 3, 83], [81, 53, 52, 82]], ![[79, 63, 66, 67, 21, 20, 22, 25, 58, 56, 54, 30, 29, 45, 7, 6, 26, 19, 17, 0, 1, 64, 51, 49, 50, 40, 16, 15, 11, 10, 13, 43, 42, 41, 37, 36, 4, 83], [80, 69, 70, 76, 48, 47, 60, 61, 74, 73, 72, 53, 32, 31, 33, 8, 9, 82]], ![[78, 51, 62, 79], [80, 71, 74, 75, 48, 23, 22, 24, 26, 27, 11, 12, 42, 34, 33, 35, 37, 39, 16, 14, 17, 18, 21, 77, 70, 68, 66, 2, 1, 65, 50, 38, 4, 3, 9, 52, 32, 28, 29, 44, 13, 5, 7, 46, 58, 59, 60, 57, 54, 55, 72, 81]]]

private theorem assignments_valid : ∀ s e, ∀ f ∈ neighbours e,
    assignments s e ≠ assignments s f := by decide +kernel

def field (s : Fin 5) : Field := .mk (assignments s) (by
  intro e f adj
  exact assignments_valid s e f ((neighbours_iff e f).mp adj))

private theorem roots_active : ∀ i : Fin 4,
    field (before i) (chains i).head! = (pairs i).1 ∨
      field (before i) (chains i).head! = (pairs i).2 := by decide +kernel

theorem roots_are_original_ports : ∀ i : Fin 4,
    (chains i).head! = port (rootPort i) := by decide +kernel

def component (i : Fin 4) :
    ((field (before i)).bicoloredSubgraph (pairs i).1 (pairs i).2).ConnectedComponent :=
  ((field (before i)).bicoloredSubgraph (pairs i).1 (pairs i).2).connectedComponentMk
    ⟨(chains i).head!,roots_active i⟩

private theorem chains_good : ∀ i : Fin 4,
    (chains i).IsChain exterior.Adj ∧
    (∀ e ∈ chains i, field (before i) e = (pairs i).1 ∨ field (before i) e = (pairs i).2) ∧
    (∀ e ∈ chains i, ∀ f, exterior.Adj e f →
      field (before i) f = (pairs i).1 ∨ field (before i) f = (pairs i).2 → f ∈ chains i) ∧
    (chains i).head! ∈ chains i := by
  have checked : ∀ i : Fin 4,
      (chains i).IsChain (fun e f => f ∈ neighbours e) ∧
      (∀ e ∈ chains i, field (before i) e = (pairs i).1 ∨ field (before i) e = (pairs i).2) ∧
      (∀ e ∈ chains i, ∀ f ∈ neighbours e,
        field (before i) f = (pairs i).1 ∨ field (before i) f = (pairs i).2 → f ∈ chains i) ∧
      (chains i).head! ∈ chains i := by decide +kernel
  intro i
  obtain ⟨path,active,closed,based⟩ := checked i
  exact ⟨path.imp (fun e f h => (neighbours_iff e f).mpr h),active,
    fun e he f h hf => closed e he f ((neighbours_iff e f).mp h) hf,based⟩

/-- Every move uses its actual whole component in the current full field. -/
theorem actual_switch (i : Fin 4) :
    field (after i) = (field (before i)).swapOnKempeComponent
      (pairs i).1 (pairs i).2 (component i) := by
  apply DFunLike.ext
  intro e
  rw [(field (before i)).swap_apply_of_chain _ _ (component i) (chains i)
    (chains_good i).1 (chains_good i).2.1 (chains_good i).2.2.1
    (chains_good i).2.2.2 ((field (before i)).mem_kempeComponentSet_self (roots_active i)) e]
  revert i e
  decide +kernel

theorem physical_step (i : Fin 4) : exterior.KempeStep (field (before i)) (field (after i)) :=
  ⟨(pairs i).1,(pairs i).2,component i,actual_switch i⟩

theorem both_histories :
    Relation.ReflTransGen exterior.KempeStep (field 0) (field 3) ∧
      Relation.ReflTransGen exterior.KempeStep (field 0) (field 4) :=
  ⟨(Relation.ReflTransGen.single (physical_step 0)).tail (physical_step 1),
   (Relation.ReflTransGen.single (physical_step 2)).tail (physical_step 3)⟩

theorem all_path_witnesses (s : Fin 5) :
    OldExtension (taitWord (field s)) ![purple,blue,red] := by
  revert s
  decide +kernel

theorem initial_path_witness :
    OldExtension (taitWord (field 0)) ![purple,blue,red] := all_path_witnesses 0

theorem no_ready_field (s : Fin 5) : ¬ Ready (taitWord (field s)) := by
  have checked : ∀ s : Fin 5, ¬ FinishingTest (taitWord (field s)) := by decide +kernel
  exact fun h => checked s ((finishingTest_iff _).mpr h)

theorem same_ports_different_fields :
    taitWord (field 3) = taitWord (field 4) ∧ field 3 ≠ field 4 := by
  constructor
  · funext p
    revert p
    decide +kernel
  · intro same
    have point := DFunLike.congr_fun same (1 : Edge)
    revert point
    decide +kernel

theorem different_edge_count :
    (Finset.univ.filter fun e : Edge => assignments 3 e ≠ assignments 4 e).card = 28 := by
  decide +kernel

private theorem normalize_pair (C D : Field) (r s : Fin 3)
    (pointwise : ∀ e, D e = C e ∨ D e = Equiv.swap r s (C e)) :
    ∃ j : Fin 3, ∀ e, D e = C e ∨ D e = Equiv.swap (phasePair j).1 (phasePair j).2 (C e) := by
  have choices : ∀ r s : Fin 3, r = s ∨
      ∃ j : Fin 3, ∀ c, Equiv.swap r s c = Equiv.swap (phasePair j).1 (phasePair j).2 c := by
    decide +kernel
  rcases choices r s with same | ⟨j,same⟩
  · subst s
    exact ⟨0,fun e => Or.inl (by simpa using pointwise e)⟩
  · exact ⟨j,fun e => (pointwise e).imp id (fun h => h.trans (same (C e)))⟩

private def phaseLabel (j : Fin 3) (p : Fin 6) : Fin 2 :=
  if port p ∈ boundaryChains j 0 then 0 else 1

private theorem boundary_chains : ∀ j i,
    (boundaryChains j i).IsChain exterior.Adj ∧
    (∀ e ∈ boundaryChains j i, field 0 e = (phasePair j).1 ∨ field 0 e = (phasePair j).2) := by
  have checked : ∀ j i,
      (boundaryChains j i).IsChain (fun e f => f ∈ neighbours e) ∧
      (∀ e ∈ boundaryChains j i, field 0 e = (phasePair j).1 ∨ field 0 e = (phasePair j).2) := by
    decide +kernel
  exact fun j i => ⟨(checked j i).1.imp (fun e f h => (neighbours_iff e f).mpr h),(checked j i).2⟩

private theorem boundary_covered : ∀ j p,
    (field 0 (port p) = (phasePair j).1 ∨ field 0 (port p) = (phasePair j).2) →
      port p ∈ boundaryChains j (phaseLabel j p) := by decide +kernel

private theorem changed_chain (D : Field) (r s : Fin 3)
    (pointwise : ∀ e, D e = field 0 e ∨ D e = Equiv.swap r s (field 0 e))
    (xs : List Edge) (connected : xs.IsChain exterior.Adj)
    (active : ∀ e ∈ xs, field 0 e = r ∨ field 0 e = s) {e : Edge} (member : e ∈ xs) :
    D e ≠ field 0 e ↔ D (xs.headD 0) ≠ field 0 (xs.headD 0) := by
  have chain : xs.IsChain (fun x y => (D x ≠ field 0 x ↔ D y ≠ field 0 y)) :=
    connected.imp_of_mem_imp fun u v hu hv edge =>
      ⟨fun h => (field 0).changed_neighbour_of_pointwise_swap D r s pointwise h edge (active v hv),
       fun h => (field 0).changed_neighbour_of_pointwise_swap D r s pointwise h edge.symm (active u hu)⟩
  cases xs with
  | nil => simp at member
  | cons root rest =>
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact (chain.rel_cons member).symm

private def phaseWord (j : Fin 3) (bits : Fin 2 → Bool) : Word :=
  fun p => ![red,blue,purple] (if bits (phaseLabel j p) then
    Equiv.swap (phasePair j).1 (phasePair j).2 (field 0 (port p)) else field 0 (port p))

private theorem finite_phase_words : ∀ j bits, ¬ FinishingTest (phaseWord j bits) := by
  decide +kernel

/-- Every initial single-pair phase fails, irrespective of its finite
length or its use of closed components. Only the two boundary paths are
observed; all other component choices remain unrestricted. -/
theorem no_initial_pair_phase (D : Field) (r s : Fin 3)
    (history : Relation.ReflTransGen (SimpleGraph.KempePairHistory.Step r s) (field 0) D) :
    ¬ Ready (taitWord D) := by
  obtain ⟨j,pointwise⟩ := normalize_pair (field 0) D r s
    (SimpleGraph.KempePairHistory.pointwise history)
  let bits : Fin 2 → Bool := fun i =>
    decide (D ((boundaryChains j i).headD 0) ≠ field 0 ((boundaryChains j i).headD 0))
  have values (p : Fin 6) : D (port p) =
      if bits (phaseLabel j p) then Equiv.swap (phasePair j).1 (phasePair j).2 (field 0 (port p))
      else field 0 (port p) := by
    by_cases active : field 0 (port p) = (phasePair j).1 ∨ field 0 (port p) = (phasePair j).2
    · have same := changed_chain D _ _ pointwise _ (boundary_chains j _).1
        (boundary_chains j _).2 (boundary_covered j p active)
      dsimp only [bits]
      split_ifs with h
      · exact (pointwise (port p)).resolve_left (same.mpr (of_decide_eq_true h))
      · by_contra changed
        exact h (decide_eq_true (same.mp changed))
    · have a : field 0 (port p) ≠ (phasePair j).1 := fun h => active (.inl h)
      have b : field 0 (port p) ≠ (phasePair j).2 := fun h => active (.inr h)
      have fixed := pointwise (port p)
      simp only [Equiv.swap_apply_of_ne_of_ne a b,or_self] at fixed
      simp only [Equiv.swap_apply_of_ne_of_ne a b,ite_self]
      exact fixed
  have boundary : taitWord D = phaseWord j bits := by
    funext p
    exact congrArg (fun x : Fin 3 => ![red,blue,purple] x) (values p)
  rw [boundary]
  exact fun h => finite_phase_words j bits ((finishingTest_iff _).mpr h)

def repairAssignment : Edge → Fin 3 := ![2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 0, 2, 1, 2, 1, 0, 2, 0, 1, 2, 2, 0, 0, 1, 1, 2, 0, 1, 1, 0, 2, 0, 2, 2, 1, 0, 1, 2, 0, 1, 0, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 0, 1, 2, 1, 0, 1, 2, 0, 1, 2, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1]
def repairChain : List Edge := [78, 51, 64, 1, 0, 17, 19, 26, 6, 7, 45, 29, 30, 54, 56, 58, 25, 22, 20, 21, 67, 66, 63, 79]
def rimAssignment : Fin 9 → Color := ![blue, purple, blue, red, purple, blue, purple, red, red]

private theorem repair_valid : ∀ e, ∀ f ∈ neighbours e,
    repairAssignment e ≠ repairAssignment f := by decide +kernel

def repaired : Field := .mk repairAssignment (by
  intro e f adj
  exact repair_valid e f ((neighbours_iff e f).mp adj))

private theorem repair_root_active :
    field 1 repairChain.head! = (0 : Fin 3) ∨ field 1 repairChain.head! = 2 := by decide +kernel

def repairComponent : ((field 1).bicoloredSubgraph 0 2).ConnectedComponent :=
  ((field 1).bicoloredSubgraph 0 2).connectedComponentMk ⟨repairChain.head!,repair_root_active⟩

private theorem repair_chain_good :
    repairChain.IsChain exterior.Adj ∧
    (∀ e ∈ repairChain, field 1 e = (0 : Fin 3) ∨ field 1 e = 2) ∧
    (∀ e ∈ repairChain, ∀ f, exterior.Adj e f →
      field 1 f = (0 : Fin 3) ∨ field 1 f = 2 → f ∈ repairChain) ∧
    repairChain.head! ∈ repairChain := by
  have checked :
      repairChain.IsChain (fun e f => f ∈ neighbours e) ∧
      (∀ e ∈ repairChain, field 1 e = (0 : Fin 3) ∨ field 1 e = 2) ∧
      (∀ e ∈ repairChain, ∀ f ∈ neighbours e,
        field 1 f = (0 : Fin 3) ∨ field 1 f = 2 → f ∈ repairChain) ∧
      repairChain.head! ∈ repairChain := by decide +kernel
  obtain ⟨path,active,closed,based⟩ := checked
  exact ⟨path.imp (fun e f h => (neighbours_iff e f).mpr h),active,
    fun e he f h hf => closed e he f ((neighbours_iff e f).mp h) hf,based⟩

/-- The same complete intermediate field also has an actual red/purple
choice at original port zero which finishes. -/
theorem actual_repair_switch :
    repaired = (field 1).swapOnKempeComponent 0 2 repairComponent := by
  apply DFunLike.ext
  intro e
  rw [(field 1).swap_apply_of_chain _ _ repairComponent repairChain
    repair_chain_good.1 repair_chain_good.2.1 repair_chain_good.2.2.1
    repair_chain_good.2.2.2 ((field 1).mem_kempeComponentSet_self repair_root_active) e]
  revert e
  decide +kernel

theorem literal_alternative_rim : NewExtension (taitWord repaired) rimAssignment := by
  decide +kernel

/-- A successful two-component choice in the same original class, sharing
its complete intermediate field with the rejected rooted fork. -/
theorem alternative_repairs :
    Relation.ReflTransGen exterior.KempeStep (field 0) repaired ∧
      NewExtension (taitWord repaired) rimAssignment :=
  ⟨(Relation.ReflTransGen.single (physical_step 0)).tail
    ⟨0,2,repairComponent,actual_repair_switch⟩,literal_alternative_rim⟩

end
end Mettapedia.GraphTheory.FourColor.L0RootedExchangeForkObstruction
