import MettapediaFourColor.FanSingleHatRepair
import MettapediaFourColor.KempeMajorityRepair
import MettapediaFourColor.KempeChromogramMatching
import MettapediaFourColor.GraphTraceAlignment
import MettapediaFourColor.PlanarGraphBoundaryClosure

/-!
# An arbitrary-width repair branch for the paired fan

The alternating-hat source has equal end colours and all free ports in
the fourth colour. A strict majority of its edge ports includes both end
hats. Noncrossing supplies an adjacent whole component there. Switching
it either changes a free port to the end colour or changes one hat; both
updates have explicit joint reconstructions.

This is one branch of the fan reduction. Mixed free-port colours and the
branch in which the free ports share the middle hub-neighbour colour are
not covered. No fan oracle or certificate removal follows from this branch
alone.
-/

namespace FourColor.FanMajorityBranch

open Color SimpleGraph PairedFanReconstruction KempeBoundarySplit
open Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

variable {m : ℕ}

abbrev Size (m : ℕ) := 2 * m + 4

instance : NeZero (Size m) := ⟨by unfold Size; omega⟩

def a : Fin (Size m) := ⟨0,by unfold Size; omega⟩
def b : Fin (Size m) := ⟨1,by unfold Size; omega⟩
def c : Fin (Size m) := ⟨2,by unfold Size; omega⟩
def hat (i : Fin (m + 1)) : Fin (Size m) :=
  ⟨2 * i.val + 3,by have := i.isLt; unfold Size; omega⟩
def free (i : Fin m) : Fin (Size m) :=
  ⟨2 * i.val + 4,by have := i.isLt; unfold Size; omega⟩

def boundary (i : Fin (Size m)) : Color :=
  if i.val = 0 ∨ i.val = 2 then c2
  else if i.val = 1 then c1 else if i.val % 2 = 1 then c0 else c3

def word (i : Fin (Size m)) : Color :=
  if i.val = 2 ∨ i.val = 2 * m + 3 then c2 else c3

def next (i : Fin (Size m)) : Fin (Size m) :=
  ⟨(i.val + 1) % Size m,Nat.mod_lt _ (by unfold Size; omega)⟩

private theorem trace_ofFn {n : ℕ} (positive : 0 < n) (f : Fin n → Color) :
    trace (List.ofFn f) = List.ofFn (fun i => f i + f ⟨(i.val + 1) % n,Nat.mod_lt _ positive⟩) := by
  rw [trace_eq_zipWith]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_zipWith,List.getElem_ofFn,List.getElem_rotate,List.length_ofFn]

theorem word_edge (i : Fin (Size m)) : boundary i + boundary (next i) = word i := by
  have bound := i.isLt
  unfold Size at bound
  have size : 0 < Size m := by unfold Size; omega
  by_cases last : i.val = 2 * m + 3
  · have ni : next i = a := by
      apply Fin.ext
      simp only [next,a,last]
      have h : 2 * m + 3 + 1 = Size m := by unfold Size; omega
      rw [h,Nat.mod_self]
    rw [ni]
    simp only [boundary,word,a,last,Fin.val_mk]
    have odd : (2 * m + 3) % 2 = 1 := by omega
    simp [odd]
  · have nb : i.val + 1 < Size m := by unfold Size at *; omega
    have val : (next i).val = i.val + 1 := Nat.mod_eq_of_lt nb
    by_cases zero : i.val = 0
    · simp only [boundary,word,val,zero]
      simp
      rfl
    by_cases one : i.val = 1
    · simp only [boundary,word,val,one]
      simp
      rfl
    by_cases two : i.val = 2
    · simp only [boundary,word,val,two]
      simp
    have first : ¬ (i.val = 0 ∨ i.val = 2) := by omega
    have firstNext : ¬ (i.val + 1 = 0 ∨ i.val + 1 = 2) := by omega
    have secondNext : i.val + 1 ≠ 1 := by omega
    have endNext : ¬ (i.val = 2 ∨ i.val = 2 * m + 3) := by omega
    simp only [boundary,word,val,first,one,firstNext,secondNext,endNext,ite_false]
    by_cases odd : i.val % 2 = 1
    · have evenNext : (i.val + 1) % 2 ≠ 1 := by omega
      simp only [odd,evenNext,ite_true,ite_false]
      rfl
    · have oddNext : (i.val + 1) % 2 = 1 := by omega
      simp only [odd,oddNext,ite_false,ite_true]
      rfl

theorem word_trace : trace (List.ofFn (boundary (m := m))) = List.ofFn (word (m := m)) := by
  rw [trace_ofFn (by unfold Size; omega)]
  congr 1
  funext i
  exact word_edge i

theorem word_active (i : Fin (Size m)) : word i ≠ 0 ∧ word i ≠ c1 := by
  unfold word
  split_ifs <;> decide

theorem word_swap (i : Fin (Size m)) : EdgePerm.e132 (word i) = word i + c1 := by
  unfold word
  split_ifs <;> decide

def bumped (j : Fin (Size m)) (i : Fin (Size m)) : Color :=
  if i = j then boundary i + c1 else boundary i

theorem bumped_edge (i j : Fin (Size m)) (consecutive : i.val + 1 = j.val)
    (k : Fin (Size m)) :
    bumped j k + bumped j (next k) = KempeIntervalRepair.switch word i j k := by
  have ik := i.isLt
  have jk := j.isLt
  have kk := k.isLt
  have ij : i ≠ j := by intro h; have := congrArg Fin.val h; omega
  have nextI : next i = j := by
    apply Fin.ext
    simp only [next]
    rw [consecutive,Nat.mod_eq_of_lt jk]
  have prior (k : Fin (Size m)) : next k = j ↔ k = i := by
    constructor
    · intro h
      have hval := congrArg Fin.val h
      change (k.val + 1) % Size m = j.val at hval
      have nonzero : j.val ≠ 0 := by omega
      have kk := k.isLt
      by_cases bound : k.val + 1 < Size m
      · rw [Nat.mod_eq_of_lt bound] at hval
        apply Fin.ext
        omega
      · have eq : k.val + 1 = Size m := by omega
        rw [eq,Nat.mod_self] at hval
        exact False.elim (nonzero hval.symm)
    · rintro rfl
      exact nextI
  by_cases ki : k = i
  · subst k
    have bi : bumped j i = boundary i := by simp [bumped,ij]
    have bj : bumped j j = boundary j + c1 := by simp [bumped]
    rw [bi,nextI,bj]
    simp only [KempeIntervalRepair.switch,true_or,ite_true]
    rw [← add_assoc,← nextI,word_edge,word_swap]
  · by_cases kj : k = j
    · subst k
      have no : next j ≠ j := fun h => ij.symm ((prior j).mp h)
      simp only [bumped,ite_true,ite_eq_right no,
        KempeIntervalRepair.switch,or_true,add_assoc]
      rw [show boundary j + (c1 + boundary (next j)) =
          (boundary j + boundary (next j)) + c1 by abel,word_edge,word_swap]
    · have no : next k ≠ j := fun h => ki ((prior k).mp h)
      simpa [bumped,kj,no,KempeIntervalRepair.switch,ki] using word_edge k

theorem bumped_trace (i j : Fin (Size m)) (consecutive : i.val + 1 = j.val) :
    trace (List.ofFn (bumped j)) =
      List.ofFn (KempeIntervalRepair.switch word i j) := by
  rw [trace_ofFn (by unfold Size; omega)]
  congr 1
  funext k
  exact bumped_edge i j consecutive k

theorem boundary_a : boundary (a (m := m)) = c2 := by simp [boundary,a]
theorem boundary_b : boundary (b (m := m)) = c1 := by simp [boundary,b]
theorem boundary_c : boundary (c (m := m)) = c2 := by simp [boundary,c]

theorem boundary_hat (i : Fin (m + 1)) : boundary (hat i) = c0 := by
  have first : ¬ (2 * i.val + 3 = 0 ∨ 2 * i.val + 3 = 2) := by omega
  have second : 2 * i.val + 3 ≠ 1 := by omega
  have odd : (2 * i.val + 3) % 2 = 1 := by omega
  simp only [boundary,hat,Fin.val_mk,first,second,odd,ite_false,ite_true]

theorem boundary_free (i : Fin m) : boundary (free i) = c3 := by
  have first : ¬ (2 * i.val + 4 = 0 ∨ 2 * i.val + 4 = 2) := by omega
  have second : 2 * i.val + 4 ≠ 1 := by omega
  have even : (2 * i.val + 4) % 2 ≠ 1 := by omega
  simp only [boundary,free,Fin.val_mk,first,second,even,ite_false]

theorem next_eq_add_one (i : Fin (Size m)) : next i = i + 1 := by
  apply Fin.ext
  simp only [next,Fin.val_add,Fin.val_one]

private def ringColour (i j : Fin (Size m)) (consecutive : i.val + 1 = j.val) :
    (cycleGraph (Size m)).Coloring Color := by
  have proper (k : Fin (Size m)) : bumped j k ≠ bumped j (k + 1) := by
    rw [← next_eq_add_one]
    intro same
    have zero : bumped j k + bumped j (next k) = 0 := Color.add_eq_zero_iff.mpr same
    rw [bumped_edge i j consecutive] at zero
    unfold KempeIntervalRepair.switch at zero
    split_ifs at zero
    · exact (word_active k).1 (EdgePerm.apply_eq_zero.mp zero)
    · exact (word_active k).1 zero
  exact .mk (bumped j) (by
    intro u v edge
    rcases cycleGraph_adj.mp edge with h | h
    · have eq : u = v + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (proper v).symm
    · have eq : v = u + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using proper u)

abbrev graph (m : ℕ) := target (cycleGraph (Size m)) a b c hat free

def ports (m : ℕ) : List (Vertex (Fin (Size m)) m) :=
  List.ofFn fun i : Fin (Size m) => Sum.inl i

def Direct (m : ℕ) (et : List Color) : Prop := GraphTrace (graph m) (ports m) et

/-- Every supplied adjacent component inside the constant block has a
complete target witness. The parity cases are free-port and hat updates. -/
theorem bumped_direct (i j : Fin (Size m)) (consecutive : i.val + 1 = j.val)
    (inside : 2 ≤ i.val ∧ j.val ≤ 2 * m + 3) :
    Direct m (List.ofFn (KempeIntervalRepair.switch word i j)) := by
  have jb : 3 ≤ j.val ∧ j.val ≤ 2 * m + 3 := by omega
  let C := ringColour i j consecutive
  have value (v : Fin (Size m)) : C v = bumped j v := rfl
  have notA : a ≠ j := by intro h; have := congrArg Fin.val h; simp only [a] at this; omega
  have notB : b ≠ j := by intro h; have := congrArg Fin.val h; simp only [b] at this; omega
  have notC : c ≠ j := by intro h; have := congrArg Fin.val h; simp only [c] at this; omega
  have ca : C a = c2 := by simp only [value,bumped,ite_eq_right notA,boundary_a]
  have cb : C b = c1 := by simp only [value,bumped,ite_eq_right notB,boundary_b]
  have cc : C c = c2 := by simp only [value,bumped,ite_eq_right notC,boundary_c]
  have done (D : (graph m).Coloring Color) (same : ∀ v, D (.inl v) = C v) :
      Direct m (List.ofFn (KempeIntervalRepair.switch word i j)) := by
    refine ⟨D,?_⟩
    rw [← bumped_trace i j consecutive]
    simp only [ports,List.map_ofFn]
    apply congrArg trace
    apply congrArg List.ofFn
    funext v
    exact ((same v).trans (value v)).symm
  by_cases even : j.val % 2 = 0
  · have positive : 0 < m := by omega
    let q : Fin m := ⟨j.val / 2 - 2,by omega⟩
    have atFree : free q = j := by apply Fin.ext; dsimp [free,q]; omega
    have hats (k : Fin (m + 1)) : C (hat k) = c0 := by
      have different : hat k ≠ j := by
        intro h
        have hval := congrArg Fin.val h
        dsimp [hat] at hval
        omega
      simp only [value,bumped,ite_eq_right different,boundary_hat]
    have free_ne (k : Fin m) : C (free k) ≠ c0 := by
      simp only [value,bumped,boundary_free]
      split_ifs <;> decide
    have good : C c ≠ C a ∨ ∃ k, C (free k) = C a := by
      right
      refine ⟨q,?_⟩
      rw [ca,value,atFree]
      simp only [bumped,ite_true,boundary_free,← atFree]
      decide
    obtain ⟨D,same⟩ := (PairedFanReconstruction.reconstruct_iff
      (cycleGraph (Size m)) a b c hat free positive C c0
      (by rw [ca]; decide) (by rw [cb]; decide) (by rw [cc]; decide) hats free_ne).mpr good
    exact done D same
  · have odd : j.val % 2 = 1 := by omega
    let h : Fin (m + 1) := ⟨(j.val - 3) / 2,by omega⟩
    have atHat : hat h = j := by apply Fin.ext; dsimp [hat,h]; omega
    have hatEq (k : Fin (m + 1)) : hat k = j ↔ k = h := by
      rw [← atHat]
      constructor
      · intro eq
        apply Fin.ext
        have hv := congrArg Fin.val eq
        dsimp [hat] at hv
        omega
      · rintro rfl; rfl
    have hats (k : Fin (m + 1)) : C (hat k) = FanSingleHatRepair.hatColour h k := by
      simp only [value,bumped,boundary_hat,hatEq,FanSingleHatRepair.hatColour]
      split_ifs <;> rfl
    have leaves (k : Fin m) : C (free k) = c3 := by
      have different : free k ≠ j := by
        intro eq
        have hv := congrArg Fin.val eq
        dsimp [free] at hv
        omega
      simp only [value,bumped,ite_eq_right different,boundary_free]
    exact done (FanSingleHatRepair.reconstruct (cycleGraph (Size m))
      a b c hat free C h ca cb cc hats leaves) (fun _ => rfl)

def blockEmbed (i : Fin (2 * m + 2)) : Fin (Size m) :=
  ⟨i.val + 2,by have := i.isLt; unfold Size; omega⟩

def block (m : ℕ) : Finset (Fin (Size m)) := Finset.univ.image blockEmbed

theorem mem_block (i : Fin (Size m)) :
    i ∈ block m ↔ 2 ≤ i.val ∧ i.val < 2 * m + 4 := by
  simp only [block,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,rfl⟩
    have bound := k.isLt
    dsimp [blockEmbed]
    omega
  · intro inside
    refine ⟨⟨i.val-2,by omega⟩,?_⟩
    apply Fin.ext
    dsimp [blockEmbed]
    omega

theorem block_card : (block m).card = 2 * m + 2 := by
  rw [block,Finset.card_image_of_injective]
  · exact Finset.card_fin _
  · intro i j same
    apply Fin.ext
    have eq := congrArg Fin.val same
    dsimp [blockEmbed] at eq
    omega

/-- One strict-majority argument selects a whole component in every
noncrossing exterior, uniformly in the ring width. -/
theorem repair (many : 1 ≤ m) :
    KempeCoclosure (Direct m) (List.ofFn (word (m := m))) := by
  apply KempeChromogramMatching.majority_coclosure word id id
    (fun _ => rfl) (fun _ _ => rfl) (fun i => (word_active i).2)
    (fun _ _ _ _ h => h) (block m)
  · intro i hi j hj k ik kj
    rw [mem_block] at hi hj ⊢
    change i.val < k.val at ik
    change k.val < j.val at kj
    omega
  · rw [block_card]
    unfold Size
    omega
  · intro i hi j hj consecutive
    have inside : 2 ≤ i.val ∧ j.val ≤ 2 * m + 3 :=
      ⟨(mem_block i).mp hi |>.1,by have := (mem_block j).mp hj |>.2; omega⟩
    intro outside _ hold
    exact ⟨_,bumped_direct i j consecutive.symm inside,hold⟩

/-- A closed exterior observation keeps its complete realizing colouring.
The selected target witness is transported with all boundary values aligned
at once. The observation may be restricted to one physical Kempe class. -/
theorem colourable_of_observation {V : Type*} (many : 1 ≤ m) (H : SimpleGraph V)
    (port : Fin (Size m) → V) (E : List Color → Prop) (closed : KempeClosed E)
    (readback : ∀ et, E et → GraphTrace H (List.ofFn port) et)
    (initial : E (List.ofFn (word (m := m)))) :
    Nonempty ((target H (port a) (port b) (port c) (port ∘ hat) (port ∘ free)).Coloring Color) := by
  obtain ⟨et,⟨D,targetTrace⟩,outside⟩ := repair many E closed initial
  obtain ⟨C,exteriorTrace⟩ := readback et outside
  let boundaryValues : List Color := List.ofFn fun i : Fin (Size m) => D (.inl i)
  have size : (List.ofFn port).length = boundaryValues.length := by
    simp only [List.length_ofFn,boundaryValues]
  have agreement : trace ((List.ofFn port).map C) = trace boundaryValues := by
    rw [← exteriorTrace,targetTrace]
    simp only [ports,List.map_ofFn,boundaryValues]
    rfl
  obtain ⟨aligned,same⟩ :=
    GraphTraceAlignment.align (List.ofFn port) C boundaryValues size agreement
  have fields : ∀ i, aligned (port i) = D (.inl i) := by
    simp only [List.map_ofFn,boundaryValues] at same
    exact congrFun (List.ofFn_inj.mp same)
  exact ⟨PairedFanReconstruction.transport (cycleGraph (Size m)) a b c hat free
    H port D aligned fields⟩

/-- An actual triangulated exterior disk supplies the closure premise.
The ordered boundary and every retained vertex are read from one rotation. -/
theorem colourable_of_planar_disk {V : Type} [Fintype V] [DecidableEq V]
    (many : 1 ≤ m) (H : SimpleGraph V) [DecidableRel H.Adj]
    (data : Mettapedia.GraphTheory.FourColor.SimpleGraphDartRotation.Data H)
    (cyclic : data.IsVertexwiseCyclic)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (ring : List H.Dart)
    (facial : IsCyclicChain (fun x y => y = data.toRotationSystem.phi x) ring)
    (distinct : ring.Nodup)
    (triangles : ∀ d, d ∉ ring → data.toRotationSystem.phi
      (data.toRotationSystem.phi (data.toRotationSystem.phi d)) = d)
    (port : Fin (Size m) → V) (ordered : ring.map (fun d => d.fst) = List.ofFn port)
    (C : H.Coloring Color)
    (initial : trace ((List.ofFn port).map C) = List.ofFn (word (m := m))) :
    Nonempty ((target H (port a) (port b) (port c) (port ∘ hat) (port ∘ free)).Coloring Color) := by
  have closed := PlanarGraphBoundaryClosure.rotation_closed data cyclic planar ring
    facial distinct triangles
  rw [ordered] at closed
  exact colourable_of_observation many H port (GraphTrace H (List.ofFn port))
    closed (fun _ h => h) ⟨C,initial.symm⟩

end FourColor.FanMajorityBranch
