import MettapediaFourColor.StripNeighbourReconstruction
import MettapediaFourColor.StripJointPrefixTransport
import Mettapedia.GraphTheory.Kempe.AdjacentRelease

/-!
# Coupled release inside the three-hole open strip

A first physical component moves a retained source vertex. An adjacent
boundary vertex and that source vertex then form a fresh two-vertex
component. Their switch leaves an explicitly compatible full source
colouring, which reconstructs the ambient map.

The five retained source colours follow from the ordered boundary and
properness. Complete local stars derive the release guards. Two component
connection conditions remain explicit; universal selection and geometric
supply are not asserted.
-/

namespace FourColor.StripAdjacentReconstruction

open SimpleGraph Color TriangleStripAnchors StripResponseSummary
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
set_option maxRecDepth 10000

def before : Boundary := ![c1,c0,c1,c0,c3,c2,c1,c0,c2,c0,c2]
def middle : Boundary := ![c0,c1,c0,c1,c3,c2,c0,c1,c2,c0,c2]
def after : Boundary := ![c0,c1,c0,c1,c3,c1,c0,c1,c2,c0,c2]
def finalCore : Fin 8 → Color := ![c3,c1,c0,c2,c3,c2,c1,c3]

theorem source_valid : StripSourceExtension.ProperBoundary after ∧
    ValidCore after finalCore := by unfold ValidCore; decide +kernel

def sourceColouring : input0099.graph.Coloring Color :=
  StripSourceExtension.colouring after finalCore source_valid.1 source_valid.2

private theorem force0 : ∀ x : Color, x ≠ c1 → x ≠ c2 → x ≠ c3 → x = c0 := by
  decide +kernel
private theorem force1 : ∀ x : Color, x ≠ c0 → x ≠ c2 → x ≠ c3 → x = c1 := by
  decide +kernel
private theorem force3 : ∀ x : Color, x ≠ c0 → x ≠ c1 → x ≠ c2 → x = c3 := by
  decide +kernel

def liveSource : Finset (Fin 19) := (Finset.univ \ StripSpinePreparation.core) ∪
  StripSpinePreparation.spine

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (read : input0099.graph →g G) (injective : Function.Injective read)

abbrev Joint := StripNeighbourReconstruction.Joint G read
abbrev ports := StripNeighbourReconstruction.ports G read
abbrev active := StripSpinePreparation.exterior G read ∪ StripSpinePreparation.restored G read

include injective in
theorem source_live (i : Fin 19) (hi : i ∈ liveSource) : read i ∈ active G read := by
  rcases Finset.mem_union.mp hi with outer | inner
  · apply Finset.mem_union_left
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rintro hit
    obtain ⟨j,hj,same⟩ := Finset.mem_image.mp hit
    exact (Finset.mem_sdiff.mp outer).2 (injective same ▸ hj)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,inner,rfl⟩)

include injective in
theorem source_edge (i j : Fin 19) (hi : i ∈ liveSource) (hj : j ∈ liveSource)
    (edge : input0099.graph.Adj i j) : (Joint G read).Adj (read i) (read j) :=
  ⟨source_live G read injective i hi,source_live G read injective j hj,read.map_adj edge⟩

variable (C : (Joint G read).Coloring Color)
  (initial : ∀ i, C (ports G read i) = before i)

include injective initial in
/-- Every compatible five-vertex witness has these colours. No favourable
internal assignment is assumed. -/
theorem spine_colours : C (read 12) = c1 ∧ C (read 14) = c0 ∧
    C (read 15) = c3 ∧ C (read 17) = c1 ∧ C (read 18) = c3 := by
  have ne (i j : Fin 19) (hi : i ∈ liveSource) (hj : j ∈ liveSource)
      (edge : input0099.graph.Adj i j) : C (read i) ≠ C (read j) :=
    C.valid (source_edge G read injective i j hi hj edge)
  have np (i : Fin 19) (j : Fin 11) (hi : i ∈ liveSource)
      (edge : input0099.graph.Adj i (port j)) : C (read i) ≠ before j := by
    have hj := (by decide +kernel : ∀ j : Fin 11, port j ∈ liveSource) j
    have neq := ne i (port j) hi hj edge
    change C (read i) ≠ C (ports G read j) at neq
    rw [initial j] at neq
    exact neq
  have h14 : C (read 14) = c0 := force0 _
    (by simpa [before] using np 14 6 (by decide) (by decide))
    (by simpa [before] using np 14 5 (by decide) (by decide))
    (by simpa [before] using np 14 4 (by decide) (by decide))
  have h18 : C (read 18) = c3 := force3 _
    (by simpa [before] using np 18 1 (by decide) (by decide))
    (by simpa [before] using np 18 0 (by decide) (by decide))
    (by simpa [before] using np 18 10 (by decide) (by decide))
  have h17 : C (read 17) = c1 := force1 _
    (by simpa [before] using np 17 9 (by decide) (by decide))
    (by simpa [before] using np 17 10 (by decide) (by decide))
    (by simpa [h18] using ne 17 18 (by decide) (by decide) (by decide))
  have h15 : C (read 15) = c3 := force3 _
    (by simpa [before] using np 15 9 (by decide) (by decide))
    (by simpa [h17] using ne 15 17 (by decide) (by decide) (by decide))
    (by simpa [before] using np 15 8 (by decide) (by decide))
  have h12 : C (read 12) = c1 := force1 _
    (by simpa [h14] using ne 12 14 (by decide) (by decide) (by decide))
    (by simpa [before] using np 12 8 (by decide) (by decide))
    (by simpa [h15] using ne 12 15 (by decide) (by decide) (by decide))
  exact ⟨h12,h14,h15,h17,h18⟩

variable (K : (C.bicoloredSubgraph c1 c0).ConnectedComponent)
  (m0 : ports G read 0 ∈ C.kempeComponentSet c1 c0 K)
  (n9 : ports G read 9 ∉ C.kempeComponentSet c1 c0 K)

include injective initial in
theorem first_root : read 14 ∈ C.kempeComponentSet c1 c0
    ((C.bicoloredSubgraph c1 c0).connectedComponentMk
      ⟨read 14,Or.inr (spine_colours G read injective C initial).2.1⟩) :=
  C.mem_kempeComponentSet_self (Or.inr (spine_colours G read injective C initial).2.1)

variable (mw : read 14 ∈ C.kempeComponentSet c1 c0 K)

include injective initial m0 mw in
theorem first_members : ports G read 1 ∈ C.kempeComponentSet c1 c0 K ∧
    ports G read 2 ∈ C.kempeComponentSet c1 c0 K ∧
    ports G read 3 ∈ C.kempeComponentSet c1 c0 K ∧
    ports G read 6 ∈ C.kempeComponentSet c1 c0 K ∧
    ports G read 7 ∈ C.kempeComponentSet c1 c0 K := by
  have activePort (i : Fin 11) (hi : before i = c1 ∨ before i = c0) :
      C (ports G read i) = c1 ∨ C (ports G read i) = c0 := by rw [initial]; exact hi
  have m1 := C.mem_kempeComponentSet_of_adj m0
    (source_edge G read injective 0 1 (by decide) (by decide) (by decide))
    (activePort 1 (by decide))
  have m2 := C.mem_kempeComponentSet_of_adj m1
    (source_edge G read injective 1 2 (by decide) (by decide) (by decide))
    (activePort 2 (by decide))
  have m3 := C.mem_kempeComponentSet_of_adj m2
    (source_edge G read injective 2 3 (by decide) (by decide) (by decide))
    (activePort 3 (by decide))
  have m6 := C.mem_kempeComponentSet_of_adj mw
    (source_edge G read injective 14 6 (by decide) (by decide) (by decide))
    (activePort 6 (by decide))
  have m7 := C.mem_kempeComponentSet_of_adj m6
    (source_edge G read injective 6 7 (by decide) (by decide) (by decide))
    (activePort 7 (by decide))
  exact ⟨m1,m2,m3,m6,m7⟩

variable (covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, G.Adj (read i) v →
    ∃ j, input0099.graph.Adj i j ∧ read j = v)
  (z t : V)
  (neighbours : ∀ v, (Joint G read).Adj (ports G read 5) v →
    v = ports G read 4 ∨ v = z ∨ v = t ∨ v = ports G read 6 ∨ v = read 14)
  (cz : C z = c1) (ct : C t = c3)
  (z3 : (Joint G read).Adj (ports G read 3) z)

include injective initial m0 mw neighbours cz ct z3 in
theorem release_guards :
    (∀ v, (Joint G read).Adj (ports G read 5) v → C v = c1 →
      v ∈ C.kempeComponentSet c1 c0 K) ∧
    (∀ v ∈ C.kempeComponentSet c1 c0 K,
      (Joint G read).Adj (ports G read 5) v → C v = c0 → v = read 14) := by
  have members := first_members G read injective C initial K m0 mw
  have mz := C.mem_kempeComponentSet_of_adj members.2.2.1 z3 (Or.inl cz)
  have h14 := (spine_colours G read injective C initial).2.1
  constructor
  · intro v edge colour
    rcases neighbours v edge with rfl | rfl | rfl | rfl | rfl
    · simp [initial,before] at colour
    · exact mz
    · simp [ct] at colour
    · exact members.2.2.2.1
    · simp [h14] at colour
  · intro v _ edge colour
    rcases neighbours v edge with rfl | rfl | rfl | rfl | rfl
    · simp [initial,before] at colour
    · simp [cz] at colour
    · simp [ct] at colour
    · simp [initial,before] at colour
    · rfl

include injective initial covers in
theorem sole_two : ∀ v, (Joint G read).Adj (read 14) v → C v = c2 →
    v = ports G read 5 := by
  intro v edge colour
  obtain ⟨j,hj,rfl⟩ := covers 14 (by decide) v edge.2.2
  have live : j ∈ liveSource := by
    rcases Finset.mem_union.mp edge.2.1 with outer | inner
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by
        intro hit
        exact (Finset.mem_sdiff.mp outer).2 (Finset.mem_image.mpr ⟨j,hit,rfl⟩)⟩)
    · obtain ⟨i,hi,same⟩ := Finset.mem_image.mp inner
      exact Finset.mem_union_right _ (injective same ▸ hi)
  have possibilities : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 12 :=
    (by decide +kernel : ∀ j : Fin 19, j ∈ liveSource →
      input0099.graph.Adj 14 j → j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 12) j live hj
  rcases possibilities with rfl | rfl | rfl | rfl
  · change C (ports G read 4) = c2 at colour
    simp [initial,before] at colour
  · rfl
  · change C (ports G read 6) = c2 at colour
    simp [initial,before] at colour
  · simp [(spine_colours G read injective C initial).1] at colour

noncomputable def second : KempeSeparatedChains.Certificate
    (C.swapOnKempeComponent c1 c0 K) c1 c2 :=
  KempeAdjacentRelease.second C c1 c0 c2 K (ports G read 5) (read 14)
    (initial 5) (spine_colours G read injective C initial).2.1
    ((source_edge G read injective 14 5 (by decide) (by decide) (by decide)).symm)
    (by decide) (by decide) (by decide) mw
    (release_guards G read injective C initial K m0 mw z t neighbours cz ct z3).1
    (release_guards G read injective C initial K m0 mw z t neighbours cz ct z3).2
    (sole_two G read injective C initial covers)

include injective initial m0 mw n9 in
theorem first_boundary (i : Fin 11) :
    C.swapOnKempeComponent c1 c0 K (ports G read i) = middle i := by
  have members := first_members G read injective C initial K m0 mw
  have outside (i : Fin 11) (hi : before i ≠ c1 ∧ before i ≠ c0) :
      ports G read i ∉ C.kempeComponentSet c1 c0 K := by
    intro hit
    rcases hit.1 with h | h
    · exact hi.1 ((initial i).symm.trans h)
    · exact hi.2 ((initial i).symm.trans h)
  fin_cases i
  · simpa [initial,before,middle] using C.swapOnKempeComponent_apply_of_mem m0
  · simpa [initial,before,middle] using C.swapOnKempeComponent_apply_of_mem members.1
  · simpa [initial,before,middle] using C.swapOnKempeComponent_apply_of_mem members.2.1
  · simpa [initial,before,middle] using C.swapOnKempeComponent_apply_of_mem members.2.2.1
  · simpa [initial,before,middle] using
      C.swapOnKempeComponent_apply_of_not_mem (outside 4 (by decide))
  · simpa [initial,before,middle] using
      C.swapOnKempeComponent_apply_of_not_mem (outside 5 (by decide))
  · simpa [initial,before,middle] using C.swapOnKempeComponent_apply_of_mem members.2.2.2.1
  · simpa [initial,before,middle] using C.swapOnKempeComponent_apply_of_mem members.2.2.2.2
  · simpa [initial,before,middle] using
      C.swapOnKempeComponent_apply_of_not_mem (outside 8 (by decide))
  · simpa [initial,before,middle] using C.swapOnKempeComponent_apply_of_not_mem n9
  · simpa [initial,before,middle] using
      C.swapOnKempeComponent_apply_of_not_mem (outside 10 (by decide))

include n9 in
theorem second_boundary (i : Fin 11) :
    (second G read injective C initial K m0 mw covers z t neighbours cz ct z3).swap
      (ports G read i) = after i := by
  have outside : ports G read i ≠ read 14 := by
    intro same
    have eq := injective same
    have val := congrArg (fun j : Fin 19 => j.val) eq
    change i.val = 14 at val
    omega
  have same : ports G read i = ports G read 5 ↔ i = 5 := by
    constructor
    · intro eq
      exact Fin.ext (congrArg (fun j : Fin 19 => j.val) (injective eq))
    · rintro rfl; rfl
  rw [KempeSeparatedChains.Certificate.swap_apply]
  change (if ports G read i ∈ [ports G read 5,read 14] then
    Equiv.swap c1 c2 (C.swapOnKempeComponent c1 c0 K (ports G read i))
    else C.swapOnKempeComponent c1 c0 K (ports G read i)) = after i
  rw [first_boundary G read injective C initial K m0 n9 mw i]
  simp only [List.mem_cons,List.not_mem_nil,outside,same,or_false,false_or]
  exact (by decide +kernel : ∀ i : Fin 11,
    (if i = 5 then Equiv.swap c1 c2 (middle i) else middle i) = after i) i

noncomputable def history : History C
    (second G read injective C initial K m0 mw covers z t neighbours cz ct z3).swap :=
  .cons (.switch C c1 c0 K)
    (.cons (second G read injective C initial K m0 mw covers z t neighbours cz ct z3).step
      (.refl _))

theorem history_length :
    (history G read injective C initial K m0 mw covers z t neighbours cz ct z3).length = 2 := rfl

theorem shared_vertex : read 14 ∈ C.kempeComponentSet c1 c0 K ∧
    read 14 ∈ (C.swapOnKempeComponent c1 c0 K).kempeComponentSet c1 c2
      (second G read injective C initial K m0 mw covers z t neighbours cz ct z3).component := by
  refine ⟨mw,?_⟩
  apply ((second G read injective C initial K m0 mw covers z t neighbours cz ct z3).component_mem _).mpr
  change read 14 ∈ ([ports G read 5,read 14] : List V)
  simp

def exteriorReading : StripNeighbourReconstruction.Exterior G read →g Joint G read where
  toFun := id
  map_rel' := fun h => ⟨Finset.mem_union_left _ h.1,Finset.mem_union_left _ h.2.1,h.2.2⟩

include injective initial m0 mw n9 covers neighbours cz ct z3 in
/-- Two actual open-piece switches supply one complete ambient colouring.
The induced exterior history also lifts from every compatible old five-
vertex witness to the partial restriction of that same whole colouring.
Its length need not equal the two open-piece commands. -/
theorem whole_repair : ∃ D : (Joint G read).Coloring Color, ∃ h : History C D,
    h.length = 2 ∧ ∃ whole : G.Coloring Color,
      (∀ x ∈ StripSpinePreparation.exterior G read, whole x = D x) ∧
      (∀ i : Fin 19, whole (read i) = sourceColouring i) ∧
      ∀ old : (Joint G read).Coloring Color,
        (∀ x ∈ StripSpinePreparation.exterior G read, old x = C x) →
        ∃ final : (Joint G read).Coloring Color, Nonempty (History old final) ∧
          ∀ x ∈ active G read, final x = whole x := by
  let D := (second G read injective C initial K m0 mw covers z t neighbours cz ct z3).swap
  let h := history G read injective C initial K m0 mw covers z t neighbours cz ct z3
  have boundary : ∀ i, D (ports G read i) = after i :=
    second_boundary G read injective C initial K m0 n9 mw covers z t neighbours cz ct z3
  have outside_valid {x y} (hx : x ∉ read '' (StripSpinePreparation.core : Set (Fin 19)))
      (hy : y ∉ read '' (StripSpinePreparation.core : Set (Fin 19))) (edge : G.Adj x y) :
      D x ≠ D y := D.valid
    ⟨Finset.mem_union_left _ ((StripNeighbourReconstruction.exterior_iff G read x).mpr hx),
     Finset.mem_union_left _ ((StripNeighbourReconstruction.exterior_iff G read y).mpr hy),edge⟩
  have align (a : Fin 19) (ha : a ∉ StripSpinePreparation.core) :
      sourceColouring a = D (read a) := by
    have bound : a.val < 11 := by
      by_contra h
      exact ha ((by decide +kernel : ∀ a : Fin 19, 11 ≤ a.val →
        a ∈ StripSpinePreparation.core) a (by omega))
    let i : Fin 11 := ⟨a.val,bound⟩
    have same : port i = a := Fin.ext rfl
    calc
      sourceColouring a = after i := by
        rw [← same]; exact StripSourceExtension.colour_port _ _ _
      _ = D (read a) := by simpa only [ports,StripNeighbourReconstruction.ports,same] using (boundary i).symm
  obtain ⟨whole,inside,outside⟩ := PatchBoundaryGluing.reconstruct read
    (StripSpinePreparation.core : Set (Fin 19)) (fun _ _ _ _ h => injective h)
    (fun a ha ⟨j,hj,eq⟩ => ha (injective eq ▸ hj)) covers sourceColouring D outside_valid align
  have retain (x) (hx : x ∈ StripSpinePreparation.exterior G read) : whole x = D x :=
    outside x ((StripNeighbourReconstruction.exterior_iff G read x).mp hx)
  refine ⟨D,h,rfl,whole,retain,inside,?_⟩
  intro old hold
  obtain ⟨outerHistory⟩ := StripJointPrefixTransport.project_history (exteriorReading G read) h
  let target : (Joint G read).Coloring Color :=
    .mk (fun x => whole x) (fun edge => whole.valid edge.2.2)
  exact StripSpinePreparation.lift G read injective covers outerHistory old target hold retain

end FourColor.StripAdjacentReconstruction
