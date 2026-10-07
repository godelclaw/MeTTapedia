import MettapediaFourColor.StripSourceExtension
import Mettapedia.GraphTheory.Kempe.SeparatedChains

/-! # A triangle strip supplies an isolated cap-edge repair

Three cap inputs share one complete core witness after the two ends of a
boundary edge are switched together. A surrounding triangle strip forces
the colour needed to isolate that physical component. Local degree bounds
complete its two vertex stars. The argument applies to arbitrary exteriors
with the stated observations; it does not supply the observations or the
initial colouring from an arbitrary smaller map.
-/

namespace FourColor.StripCapEdgeRelease

open SimpleGraph Color StripResponseSummary StripSourceExtension
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

def left (l : Fin 3) : Fin 3 → Color :=
  if l = 0 then ![c1,c0,c3] else if l = 1 then ![c1,c3,c0] else ![c3,c0,c3]

def boundary (l : Fin 3) : Boundary :=
  ![c0,c1,c3,c2,c0,left l 0,left l 1,left l 2,c2,c3,c2]

def repaired (l : Fin 3) : Boundary :=
  ![c1,c0,c3,c2,c0,left l 0,left l 1,left l 2,c2,c3,c2]

def coreColour : Fin 8 → Color := ![c1,c0,c3,c2,c1,c1,c0,c3]

theorem core_valid : ∀ l, ValidCore (repaired l) coreColour := by
  unfold ValidCore
  decide +kernel

/-- The surrounding strip retains sixteen internal edges and thirteen
attachments. Its last point is the uncoloured corner of the cap edge. -/
def edges : List (Fin 10 × Fin 10) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(3,4),
    (4,5),(4,6),(4,7),(5,6),(5,9),(6,7),(6,8),(7,8)]

def attachments : Fin 10 → List (Fin 11) :=
  ![[3,4,5],[5,6],[],[6],[],[9,10],[9],[7],[7,8,9],[]]

variable {V : Type*} {G : SimpleGraph V}

structure Shell (ports : Fin 11 → V) where
  point : Fin 10 → V
  adjacent : ∀ e ∈ edges, G.Adj (point e.1) (point e.2)
  boundary : ∀ i j, j ∈ attachments i → G.Adj (point i) (ports j)

private theorem eq0 (x : Color) (h1 : x ≠ c1) (h2 : x ≠ c2) (h3 : x ≠ c3) : x = c0 := by
  cases x <;> simp_all
private theorem eq1 (x : Color) (h0 : x ≠ c0) (h2 : x ≠ c2) (h3 : x ≠ c3) : x = c1 := by
  cases x <;> simp_all
private theorem eq2 (x : Color) (h0 : x ≠ c0) (h1 : x ≠ c1) (h3 : x ≠ c3) : x = c2 := by
  cases x <;> simp_all
private theorem eq3 (x : Color) (h0 : x ≠ c0) (h1 : x ≠ c1) (h2 : x ≠ c2) : x = c3 := by
  cases x <;> simp_all

/-- Assuming colour one propagates around the strip until a vertex sees all
four colours. Each propagation step uses three actual neighbours. -/
theorem excludes_one (l : Fin 3) (C : G.Coloring Color) (ports : Fin 11 → V)
    (shell : Shell (G := G) ports) (initial : ∀ i, C (ports i) = boundary l i) :
    C (shell.point 9) ≠ c1 := by
  intro bad
  have e (i j : Fin 10) (h : (i,j) ∈ edges ∨ (j,i) ∈ edges) :
      C (shell.point i) ≠ C (shell.point j) := by
    rcases h with h | h
    · exact C.valid (shell.adjacent (i,j) h)
    · exact C.valid (shell.adjacent (j,i) h).symm
  have p (i : Fin 10) (j : Fin 11) (h : j ∈ attachments i) :
      C (shell.point i) ≠ boundary l j := by
    rw [← initial]
    exact C.valid (shell.boundary i j h)
  have c5 : C (shell.point 5) = c0 :=
    eq0 _ (by simpa only [bad] using e 5 9 (by decide))
      (p 5 10 (by decide)) (p 5 9 (by decide))
  fin_cases l
  · have c0 := eq3 _ (p 0 4 (by decide)) (p 0 5 (by decide)) (p 0 3 (by decide))
    have c1 := eq2 _ (p 1 6 (by decide)) (p 1 5 (by decide))
      (by simpa only [c0] using e 1 0 (by decide))
    have c2 := eq1 _ (by simpa only [c5] using e 2 5 (by decide))
      (by simpa only [c1] using e 2 1 (by decide))
      (by simpa only [c0] using e 2 0 (by decide))
    have c3 := eq3 _ (p 3 6 (by decide))
      (by simpa only [c2] using e 3 2 (by decide))
      (by simpa only [c1] using e 3 1 (by decide))
    have c4 := eq2 _ (by simpa only [c5] using e 4 5 (by decide))
      (by simpa only [c2] using e 4 2 (by decide))
      (by simpa only [c3] using e 4 3 (by decide))
    have c6 := eq1 _ (by simpa only [c5] using e 6 5 (by decide))
      (by simpa only [c4] using e 6 4 (by decide)) (p 6 9 (by decide))
    have c7 := eq0 _ (by simpa only [c6] using e 7 6 (by decide))
      (by simpa only [c4] using e 7 4 (by decide)) (p 7 7 (by decide))
    have c8 := eq3 _ (by simpa only [c7] using e 8 7 (by decide))
      (by simpa only [c6] using e 8 6 (by decide)) (p 8 8 (by decide))
    exact p 8 9 (by decide) c8
  · have c0 := eq3 _ (p 0 4 (by decide)) (p 0 5 (by decide)) (p 0 3 (by decide))
    have c8 := eq1 _ (p 8 7 (by decide)) (p 8 8 (by decide)) (p 8 9 (by decide))
    have c6 := eq2 _ (by simpa only [c5] using e 6 5 (by decide))
      (by simpa only [c8] using e 6 8 (by decide)) (p 6 9 (by decide))
    have c7 := eq3 _ (p 7 7 (by decide))
      (by simpa only [c8] using e 7 8 (by decide))
      (by simpa only [c6] using e 7 6 (by decide))
    have c4 := eq1 _ (by simpa only [c5] using e 4 5 (by decide))
      (by simpa only [c6] using e 4 6 (by decide))
      (by simpa only [c7] using e 4 7 (by decide))
    have c2 := eq2 _ (by simpa only [c5] using e 2 5 (by decide))
      (by simpa only [c4] using e 2 4 (by decide))
      (by simpa only [c0] using e 2 0 (by decide))
    have c1 := eq0 _ (p 1 5 (by decide))
      (by simpa only [c2] using e 1 2 (by decide)) (p 1 6 (by decide))
    have c3 := eq3 _ (by simpa only [c1] using e 3 1 (by decide))
      (by simpa only [c4] using e 3 4 (by decide))
      (by simpa only [c2] using e 3 2 (by decide))
    exact p 3 6 (by decide) c3
  · have c0 := eq1 _ (p 0 4 (by decide)) (p 0 3 (by decide)) (p 0 5 (by decide))
    have c1 := eq2 _ (p 1 6 (by decide))
      (by simpa only [c0] using e 1 0 (by decide)) (p 1 5 (by decide))
    have c2 := eq3 _ (by simpa only [c5] using e 2 5 (by decide))
      (by simpa only [c0] using e 2 0 (by decide))
      (by simpa only [c1] using e 2 1 (by decide))
    have c3 := eq1 _ (p 3 6 (by decide))
      (by simpa only [c1] using e 3 1 (by decide))
      (by simpa only [c2] using e 3 2 (by decide))
    have c4 := eq2 _ (by simpa only [c5] using e 4 5 (by decide))
      (by simpa only [c3] using e 4 3 (by decide))
      (by simpa only [c2] using e 4 2 (by decide))
    have c6 := eq1 _ (by simpa only [c5] using e 6 5 (by decide))
      (by simpa only [c4] using e 6 4 (by decide)) (p 6 9 (by decide))
    have c7 := eq0 _ (by simpa only [c6] using e 7 6 (by decide))
      (by simpa only [c4] using e 7 4 (by decide)) (p 7 7 (by decide))
    have c8 := eq3 _ (by simpa only [c7] using e 8 7 (by decide))
      (by simpa only [c6] using e 8 6 (by decide)) (p 8 8 (by decide))
    exact p 8 9 (by decide) c8

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem neighbours_covered (v : V) (ns : Finset V)
    (inside : ns ⊆ G.neighborFinset v) (degree : G.degree v ≤ ns.card) :
    G.neighborFinset v = ns := by
  classical
  exact (Finset.eq_of_subset_of_card_le inside
    (by simpa only [G.card_neighborFinset_eq_degree] using degree)).symm

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The strip and local stars make the boundary edge itself a complete
physical zero/one component, uniformly over all remaining exterior vertices. -/
theorem isolated_edge (l : Fin 3) (C : G.Coloring Color) (ports : Fin 11 → V)
    (shell : Shell (G := G) ports) (initial : ∀ i, C (ports i) = boundary l i)
    (u : V) (u0 : G.Adj u (ports 0)) (u1 : G.Adj u (ports 1))
    (u2 : G.Adj u (ports 2)) (distinct : u ≠ ports 10)
    (edge : G.Adj (ports 0) (ports 1)) (zero_ten : G.Adj (ports 0) (ports 10))
    (one_two : G.Adj (ports 1) (ports 2))
    (corner : G.Adj (ports 0) (shell.point 9))
    (corner_ten : G.Adj (shell.point 9) (ports 10))
    (degree0 : G.degree (ports 0) ≤ 4) (degree1 : G.degree (ports 1) ≤ 3) :
    ∀ x ∈ ([ports 0,ports 1] : List V), ∀ y, G.Adj x y →
      (C y = c0 ∨ C y = c1) → y ∈ ([ports 0,ports 1] : List V) := by
  classical
  have h0 : C (ports 0) = c0 := by simpa [boundary] using initial 0
  have h1 : C (ports 1) = c1 := by simpa [boundary] using initial 1
  have h2 : C (ports 2) = c3 := by simpa [boundary] using initial 2
  have h10 : C (ports 10) = c2 := by simpa [boundary] using initial 10
  have cu : C u = c2 := eq2 _
    (by simpa only [h0] using C.valid u0)
    (by simpa only [h1] using C.valid u1)
    (by simpa only [h2] using C.valid u2)
  have cw : C (shell.point 9) = c3 := by
    apply eq3
    · simpa only [h0] using C.valid corner.symm
    · exact excludes_one l C ports shell initial
    · simpa only [h10] using C.valid corner_ten
  have ne_colour {v w : V} {a b : Color} (hv : C v = a) (hw : C w = b)
      (ne : a ≠ b) : v ≠ w := by
    intro h
    exact ne (hv.symm.trans ((congrArg C h).trans hw))
  have ne1u : ports 1 ≠ u := ne_colour h1 cu (by decide)
  have ne1w : ports 1 ≠ shell.point 9 := ne_colour h1 cw (by decide)
  have ne10w : ports 10 ≠ shell.point 9 := ne_colour h10 cw (by decide)
  have neuw : u ≠ shell.point 9 := ne_colour cu cw (by decide)
  let ns0 : Finset V := {ports 1,ports 10,u,shell.point 9}
  have count0 : ns0.card = 4 := by
    have ne110 : ports 1 ≠ ports 10 := ne_colour h1 h10 (by decide)
    simp [ns0,ne110,ne1u,ne1w,distinct.symm,ne10w,neuw]
  have cover0 : G.neighborFinset (ports 0) = ns0 := by
    apply neighbours_covered
    · intro v hv
      simp only [ns0,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr edge
      · exact (G.mem_neighborFinset _ _).mpr zero_ten
      · exact (G.mem_neighborFinset _ _).mpr u0.symm
      · exact (G.mem_neighborFinset _ _).mpr corner
    · rw [count0]
      exact degree0
  let ns1 : Finset V := {ports 0,ports 2,u}
  have count1 : ns1.card = 3 := by
    have ne02 : ports 0 ≠ ports 2 := ne_colour h0 h2 (by decide)
    have ne0u : ports 0 ≠ u := ne_colour h0 cu (by decide)
    have ne2u : ports 2 ≠ u := ne_colour h2 cu (by decide)
    simp [ns1,ne02,ne0u,ne2u]
  have cover1 : G.neighborFinset (ports 1) = ns1 := by
    apply neighbours_covered
    · intro v hv
      simp only [ns1,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr edge.symm
      · exact (G.mem_neighborFinset _ _).mpr one_two
      · exact (G.mem_neighborFinset _ _).mpr u1.symm
    · rw [count1]
      exact degree1
  intro x hx y xy active
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · have hy := (G.mem_neighborFinset _ _).mpr xy
    rw [cover0] at hy
    simp only [ns0,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · simp
    · rcases active with h | h <;> have := h10.symm.trans h <;> contradiction
    · rcases active with h | h <;> have := cu.symm.trans h <;> contradiction
    · rcases active with h | h <;> have := cw.symm.trans h <;> contradiction
  · have hy := (G.mem_neighborFinset _ _).mpr xy
    rw [cover1] at hy
    simp only [ns1,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · simp
    · rcases active with h | h <;> have := h2.symm.trans h <;> contradiction
    · rcases active with h | h <;> have := cu.symm.trans h <;> contradiction

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- One actual component switch reconstructs the complete source for all
three cap forms. The graph and its remaining colouring are unrestricted. -/
theorem repair (l : Fin 3) (C : G.Coloring Color) (ports : Fin 11 → V)
    (injective : Function.Injective ports)
    (embedding : ∀ i j, TriangleStripAnchors.input0099.graph.Adj (port i) (port j) →
      G.Adj (ports i) (ports j))
    (shell : Shell (G := G) ports) (initial : ∀ i, C (ports i) = boundary l i)
    (u : V) (u0 : G.Adj u (ports 0)) (u1 : G.Adj u (ports 1))
    (u2 : G.Adj u (ports 2)) (distinct : u ≠ ports 10)
    (corner : G.Adj (ports 0) (shell.point 9))
    (corner_ten : G.Adj (shell.point 9) (ports 10))
    (degree0 : G.degree (ports 0) ≤ 4) (degree1 : G.degree (ports 1) ≤ 3) :
    ∃ D : G.Coloring Color, ∃ h : History C D, h.length = 1 ∧
      ∃ k : TriangleStripAnchors.input0099.graph.Coloring Color,
        ∀ i, k (port i) = D (ports i) := by
  classical
  let S : KempeSeparatedChains.Certificate C c0 c1 := {
    vertices := [ports 0,ports 1]
    root := ports 0
    root_mem := by simp
    connected := by
      simpa using embedding 0 1 (by decide +kernel)
    active := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl (initial 0)
      · exact Or.inr (initial 1)
    closed := isolated_edge l C ports shell initial u u0 u1 u2 distinct
      (embedding 0 1 (by decide +kernel)) (embedding 0 10 (by decide +kernel))
      (embedding 1 2 (by decide +kernel)) corner corner_ten degree0 degree1 }
  have values (i : Fin 11) : S.swap (ports i) = repaired l i := by
    rw [S.swap_apply]
    have member : ports i ∈ S.vertices ↔ i = 0 ∨ i = 1 := by
      simp only [S,List.mem_cons,List.not_mem_nil,or_false,injective.eq_iff]
    simp only [member,initial]
    fin_cases i <;> simp [repaired,boundary]
  have core : ValidCore (fun i => S.swap (ports i)) coreColour := by
    simpa only [values] using core_valid l
  let k := colouring (fun i => S.swap (ports i)) coreColour
    (fun i j h => S.swap.valid (embedding i j h)) core
  exact ⟨S.swap,.cons S.step (.refl _),rfl,k,
    fun i => colour_port (fun j => S.swap (ports j)) coreColour i⟩

end FourColor.StripCapEdgeRelease
