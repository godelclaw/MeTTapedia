import MettapediaFourColor.FacialComponentBoundary
import MettapediaFourColor.StripTriangleBlocking
import MettapediaFourColor.StripSpineActual

/-!
# Selecting a strip repair from complementary planar connections

Two binary boundary runs are separated by two ports of the complementary
colour pair. Switching the first run closes the whole source if the binary
runs are in different components. Switching one complementary port closes
the source if the two complementary ports are in different components.
Both connections cannot hold in the same spherical exterior.

The selection theorem supplies a successful physical switch. It assumes an
explicit boundary colour pattern and independently geometric collar data,
but no favourable component connection or successful internal witness.
This is one repair branch, not universal strip supply or an internally
varying construction family.
-/

namespace FourColor.StripCrossingRepair

open SimpleGraph Color TriangleStripAnchors StripResponseSummary StripSourceExtension
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

def Distinct (a b c d : Color) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

instance (a b c d : Color) : Decidable (Distinct a b c d) := by
  unfold Distinct; infer_instance

def before (a b c d : Color) : Boundary := ![a,b,a,b,a,c,b,a,b,d,b]

def rename (a b c d : Color) : Color → Color
  | c0 => a | c1 => b | c2 => c | c3 => d

theorem rename_injective (a b c d : Color) (different : Distinct a b c d) :
    Function.Injective (rename a b c d) := by
  intro u v same
  cases u <;> cases v <;> simp_all [rename,Distinct]

def firstBoundary : Boundary := ![c1,c0,c1,c0,c1,c2,c1,c0,c1,c3,c0]
def secondBoundary : Boundary := ![c0,c1,c0,c1,c0,c3,c1,c0,c1,c3,c1]
def firstCore : Fin 8 → Color := ![c2,c3,c2,c0,c0,c3,c1,c2]
def secondCore : Fin 8 → Color := ![c3,c0,c3,c2,c2,c2,c0,c3]

def afterFirst (a b c d : Color) : Boundary := fun i => rename a b c d (firstBoundary i)
def afterSecond (a b c d : Color) : Boundary := fun i => rename a b c d (secondBoundary i)
def coreFirst (a b c d : Color) : Fin 8 → Color := fun i => rename a b c d (firstCore i)
def coreSecond (a b c d : Color) : Fin 8 → Color := fun i => rename a b c d (secondCore i)

/-- Only the two literal local witness formulas are checked finitely. -/
theorem source_checked : ValidCore firstBoundary firstCore ∧ ValidCore secondBoundary secondCore := by
  unfold ValidCore
  decide +kernel

theorem rename_valid (f : Color → Color) (injective : Function.Injective f)
    (b : Boundary) (k : Fin 8 → Color) (valid : ValidCore b k) :
    ValidCore (fun i => f (b i)) (fun v => f (k v)) := by
  exact ⟨fun v i hi => injective.ne (valid.1 v i hi),fun e he => injective.ne (valid.2 e he)⟩

/-- Two fixed witness formulas work for every ordering of the four colours. -/
theorem source_valid : ∀ a b c d, Distinct a b c d →
    ValidCore (afterFirst a b c d) (coreFirst a b c d) ∧
    ValidCore (afterSecond a b c d) (coreSecond a b c d) := by
  intro a b c d different
  exact ⟨rename_valid _ (rename_injective a b c d different) _ _ source_checked.1,
    rename_valid _ (rename_injective a b c d different) _ _ source_checked.2⟩

section Collar

variable {V : Type} {W : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
  {data : Data G} (s : FacialComponentBoundary.Collar H data 11)
  (ring : ∀ i j, input0099.graph.Adj (port i) (port j) → H.Adj (s.port i) (s.port j))
  (C : H.Coloring Color) (a b c d : Color) (different : Distinct a b c d)
  (initial : ∀ i, C (s.port i) = before a b c d i)

private def next (i : Fin 11) : Fin 11 := ⟨(i.val+1)%11,Nat.mod_lt _ (by decide)⟩

include ring in
private theorem ring_edge : ∀ i : Fin 11,
    H.Adj (s.port i) (s.port (next i)) := by
  intro i
  exact ring i _ ((by decide +kernel : ∀ i : Fin 11,
    input0099.graph.Adj (port i) (port (next i))) i)

include initial in
private theorem inactive (i : Fin 11) (other : before a b c d i ≠ a ∧ before a b c d i ≠ b)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) :
    s.port i ∉ C.kempeComponentSet a b K := by
  intro hit
  rcases C.mem_bicoloredSet_of_mem_kempeComponentSet hit with ha | hb
  · exact other.1 ((initial i).symm.trans ha)
  · exact other.2 ((initial i).symm.trans hb)

include ring different initial in
/-- The successful first branch uses the entire actual anchor component.
No bound is imposed on its interior vertices or length. -/
theorem first_readback (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (root : s.port 0 ∈ C.kempeComponentSet a b K)
    (separate : s.port 6 ∉ C.kempeComponentSet a b K) :
    ∀ i, C.swapOnKempeComponent a b K (s.port i) = afterFirst a b c d i := by
  have active (i : Fin 11) (hi : before a b c d i = a ∨ before a b c d i = b) :
      C (s.port i) = a ∨ C (s.port i) = b := by rw [initial]; exact hi
  have m1 : s.port 1 ∈ C.kempeComponentSet a b K :=
    C.mem_kempeComponentSet_of_adj root (ring_edge s ring 0) (active 1 (Or.inr rfl))
  have m2 : s.port 2 ∈ C.kempeComponentSet a b K :=
    C.mem_kempeComponentSet_of_adj m1 (ring_edge s ring 1) (active 2 (Or.inl rfl))
  have m3 : s.port 3 ∈ C.kempeComponentSet a b K :=
    C.mem_kempeComponentSet_of_adj m2 (ring_edge s ring 2) (active 3 (Or.inr rfl))
  have m4 : s.port 4 ∈ C.kempeComponentSet a b K :=
    C.mem_kempeComponentSet_of_adj m3 (ring_edge s ring 3) (active 4 (Or.inl rfl))
  have m10 := C.mem_kempeComponentSet_of_adj root (ring_edge s ring 10).symm
    (active 10 (Or.inr rfl))
  have n7 : s.port 7 ∉ C.kempeComponentSet a b K := fun hit =>
    separate (C.mem_kempeComponentSet_of_adj hit (ring_edge s ring 6).symm (active 6 (Or.inr rfl)))
  have n8 : s.port 8 ∉ C.kempeComponentSet a b K := fun hit =>
    n7 (C.mem_kempeComponentSet_of_adj hit (ring_edge s ring 7).symm (active 7 (Or.inl rfl)))
  have n5 := inactive s C a b c d initial 5
    ⟨different.2.1.symm,different.2.2.2.1.symm⟩ K
  have n9 := inactive s C a b c d initial 9
    ⟨different.2.2.1.symm,different.2.2.2.2.1.symm⟩ K
  intro i
  rcases (by decide +kernel : ∀ i : Fin 11,
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
    i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_mem root
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_mem m1
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_mem m2
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_mem m3
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_mem m4
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n5
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem separate
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n7
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n8
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n9
  · simpa [initial,before,afterFirst,firstBoundary,rename] using C.swapOnKempeComponent_apply_of_mem m10

include different initial in
theorem second_readback (L : (C.bicoloredSubgraph c d).ConnectedComponent)
    (root : s.port 5 ∈ C.kempeComponentSet c d L)
    (separate : s.port 9 ∉ C.kempeComponentSet c d L) :
    ∀ i, C.swapOnKempeComponent c d L (s.port i) = afterSecond a b c d i := by
  have inactiveAB (i : Fin 11) (hi : before a b c d i = a ∨ before a b c d i = b) :
      s.port i ∉ C.kempeComponentSet c d L := by
    intro hit
    have colour := C.mem_bicoloredSet_of_mem_kempeComponentSet hit
    rw [initial] at colour
    rcases hi with ha | hb
    · rw [ha] at colour
      exact colour.elim different.2.1 different.2.2.1
    · rw [hb] at colour
      exact colour.elim different.2.2.2.1 different.2.2.2.2.1
  have n0 := inactiveAB 0 (Or.inl rfl)
  have n1 := inactiveAB 1 (Or.inr rfl)
  have n2 := inactiveAB 2 (Or.inl rfl)
  have n3 := inactiveAB 3 (Or.inr rfl)
  have n4 := inactiveAB 4 (Or.inl rfl)
  have n6 := inactiveAB 6 (Or.inr rfl)
  have n7 := inactiveAB 7 (Or.inl rfl)
  have n8 := inactiveAB 8 (Or.inr rfl)
  have n10 := inactiveAB 10 (Or.inr rfl)
  intro i
  rcases (by decide +kernel : ∀ i : Fin 11,
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
    i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n0
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n1
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n2
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n3
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n4
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_mem root
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n6
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n7
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n8
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem separate
  · simpa [initial,before,afterSecond,secondBoundary,rename] using C.swapOnKempeComponent_apply_of_not_mem n10

include different in
private theorem complementary_colours :
    ∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False := by
  rintro e (rfl | rfl) <;> rintro (eq | eq)
  · exact different.2.1 eq
  · exact different.2.2.1 eq
  · exact different.2.2.2.1 eq
  · exact different.2.2.2.2.1 eq

include ring different initial in
/-- Geometry selects a successful branch in the current whole colouring.
The exterior history has exactly one elementary component switch. -/
theorem select (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧
      ∃ k : input0099.graph.Coloring Color, ∀ i, k (port i) = D (s.port i) := by
  let au : C (s.port 0) = a ∨ C (s.port 0) = b := Or.inl (initial 0)
  let ax : C (s.port 5) = c ∨ C (s.port 5) = d := Or.inl (initial 5)
  let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨s.port 0,au⟩
  let L := (C.bicoloredSubgraph c d).connectedComponentMk ⟨s.port 5,ax⟩
  have alternative := s.connection_alternative cyclic connected planar C a b c d
    (complementary_colours a b c d different) 0 5 6 9 (by decide) (by decide) (by decide) au ax
  rcases alternative with separate | separate
  · let D := C.swapOnKempeComponent a b K
    have endpoint := first_readback s ring C a b c d different initial K
      (C.mem_kempeComponentSet_self au) separate
    let h : History C D := .cons (.switch C a b K) (.refl _)
    have valid : ValidCore (fun i => D (s.port i)) (coreFirst a b c d) := by
      change ValidCore (fun i => C.swapOnKempeComponent a b K (s.port i)) _
      rw [funext endpoint]
      exact (source_valid a b c d different).1
    refine ⟨D,h,rfl,StripSourceExtension.colouring _ _
      (fun i j edge => D.valid (ring i j edge)) valid,?_⟩
    intro i
    exact StripSourceExtension.colour_port (fun j => D (s.port j)) (coreFirst a b c d) i
  · let D := C.swapOnKempeComponent c d L
    have endpoint := second_readback s C a b c d different initial L
      (C.mem_kempeComponentSet_self ax) separate
    let h : History C D := .cons (.switch C c d L) (.refl _)
    have valid : ValidCore (fun i => D (s.port i)) (coreSecond a b c d) := by
      change ValidCore (fun i => C.swapOnKempeComponent c d L (s.port i)) _
      rw [funext endpoint]
      exact (source_valid a b c d different).2
    refine ⟨D,h,rfl,StripSourceExtension.colouring _ _
      (fun i j edge => D.valid (ring i j edge)) valid,?_⟩
    intro i
    exact StripSourceExtension.colour_port (fun j => D (s.port j)) (coreSecond a b c d) i

end Collar

end FourColor.StripCrossingRepair
