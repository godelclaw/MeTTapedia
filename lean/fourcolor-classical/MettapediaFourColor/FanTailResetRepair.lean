import MettapediaFourColor.FanTailResetReconstruction
import MettapediaFourColor.KempeBoundaryOrder
import Mettapedia.GraphTheory.Kempe.ComponentChoices

/-!
# A physical whole-tail repair for arbitrarily long paired fans

A current two/three component joins the left side of the suffix to its
last hat. Planar separation keeps every selected zero/one tail component
away from the fixed prefix. All choices concern components of the same
whole current exterior. Their union changes every remaining free port to
zero and turns the binary hat sequence into a reconstruction domain.

This is one branch of the longer fan strategy. Its component connection
is an actual query premise, not a claim that every source supplies it.
-/

namespace FourColor.FanTailResetRepair

open Color SimpleGraph PairedFanReconstruction FanTailResetReconstruction
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open SimpleGraph.KempeComponentChoices

noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Port (r : ℕ) := Fin (2 * (r + 2) + 4)

def pre {r : ℕ} (i : Fin 7) : Port r := ⟨i.val,by have := i.isLt; omega⟩
def hats {r : ℕ} (i : Fin (r + 3)) : Port r := ⟨2*i.val+3,by have := i.isLt; omega⟩
def frees {r : ℕ} (i : Fin (r + 2)) : Port r := ⟨2*i.val+4,by have := i.isLt; omega⟩
def lastHat (r : ℕ) : Port r := hats (Fin.last (r + 2))
def frame : Fin 7 → Color := ![c3,c1,c2,c0,c1,c3,c2]

variable {r : ℕ} {V : Type*} {H : SimpleGraph V} (port : Port r → V)

abbrev graph := target H (port (pre 0)) (port (pre 1)) (port (pre 2))
  (port ∘ hats) (port ∘ frees)

def bits (C : H.Coloring Color)
    (K : (C.bicoloredSubgraph c0 c1).ConnectedComponent) : Bool := by
  classical
  exact decide (∃ i : Fin r, port (frees (later i)) ∈ C.kempeComponentSet c0 c1 K)

def prepared (C : H.Coloring Color) : H.Coloring Color := choose C c0 c1 (bits port C)

theorem selected_iff_component (C : H.Coloring Color) (i : Fin r)
    (K : (C.bicoloredSubgraph c0 c1).ConnectedComponent)
    (roots : ∀ j : Fin r, port (frees (later j)) ∈ C.kempeComponentSet c0 c1 K) (v : V) :
    v ∈ selected C c0 c1 (bits port C) ↔ v ∈ C.kempeComponentSet c0 c1 K := by
  constructor
  · rintro ⟨L,bit,member⟩
    have some_root : ∃ j : Fin r, port (frees (later j)) ∈ C.kempeComponentSet c0 c1 L :=
      of_decide_eq_true bit
    obtain ⟨j,rootL⟩ := some_root
    have rootK := roots j
    obtain ⟨_,atL⟩ := rootL
    obtain ⟨_,atK⟩ := rootK
    have equal : L = K := atL.symm.trans atK
    simpa only [equal] using member
  · intro member
    refine ⟨K,?_,member⟩
    change decide (∃ j : Fin r, port (frees (later j)) ∈ C.kempeComponentSet c0 c1 K) = true
    exact decide_eq_true ⟨i,roots i⟩

theorem prepared_eq_switch (C : H.Coloring Color) (i : Fin r)
    (K : (C.bicoloredSubgraph c0 c1).ConnectedComponent)
    (roots : ∀ j : Fin r, port (frees (later j)) ∈ C.kempeComponentSet c0 c1 K) :
    prepared port C = C.swapOnKempeComponent c0 c1 K := by
  ext v
  change (if v ∈ selected C c0 c1 (bits port C) then Equiv.swap c0 c1 (C v) else C v) =
    (if v ∈ C.kempeComponentSet c0 c1 K then Equiv.swap c0 c1 (C v) else C v)
  rw [selected_iff_component port C i K roots v]

private theorem inactive (C : H.Coloring Color) (v : V)
    (zero : C v ≠ c0) (one : C v ≠ c1) : v ∉ selected C c0 c1 (bits port C) := by
  intro member
  exact (selected_active C c0 c1 (bits port C) member).elim zero one

variable (C : H.Coloring Color)
  (fixed : ∀ i : Fin 7, C (port (pre i)) = frame i)
  (tailHat : ∀ i : Fin (r + 1),
    C (port (hats (later i))) = c0 ∨ C (port (hats (later i))) = c2)
  (first : C (port (hats (later (0 : Fin (r + 1))))) = c0)
  (last : C (port (lastHat r)) = c2)
  (tailFree : ∀ i : Fin r, C (port (frees (later i))) = c1)

include tailFree in
private theorem roots_selected (i : Fin r) :
    port (frees (later i)) ∈ selected C c0 c1 (bits port C) := by
  classical
  let root := port (frees (later i))
  let K := (C.bicoloredSubgraph c0 c1).connectedComponentMk ⟨root,Or.inr (tailFree i)⟩
  have member : root ∈ C.kempeComponentSet c0 c1 K := C.mem_kempeComponentSet_self _
  refine ⟨K,?_,member⟩
  change decide (∃ j : Fin r, port (frees (later j)) ∈ C.kempeComponentSet c0 c1 K) = true
  exact decide_eq_true ⟨i,member⟩

variable (edges : ∀ i j : Port r, i.val + 1 = j.val → H.Adj (port i) (port j))

include last tailFree edges in
private theorem zero_hat_selected (i : Fin (r + 1))
    (zero : C (port (hats (later i))) = c0) :
    port (hats (later i)) ∈ selected C c0 c1 (bits port C) := by
  have bound : i.val < r := by
    have le := Nat.le_of_lt_succ i.isLt
    by_contra no
    have equal : hats (later i) = lastHat r := by
      apply Fin.ext
      dsimp [hats,later,lastHat]
      omega
    rw [equal,last] at zero
    contradiction
  let j : Fin r := ⟨i.val,bound⟩
  apply selected_closed C c0 c1 (bits port C)
    (roots_selected port C tailFree j) _ (Or.inl zero)
  apply (edges (hats (later i)) (frees (later j)) _).symm
  rfl

variable
  (separate : KempeBoundaryOrder.Separation (H := H) (α := Color) port)
  (L : (C.bicoloredSubgraph c2 c3).ConnectedComponent)
  (left : port (pre 5) ∈ C.kempeComponentSet c2 c3 L)
  (right : port (lastHat r) ∈ C.kempeComponentSet c2 c3 L)

include separate L left right in
private theorem before_selected (j : Port r) (before : j.val < 5) :
    port j ∉ selected C c0 c1 (bits port C) := by
  classical
  rintro ⟨K,bit,member⟩
  have some_root : ∃ i : Fin r, port (frees (later i)) ∈ C.kempeComponentSet c0 c1 K :=
    of_decide_eq_true bit
  obtain ⟨i,root⟩ := some_root
  exact separate C c0 c1 c2 c3 (by decide +kernel) K L
    j (pre 5) (frees (later i)) (lastHat r)
    (by change j.val < 5; exact before)
    (by change (5 : ℕ) < 2*(i.val+2)+4; omega)
    (by change 2*(i.val+2)+4 < 2*(r+2)+3; have := i.isLt; omega)
    member root left right

include fixed separate L left right in
private theorem prepared_prefix (i : Fin 7) :
    prepared port C (port (pre i)) = frame i := by
  have absent : port (pre i) ∉ selected C c0 c1 (bits port C) := by
    by_cases earlier : i.val < 5
    · exact before_selected port C separate L left right (pre i) earlier
    · have range := i.isLt
      have cases : i = 5 ∨ i = 6 := by
        apply Or.imp (Fin.ext ·) (Fin.ext ·)
        omega
      rcases cases with rfl | rfl
      all_goals apply inactive port C _ <;> rw [fixed] <;> decide
  change (if port (pre i) ∈ selected C c0 c1 (bits port C) then
    Equiv.swap c0 c1 (C (port (pre i))) else C (port (pre i))) = _
  rw [ite_eq_right absent,fixed]

include tailHat last tailFree edges in
private theorem prepared_hats (i : Fin (r + 1)) :
    prepared port C (port (hats (later i))) = c1 ∨
      prepared port C (port (hats (later i))) = c2 := by
  rcases tailHat i with zero | two
  · left
    change (if _ then Equiv.swap c0 c1 (C _) else C _) = c1
    rw [ite_eq_left (zero_hat_selected port C last tailFree edges i zero),zero]
    rfl
  · right
    have absent := inactive port C (port (hats (later i)))
      (by rw [two]; decide) (by rw [two]; decide)
    change (if _ then Equiv.swap c0 c1 (C _) else C _) = c2
    rw [ite_eq_right absent,two]

include first last tailFree edges in
private theorem prepared_first :
    prepared port C (port (hats (later (0 : Fin (r + 1))))) = c1 := by
  change (if _ then Equiv.swap c0 c1 (C _) else C _) = c1
  rw [ite_eq_left (zero_hat_selected port C last tailFree edges 0 first),first]
  rfl

include last in
private theorem prepared_last : prepared port C (port (hats (later (Fin.last r)))) = c2 := by
  have same : hats (later (Fin.last r)) = lastHat r := by apply Fin.ext; rfl
  have absent := inactive port C (port (lastHat r))
    (by rw [last]; decide) (by rw [last]; decide)
  change (if _ then Equiv.swap c0 c1 (C _) else C _) = c2
  rw [same,ite_eq_right absent,last]

include tailFree in
private theorem prepared_free (i : Fin r) :
    prepared port C (port (frees (later i))) = c0 := by
  change (if _ then Equiv.swap c0 c1 (C _) else C _) = c0
  rw [ite_eq_left (roots_selected port C tailFree i),tailFree]
  rfl

/-- The fixed prefix and every tail value come from one current field. -/
def reconstruct : (graph (H := H) port).Coloring Color := by
  let D := prepared port C
  have p := prepared_prefix port C fixed separate L left right
  apply FanTailResetReconstruction.reconstruct H (port (pre 0)) (port (pre 1))
    (port (pre 2)) (port ∘ hats) (port ∘ frees) D
    (p 0) (p 1) (p 2)
  · simpa [D,pre,hats,frame] using p 3
  · simpa [D,pre,hats,frame,Nat.mod_eq_of_lt (by omega : 1 < r + 3)] using p 5
  · exact prepared_hats port C tailHat last tailFree edges
  · exact prepared_first port C first last tailFree edges
  · exact prepared_last port C last
  · simpa [D,pre,frees,frame] using p 4
  · simpa [D,pre,frees,frame,Nat.mod_eq_of_lt (by omega : 1 < r + 2)] using p 6
  · exact prepared_free port C tailFree

theorem exterior (v : V) :
    reconstruct port C fixed tailHat first last tailFree edges separate L left right (.inl v) =
      prepared port C v := rfl

include fixed last tailFree in
/-- The incoming field itself cannot be extended. At the last right petal,
the fixed hub, free port, last hat and end exclude all four colours. -/
theorem not_direct (positive : 0 < r) :
    ¬ ∃ F : (graph (H := H) port).Coloring Color, ∀ v, F (.inl v) = C v := by
  rintro ⟨F,same⟩
  let i : Fin (r + 2) := Fin.last (r + 1)
  let j : Fin r := ⟨r-1,by omega⟩
  have atFree : C (port (frees i)) = c1 := by
    have index : later j = i := by apply Fin.ext; dsimp [later,j,i]; omega
    simpa only [index] using tailFree j
  have atHat : hats i.succ = lastHat r := by apply Fin.ext; rfl
  have ha : F (.inr none) ≠ c3 := by
    simpa [same,fixed,frame] using F.valid (show (graph (H := H) port).Adj
      (.inr none) (.inl (port (pre 0))) from Or.inl rfl)
  have hb : F (.inr none) ≠ c1 := by
    simpa [same,fixed,frame] using F.valid (show (graph (H := H) port).Adj
      (.inr none) (.inl (port (pre 1))) from Or.inr (Or.inl rfl))
  have hc : F (.inr none) ≠ c2 := by
    simpa [same,fixed,frame] using F.valid (show (graph (H := H) port).Adj
      (.inr none) (.inl (port (pre 2))) from Or.inr (Or.inr rfl))
  have hub : F (.inr none) = c0 := by
    cases value : F (.inr none) <;> simp_all
  have zero : F (.inr (some (i,true))) ≠ c0 := by
    simpa only [hub] using F.valid (show (graph (H := H) port).Adj
      (.inr (some (i,true))) (.inr none) from True.intro)
  have one : F (.inr (some (i,true))) ≠ c1 := by
    simpa only [same,atFree] using F.valid (show (graph (H := H) port).Adj
      (.inr (some (i,true))) (.inl (port (frees i))) from Or.inr (Or.inl rfl))
  have two : F (.inr (some (i,true))) ≠ c2 := by
    simpa only [same,Function.comp_apply,atHat,last] using F.valid
      (show (graph (H := H) port).Adj (.inr (some (i,true)))
        (.inl (port (hats i.succ))) from Or.inl rfl)
  have three : F (.inr (some (i,true))) ≠ c3 := by
    simpa [same,fixed,frame] using F.valid (show (graph (H := H) port).Adj
      (.inr (some (i,true))) (.inl (port (pre 0))) from Or.inr (Or.inr ⟨rfl,rfl⟩))
  cases value : F (.inr (some (i,true))) <;> simp_all

include fixed tailHat first last tailFree edges separate L left right in
/-- The shared phase is realized by a finite history of actual components.
Its number of elementary switches is not identified with one phase. -/
theorem repair [Finite V] :
    ∃ D : H.Coloring Color, ∃ _h : History C D,
      ∃ F : (graph (H := H) port).Coloring Color, ∀ v, F (.inl v) = D v := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨h⟩ := physical C c0 c1 (bits port C)
  exact ⟨prepared port C,h,
    reconstruct port C fixed tailHat first last tailFree edges separate L left right,
    exterior port C fixed tailHat first last tailFree edges separate L left right⟩

include fixed tailHat first last tailFree edges separate L left right in
/-- A completely alternating tail is one actual component, supplied by its
boundary path. Its unbounded length still needs exactly one switch. -/
theorem repair_one (positive : 0 < r)
    (zeroTail : ∀ i : Fin r, C (port (hats (later i.castSucc))) = c0) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧
      ∃ F : (graph (H := H) port).Coloring Color, ∀ v, F (.inl v) = D v := by
  let z : Fin r := ⟨0,positive⟩
  let K := (C.bicoloredSubgraph c0 c1).connectedComponentMk
    ⟨port (frees (later z)),Or.inr (tailFree z)⟩
  have root : port (frees (later z)) ∈ C.kempeComponentSet c0 c1 K :=
    C.mem_kempeComponentSet_self _
  have all_nat : ∀ j : ℕ, ∀ bound : j < r,
      port (frees (later ⟨j,bound⟩)) ∈ C.kempeComponentSet c0 c1 K := by
    intro j
    induction j with
    | zero => intro bound; exact root
    | succ j ih =>
      intro bound
      let prev : Fin r := ⟨j,by omega⟩
      let next : Fin r := ⟨j+1,bound⟩
      have atPrev := ih prev.isLt
      have atHat : port (hats (later next.castSucc)) ∈ C.kempeComponentSet c0 c1 K := by
        apply C.mem_kempeComponentSet_of_adj atPrev _ (Or.inl (zeroTail next))
        apply edges
        change 2*(j+2)+4+1 = 2*(j+1+2)+3
        omega
      apply C.mem_kempeComponentSet_of_adj atHat _ (Or.inr (tailFree next))
      apply edges
      rfl
  have roots (i : Fin r) : port (frees (later i)) ∈ C.kempeComponentSet c0 c1 K :=
    all_nat i.val i.isLt
  have same := prepared_eq_switch port C z K roots
  have route : ∃ h : History C (prepared port C), h.length = 1 := by
    rw [same]
    exact ⟨.cons (.switch C c0 c1 K) (.refl _),rfl⟩
  obtain ⟨h,len⟩ := route
  exact ⟨prepared port C,h,len,
    reconstruct port C fixed tailHat first last tailFree edges separate L left right,
    exterior port C fixed tailHat first last tailFree edges separate L left right⟩

end
end FourColor.FanTailResetRepair
