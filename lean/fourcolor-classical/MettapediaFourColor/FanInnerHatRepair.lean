import MettapediaFourColor.FanTailResetRepair

/-!
# A common exterior component isolates the inner hats of a paired fan

Every nonfirst free port belongs to one actual zero/one component. Each
inner tail hat lies between two consecutive such ports. Complementary
separation therefore isolates its two/three component at the boundary.
One shared phase changes precisely the colour-two inner hats to three.
The same complete exterior field then reconstructs the whole fan.

The component connection is an observed branch premise. This theorem
does not assert that every higher fan source supplies it.
-/

namespace FourColor.FanInnerHatRepair

open Color SimpleGraph PairedFanReconstruction FanDominoRepair
open FanTailResetReconstruction FanTailResetRepair
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open SimpleGraph.KempeComponentChoices

noncomputable section
attribute [local instance] Classical.propDecidable

def frame : Fin 7 → Color := ![c2,c1,c2,c0,c2,c3,c1]
def inner {r : ℕ} (i : Fin r) : Port r := hats (later i.castSucc)
def before {r : ℕ} (i : Fin r) : Port r :=
  frees ⟨i.val+1,by have := i.isLt; omega⟩
def after {r : ℕ} (i : Fin r) : Port r := frees (later i)

variable {r : ℕ} {V : Type*} {H : SimpleGraph V} (port : Port r → V)
  (C : H.Coloring Color)
  (separate : KempeBoundaryOrder.Separation (H := H) (α := Color) port)
  (L : (C.bicoloredSubgraph c0 c1).ConnectedComponent)
  (joined : ∀ i : Fin (r + 1), port (frees i.succ) ∈ C.kempeComponentSet c0 c1 L)
  (freeValues : ∀ i : Fin (r + 2), C (port (frees i)) = if i.val = 0 then c2 else c1)

include separate L joined freeValues in
/-- The whole current component meets the ordered boundary at just this hat. -/
theorem isolated (i : Fin r)
    (K : (C.bicoloredSubgraph c2 c3).ConnectedComponent)
    (root : port (inner i) ∈ C.kempeComponentSet c2 c3 K)
    (j : Port r) (member : port j ∈ C.kempeComponentSet c2 c3 K) : j = inner i := by
  have p : port (before i) ∈ C.kempeComponentSet c0 c1 L := by
    simpa only [before,frees,Fin.val_succ,Fin.val_mk] using joined ⟨i.val,by have := i.isLt; omega⟩
  have q : port (after i) ∈ C.kempeComponentSet c0 c1 L := by
    simpa only [after,later,frees,Fin.val_succ,Fin.val_mk] using
      joined ⟨i.val+1,by have := i.isLt; omega⟩
  have pv : C (port (before i)) = c1 := by
    simpa [before] using freeValues ⟨i.val+1,by have := i.isLt; omega⟩
  have qv : C (port (after i)) = c1 := by
    simpa [after,later] using freeValues (later i)
  have notp : j ≠ before i := by
    intro eq
    have active := C.mem_bicoloredSet_of_mem_kempeComponentSet member
    rw [eq,pv] at active
    cases active <;> contradiction
  have notq : j ≠ after i := by
    intro eq
    have active := C.mem_bicoloredSet_of_mem_kempeComponentSet member
    rw [eq,qv] at active
    cases active <;> contradiction
  by_contra different
  have jp : j.val ≠ (before i).val := fun eq => notp (Fin.ext eq)
  have jq : j.val ≠ (after i).val := fun eq => notq (Fin.ext eq)
  have ji : j.val ≠ (inner i).val := fun eq => different (Fin.ext eq)
  have outside : j.val < (before i).val ∨ (after i).val < j.val := by
    dsimp [before,after,inner,hats,frees,later] at *
    omega
  rcases outside with left | right
  · exact separate C c2 c3 c0 c1 (by decide +kernel) K L
      j (before i) (inner i) (after i) left
      (by change 2*(i.val+1)+4 < 2*(i.val+2)+3; omega)
      (by change 2*(i.val+2)+3 < 2*(i.val+2)+4; omega) member root p q
  · exact separate C c0 c1 c2 c3 (by decide +kernel) L K
      (before i) (inner i) (after i) j
      (by change 2*(i.val+1)+4 < 2*(i.val+2)+3; omega)
      (by change 2*(i.val+2)+3 < 2*(i.val+2)+4; omega) right p q root member

def bits (K : (C.bicoloredSubgraph c2 c3).ConnectedComponent) : Bool :=
  decide (∃ i : Fin r, C (port (inner i)) = c2 ∧
    port (inner i) ∈ C.kempeComponentSet c2 c3 K)

def prepared : H.Coloring Color := choose C c2 c3 (bits port C)

include separate L joined freeValues in
theorem selected_iff (j : Port r) :
    port j ∈ selected C c2 c3 (bits port C) ↔
      ∃ i : Fin r, j = inner i ∧ C (port j) = c2 := by
  constructor
  · rintro ⟨K,bit,member⟩
    obtain ⟨i,two,root⟩ := of_decide_eq_true bit
    have eq := isolated port C separate L joined freeValues i K root j member
    exact ⟨i,eq,eq.symm ▸ two⟩
  · rintro ⟨i,rfl,two⟩
    let K := (C.bicoloredSubgraph c2 c3).connectedComponentMk ⟨port (inner i),Or.inl two⟩
    have root : port (inner i) ∈ C.kempeComponentSet c2 c3 K :=
      C.mem_kempeComponentSet_self _
    exact ⟨K,decide_eq_true ⟨i,two,root⟩,root⟩

include separate L joined freeValues in
theorem unchanged (j : Port r) (notInner : ∀ i : Fin r, j ≠ inner i) :
    prepared port C (port j) = C (port j) := by
  have absent : port j ∉ selected C c2 c3 (bits port C) := by
    intro member
    obtain ⟨i,equal,_⟩ := (selected_iff port C separate L joined freeValues j).mp member
    exact notInner i equal
  change (if _ then Equiv.swap c2 c3 (C (port j)) else C (port j)) = C (port j)
  rw [ite_eq_right absent]

variable
  (fixed : ∀ i : Fin 7, C (port (pre i)) = frame i)
  (binary : ∀ i : Fin (r + 1), C (port (hats (later i))) = c2 ∨
    C (port (hats (later i))) = c3)
  (last : C (port (lastHat r)) = c3)

private theorem palette : ∀ h x y : Color,
    h ≠ c1 → h ≠ c2 → x ≠ h → y ≠ h → x ≠ c1 → y ≠ c1 →
      x ≠ c2 → y ≠ c2 → x ≠ y → False := by
  intro h x y
  cases h <;> cases x <;> cases y <;> simp

include freeValues fixed in
/-- Two adjacent petals at the first inner hat already prohibit direct
extension when that hat has colour two. Recolouring is necessary. -/
theorem not_direct (positive : 0 < r)
    (firstTwo : C (port (hats (later (0 : Fin (r + 1))))) = c2) :
    ¬ ∃ F : (FanTailResetRepair.graph (H := H) port).Coloring Color,
      ∀ v, F (.inl v) = C v := by
  rintro ⟨F,same⟩
  let i : Fin (r + 2) := ⟨1,by omega⟩
  let j : Fin (r + 2) := ⟨2,by omega⟩
  let x : Vertex V (r + 2) := .inr (some (i,true))
  let y : Vertex V (r + 2) := .inr (some (j,false))
  have hub1 : F (.inr none) ≠ c1 := by
    simpa [same,fixed,frame] using F.valid (show (FanTailResetRepair.graph (H := H) port).Adj
      (.inr none) (.inl (port (pre 1))) from Or.inr (Or.inl rfl))
  have hub2 : F (.inr none) ≠ c2 := by
    simpa [same,fixed,frame] using F.valid (show (FanTailResetRepair.graph (H := H) port).Adj
      (.inr none) (.inl (port (pre 0))) from Or.inl rfl)
  have xh : F x ≠ F (.inr none) := F.valid (show
    (FanTailResetRepair.graph (H := H) port).Adj x (.inr none) from True.intro)
  have yh : F y ≠ F (.inr none) := F.valid (show
    (FanTailResetRepair.graph (H := H) port).Adj y (.inr none) from True.intro)
  have x1 : F x ≠ c1 := by
    have bad := F.valid (show (FanTailResetRepair.graph (H := H) port).Adj
      x (.inl (port (frees i))) from Or.inr (Or.inl rfl))
    rw [same,freeValues] at bad
    simpa [i] using bad
  have y1 : F y ≠ c1 := by
    have bad := F.valid (show (FanTailResetRepair.graph (H := H) port).Adj
      y (.inl (port (frees j))) from Or.inr (Or.inl rfl))
    rw [same,freeValues] at bad
    simpa [j] using bad
  have x2 : F x ≠ c2 := by
    have bad := F.valid (show (FanTailResetRepair.graph (H := H) port).Adj
      x (.inl (port (hats i.succ))) from Or.inl rfl)
    rw [same] at bad
    have equal : hats i.succ = hats (later (0 : Fin (r + 1))) := by apply Fin.ext; rfl
    rw [equal,firstTwo] at bad
    exact bad
  have y2 : F y ≠ c2 := by
    have bad := F.valid (show (FanTailResetRepair.graph (H := H) port).Adj
      y (.inl (port (hats j.castSucc))) from Or.inl rfl)
    rw [same] at bad
    have equal : hats j.castSucc = hats (later (0 : Fin (r + 1))) := by apply Fin.ext; rfl
    rw [equal,firstTwo] at bad
    exact bad
  have xy : F x ≠ F y := F.valid (show
    (FanTailResetRepair.graph (H := H) port).Adj x y from Or.inr rfl)
  exact palette _ _ _ hub1 hub2 xh yh x1 y1 x2 y2 xy

include separate L joined freeValues fixed in
theorem prepared_frame (i : Fin 7) : prepared port C (port (pre i)) = frame i := by
  rw [unchanged port C separate L joined freeValues (pre i),fixed]
  intro j equal
  have := congrArg Fin.val equal
  dsimp [pre,inner,hats,later] at this
  have := i.isLt
  omega

include separate L joined freeValues in
theorem free (i : Fin (r + 2)) :
    prepared port C (port (frees i)) = if i.val = 0 then c2 else c1 := by
  rw [unchanged port C separate L joined freeValues (frees i),freeValues]
  intro j equal
  have := congrArg Fin.val equal
  dsimp [frees,inner,hats,later] at this
  omega

include separate L joined freeValues binary last in
theorem tail (i : Fin (r + 1)) : prepared port C (port (hats (later i))) = c3 := by
  rcases binary i with two | three
  · have bound : i.val < r := by
      by_contra no
      have eq : hats (later i) = lastHat r := by
        apply Fin.ext
        dsimp [hats,later,lastHat]
        have := i.isLt
        omega
      rw [eq,last] at two
      contradiction
    let j : Fin r := ⟨i.val,bound⟩
    have equal : hats (later i) = inner j := by apply Fin.ext; rfl
    have member := (selected_iff port C separate L joined freeValues
      (hats (later i))).mpr ⟨j,equal,two⟩
    change (if _ then Equiv.swap c2 c3 (C _) else C _) = c3
    rw [ite_eq_left member,two]
    rfl
  · have absent : port (hats (later i)) ∉ selected C c2 c3 (bits port C) := by
      intro member
      obtain ⟨_,_,two⟩ := (selected_iff port C separate L joined freeValues _).mp member
      rw [three] at two
      contradiction
    change (if _ then Equiv.swap c2 c3 (C _) else C _) = c3
    rw [ite_eq_right absent,three]

include separate L joined freeValues fixed binary last in
theorem hat (i : Fin (r + 3)) :
    prepared port C (port (hats i)) = if i.val = 0 then c0 else c3 := by
  by_cases zero : i.val = 0
  · have eq : hats i = pre 3 := by apply Fin.ext; dsimp [hats,pre]; omega
    rw [eq,prepared_frame port C separate L joined freeValues fixed]
    simp [frame,zero]
  · by_cases one : i.val = 1
    · have eq : hats i = pre 5 := by apply Fin.ext; dsimp [hats,pre]; omega
      rw [eq,prepared_frame port C separate L joined freeValues fixed]
      simp [frame,zero]
    · let j : Fin (r + 1) := ⟨i.val-2,by have := i.isLt; omega⟩
      have eq : later j = i := by apply Fin.ext; dsimp [later,j]; omega
      rw [← eq,tail port C separate L joined freeValues binary last]
      simp [later]

private def left {r : ℕ} (i : Fin (r + 2)) : Color := if i.val = 0 then c1 else c2

include separate L joined freeValues fixed binary last in
/-- The common phase and every reconstructed petal use one whole field. -/
def reconstruct : (FanTailResetRepair.graph (H := H) port).Coloring Color := by
  let D := prepared port C
  have p := prepared_frame port C separate L joined freeValues fixed
  have f := free port C separate L joined freeValues
  have h := hat port C separate L joined freeValues fixed binary last
  have path : PathColours c3 (D (port (pre 2))) (D (port (pre 0)))
      (fun i => D (port (frees i))) left (fun _ => c0) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i; dsimp [left]; split_ifs <;> decide
    · intro i; decide
    · intro i; rw [f]; dsimp [left]; split_ifs <;> decide
    · intro i; rw [f]; split_ifs <;> decide
    · intro i; dsimp [left]; split_ifs <;> decide
    · intro i first; rw [p]; simp [left,first,frame]
    · intro i j next; dsimp [left]; split_ifs <;> decide
    · intro i final; rw [p]; decide
  apply fill_general H (port (pre 0)) (port (pre 1)) (port (pre 2))
    (port ∘ hats) (port ∘ frees) D c3 left (fun _ => c0)
    (by rw [p]; decide) (by rw [p]; decide) (by rw [p]; decide) ?_ ?_ path
  · intro i
    change left i ≠ D (port (hats i.castSucc))
    rw [h]
    dsimp [left]
    split_ifs <;> decide
  · intro i
    change c0 ≠ D (port (hats i.succ))
    rw [h]
    simp

theorem exterior (v : V) :
    reconstruct port C separate L joined freeValues fixed binary last (.inl v) =
      prepared port C v := rfl

include separate L joined freeValues fixed binary last in
theorem repair [Finite V] :
    ∃ D : H.Coloring Color, ∃ _h : History C D,
      ∃ F : (FanTailResetRepair.graph (H := H) port).Coloring Color,
        ∀ v, F (.inl v) = D v := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨history⟩ := physical C c2 c3 (bits port C)
  exact ⟨prepared port C,history,reconstruct port C separate L joined freeValues
    fixed binary last,fun _ => rfl⟩

end
end FourColor.FanInnerHatRepair
