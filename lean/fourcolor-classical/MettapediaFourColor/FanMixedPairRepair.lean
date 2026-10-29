import MettapediaFourColor.FanEndMixedReconstruction
import MettapediaFourColor.KempeBoundaryOrder

/-!
# Adaptive repair of Winn's mixed degree-seven source

This is case A(3) of C. E. Winn, On Certain Reductions in the Four Color
Problem, Journal of Mathematics and Physics 16 (1937), 159–171.

The two free ports have different non-end colours. At most three actual
component switches suffice. Each crossing exclusion is supplied by one
spherical collar, and later components belong to the updated whole field.
The all-middle-colour source and larger fans are separate obligations.
-/

namespace FourColor.FanMixedPairRepair

open Color SimpleGraph PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

abbrev hats : Fin 3 → Fin 8 := ![3,5,7]
abbrev frees : Fin 2 → Fin 8 := ![4,6]

/-- The initial field and its two intermediate stages. -/
def frame (s : Fin 3) : Fin 8 → Color :=
  ![c2,c1,c2,if s = 0 then c0 else c3,c1,c0,if s = 2 then c2 else c3,c0]

def endH (hit : Bool) (i : Fin 8) : Color :=
  if i = 7 ∨ (hit = true ∧ i = 1) then Equiv.swap c0 c1 (frame 1 i) else frame 1 i

def endD (i : Fin 8) : Color := if i = 3 then c0 else frame 2 i

variable {W : Type*} {H : SimpleGraph W} (port : Fin 8 → W)

abbrev graph := target H (port 0) (port 1) (port 2) (port ∘ hats) (port ∘ frees)

def Complete (C : H.Coloring Color) : Prop :=
  ∃ D : (graph (H := H) port).Coloring Color, ∀ w, D (.inl w) = C w

private theorem inactive (C : H.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (f : Fin 8 → Color)
    (same : ∀ i, C (port i) = f i) (i : Fin 8) (ha : f i ≠ a) (hb : f i ≠ b) :
    port i ∉ C.kempeComponentSet a b K := by
  intro mem
  have active := C.mem_bicoloredSet_of_mem_kempeComponentSet mem
  rw [same] at active
  exact active.elim ha hb

/-- A separated free port finishes in one physical exchange. -/
private theorem finish_e (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1)))
    (late : Bool) (C : H.Coloring Color)
    (same : ∀ i, C (port i) = frame (if late then 2 else 0) i)
    (K : (C.bicoloredSubgraph c2 c1).ConnectedComponent)
    (root : port 4 ∈ C.kempeComponentSet c2 c1 K)
    (avoid : port 2 ∉ C.kempeComponentSet c2 c1 K) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧ Complete port D := by
  classical
  have a1 : port 1 ∉ C.kempeComponentSet c2 c1 K := by
    intro mem
    exact avoid (C.mem_kempeComponentSet_of_adj mem (edges 1) (Or.inl (same 2)))
  have a0 : port 0 ∉ C.kempeComponentSet c2 c1 K := by
    intro mem
    exact a1 (C.mem_kempeComponentSet_of_adj mem (edges 0) (Or.inr (same 1)))
  let D := C.swapOnKempeComponent c2 c1 K
  have unchanged (i : Fin 8) (absent : port i ∉ C.kempeComponentSet c2 c1 K) :
      D (port i) = C (port i) := by
    change (if port i ∈ C.kempeComponentSet c2 c1 K then
      Equiv.swap c2 c1 (C (port i)) else C (port i)) = _
    simp only [ite_eq_right absent]
  let F := FanEndMixedReconstruction.reconstruct_end (k := 1)
    H (port 0) (port 1) (port 2) (port ∘ hats) (port ∘ frees) D
    (by rw [unchanged 0 a0,same]; cases late <;> decide)
    (by rw [unchanged 1 a1,same]; cases late <;> decide)
    (by rw [unchanged 2 avoid,same]; cases late <;> decide)
    (by
      intro i hi
      have eq : i = 0 := Fin.ext hi
      subst i
      change D (port 3) = c0 ∨ D (port 3) = c3
      rw [unchanged 3 (inactive port C c2 c1 K _ same 3
        (by cases late <;> decide) (by cases late <;> decide)),same]
      cases late <;> decide)
    (by
      intro i hi
      fin_cases i
      · simp at hi
      · change D (port 5) = c0
        rw [unchanged 5 (inactive port C c2 c1 K _ same 5
          (by cases late <;> decide) (by cases late <;> decide)),same]
        cases late <;> decide
      · change D (port 7) = c0
        rw [unchanged 7 (inactive port C c2 c1 K _ same 7
          (by cases late <;> decide) (by cases late <;> decide)),same]
        cases late <;> decide)
    (by
      change (if port 4 ∈ C.kempeComponentSet c2 c1 K then
        Equiv.swap c2 c1 (C (port 4)) else C (port 4)) = c2
      rw [ite_eq_left root,same]
      cases late <;> decide)
  exact ⟨D,.cons (.switch C c2 c1 K) (.refl D),rfl,F,fun _ => rfl⟩

/-- The right hat is chosen in the updated field. Its component can also
contain the middle port; that correlated change is retained. -/
private theorem finish_h (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1)))
    (C : H.Coloring Color) (same : ∀ i, C (port i) = frame 1 i)
    (K : (C.bicoloredSubgraph c0 c1).ConnectedComponent)
    (root : port 7 ∈ C.kempeComponentSet c0 c1 K)
    (avoid : port 5 ∉ C.kempeComponentSet c0 c1 K) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧ Complete port D := by
  classical
  have a4 : port 4 ∉ C.kempeComponentSet c0 c1 K := by
    intro mem
    exact avoid (C.mem_kempeComponentSet_of_adj mem (edges 4) (Or.inl (same 5)))
  let hit := decide (port 1 ∈ C.kempeComponentSet c0 c1 K)
  have at1 : port 1 ∈ C.kempeComponentSet c0 c1 K ↔ hit = true := by simp [hit]
  have members : ∀ i, port i ∈ C.kempeComponentSet c0 c1 K ↔
      i = 7 ∨ (hit = true ∧ i = 1) := by
    intro i
    fin_cases i
    · simpa using inactive port C c0 c1 K _ same 0 (by decide) (by decide)
    · simpa using at1
    · simpa using inactive port C c0 c1 K _ same 2 (by decide) (by decide)
    · simpa using inactive port C c0 c1 K _ same 3 (by decide) (by decide)
    · simpa using a4
    · simpa using avoid
    · simpa using inactive port C c0 c1 K _ same 6 (by decide) (by decide)
    · simpa using root
  let D := C.swapOnKempeComponent c0 c1 K
  have values (i) : D (port i) = endH hit i := by
    change (if port i ∈ C.kempeComponentSet c0 c1 K then
      Equiv.swap c0 c1 (C (port i)) else C (port i)) = _
    simp only [members,same,endH]
  let F := FanEndMixedReconstruction.reconstruct (m := 2) (by decide)
    H (port 0) (port 1) (port 2) (port ∘ hats) (port ∘ frees) D
    (by rw [values]; cases hit <;> decide)
    (by rw [values]; cases hit <;> decide)
    (by rw [values]; cases hit <;> decide)
    (by
      intro i hi
      have eq : i = 0 := Fin.ext hi
      subst i
      change D (port 3) = c3
      rw [values]
      cases hit <;> decide)
    (by
      intro i hi
      have eq : i = 1 := Fin.ext hi
      subst i
      change D (port 5) = c0
      rw [values]
      cases hit <;> decide)
    (by
      intro i hi
      have eq : i = 2 := Fin.ext hi
      subst i
      change D (port 7) = c1
      rw [values]
      cases hit <;> decide)
    (by
      intro i hi
      have eq : i = 2 := Fin.ext (by change i.val = 2; have := i.isLt; omega)
      subst i
      change D (port 7) = c0 ∨ D (port 7) = c1
      rw [values]
      cases hit <;> decide)
    (by
      intro i
      fin_cases i
      all_goals change D (port _) = _
      all_goals rw [values]; cases hit <;> decide)
  exact ⟨D,.cons (.switch C c0 c1 K) (.refl D),rfl,F,fun _ => rfl⟩


/-- The mixed strategy consumes joint complementary separation, not a
new collar whose closing turn would have to be supplied. -/
theorem repair_of_separation (separate : KempeBoundaryOrder.Separation (H := H) (α := Color) port)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1)))
    (C : H.Coloring Color) (initial : ∀ i, C (port i) = frame 0 i) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 3 ∧ Complete port D := by
  classical
  let K := (C.bicoloredSubgraph c2 c1).connectedComponentMk
    ⟨port 4,Or.inr (initial 4)⟩
  have root : port 4 ∈ C.kempeComponentSet c2 c1 K := C.mem_kempeComponentSet_self _
  by_cases at2 : port 2 ∈ C.kempeComponentSet c2 c1 K
  · let L := (C.bicoloredSubgraph c0 c3).connectedComponentMk
      ⟨port 3,Or.inl (initial 3)⟩
    have r3 : port 3 ∈ C.kempeComponentSet c0 c3 L := C.mem_kempeComponentSet_self _
    have after (j : Fin 8) (hj : 4 < j) : port j ∉ C.kempeComponentSet c0 c3 L :=
      separate C c2 c1 c0 c3
        (by decide +kernel) K L 2 3 4 j (by decide) (by decide) hj at2 root r3
    have members : ∀ i, port i ∈ C.kempeComponentSet c0 c3 L ↔ i = 3 := by
      intro i
      fin_cases i
      · simpa using inactive port C c0 c3 L _ initial 0 (by decide) (by decide)
      · simpa using inactive port C c0 c3 L _ initial 1 (by decide) (by decide)
      · simpa using inactive port C c0 c3 L _ initial 2 (by decide) (by decide)
      · simpa using r3
      · simpa using inactive port C c0 c3 L _ initial 4 (by decide) (by decide)
      · simpa using after 5 (by decide)
      · simpa using after 6 (by decide)
      · simpa using after 7 (by decide)
    let D := C.swapOnKempeComponent c0 c3 L
    have first : ∀ i, D (port i) = frame 1 i := by
      intro i
      change (if port i ∈ C.kempeComponentSet c0 c3 L then
        Equiv.swap c0 c3 (C (port i)) else C (port i)) = _
      rw [if_congr (members i) rfl rfl,initial]
      fin_cases i <;> decide
    let M := (D.bicoloredSubgraph c0 c1).connectedComponentMk
      ⟨port 7,Or.inl (first 7)⟩
    have r7 : port 7 ∈ D.kempeComponentSet c0 c1 M := D.mem_kempeComponentSet_self _
    by_cases at5 : port 5 ∈ D.kempeComponentSet c0 c1 M
    · let N := (D.bicoloredSubgraph c2 c3).connectedComponentMk
        ⟨port 6,Or.inr (first 6)⟩
      have r6 : port 6 ∈ D.kempeComponentSet c2 c3 N := D.mem_kempeComponentSet_self _
      have before (j : Fin 8) (hj : j < 5) : port j ∉ D.kempeComponentSet c2 c3 N := by
        intro bad
        exact separate D c2 c3 c0 c1
          (by decide +kernel) N M j 5 6 7 hj (by decide) (by decide) bad r6 at5 r7
      have membersN : ∀ i, port i ∈ D.kempeComponentSet c2 c3 N ↔ i = 6 := by
        intro i
        fin_cases i
        · simpa using before 0 (by decide)
        · simpa using inactive port D c2 c3 N _ first 1 (by decide) (by decide)
        · simpa using before 2 (by decide)
        · simpa using before 3 (by decide)
        · simpa using inactive port D c2 c3 N _ first 4 (by decide) (by decide)
        · simpa using inactive port D c2 c3 N _ first 5 (by decide) (by decide)
        · simpa using r6
        · simpa using inactive port D c2 c3 N _ first 7 (by decide) (by decide)
      let E := D.swapOnKempeComponent c2 c3 N
      have second : ∀ i, E (port i) = frame 2 i := by
        intro i
        change (if port i ∈ D.kempeComponentSet c2 c3 N then
          Equiv.swap c2 c3 (D (port i)) else D (port i)) = _
        rw [if_congr (membersN i) rfl rfl,first]
        fin_cases i <;> decide
      let A := (E.bicoloredSubgraph c2 c1).connectedComponentMk
        ⟨port 4,Or.inr (second 4)⟩
      have r4 : port 4 ∈ E.kempeComponentSet c2 c1 A := E.mem_kempeComponentSet_self _
      by_cases e2 : port 2 ∈ E.kempeComponentSet c2 c1 A
      · let B := (E.bicoloredSubgraph c0 c3).connectedComponentMk
          ⟨port 3,Or.inr (second 3)⟩
        have r3' : port 3 ∈ E.kempeComponentSet c0 c3 B := E.mem_kempeComponentSet_self _
        have after' (j : Fin 8) (hj : 4 < j) : port j ∉ E.kempeComponentSet c0 c3 B :=
          separate E c2 c1 c0 c3
            (by decide +kernel) A B 2 3 4 j (by decide) (by decide) hj e2 r4 r3'
        have membersB : ∀ i, port i ∈ E.kempeComponentSet c0 c3 B ↔ i = 3 := by
          intro i
          fin_cases i
          · simpa using inactive port E c0 c3 B _ second 0 (by decide) (by decide)
          · simpa using inactive port E c0 c3 B _ second 1 (by decide) (by decide)
          · simpa using inactive port E c0 c3 B _ second 2 (by decide) (by decide)
          · simpa using r3'
          · simpa using inactive port E c0 c3 B _ second 4 (by decide) (by decide)
          · simpa using after' 5 (by decide)
          · simpa using inactive port E c0 c3 B _ second 6 (by decide) (by decide)
          · simpa using after' 7 (by decide)
        let F := E.swapOnKempeComponent c0 c3 B
        have final : ∀ i, F (port i) = endD i := by
          intro i
          change (if port i ∈ E.kempeComponentSet c0 c3 B then
            Equiv.swap c0 c3 (E (port i)) else E (port i)) = _
          rw [if_congr (membersB i) rfl rfl,second]
          fin_cases i <;> decide
        have filled : Complete port F := by
          apply (PairedFanReconstruction.reconstruct_iff H
            (port 0) (port 1) (port 2) (port ∘ hats) (port ∘ frees)
            (by decide) F c0
            (by rw [final]; decide) (by rw [final]; decide) (by rw [final]; decide)
            (by intro i; fin_cases i <;> rw [Function.comp_apply,final] <;> decide)
            (by intro i; fin_cases i <;> rw [Function.comp_apply,final] <;> decide)).mpr
          exact Or.inr ⟨1,by rw [Function.comp_apply,final,final]; decide⟩
        exact ⟨F,.cons (.switch C c0 c3 L)
          (.cons (.switch D c2 c3 N) (.cons (.switch E c0 c3 B) (.refl F))),
          by rfl,filled⟩
      · obtain ⟨F,h,len,done⟩ := finish_e port edges true E second A r4 e2
        refine ⟨F,.cons (.switch C c0 c3 L) (.cons (.switch D c2 c3 N) h),?_,done⟩
        change (h.length + 1) + 1 ≤ 3
        omega
    · obtain ⟨E,h,len,done⟩ := finish_h port edges D first M r7 at5
      refine ⟨E,.cons (.switch C c0 c3 L) h,?_,done⟩
      change h.length + 1 ≤ 3
      omega
  · obtain ⟨D,h,len,done⟩ := finish_e port edges false C initial K root at2
    exact ⟨D,h,by omega,done⟩

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {data : Data G}

/-- Winn's mixed branch, with all geometric exchange choices supplied.
The conclusion retains a physical history and the entire final exterior. -/
theorem repair (s : FacialComponentBoundary.Collar H data 8)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (edges : ∀ i : Fin 8, H.Adj (s.port i) (s.port (i+1)))
    (C : H.Coloring Color) (initial : ∀ i, C (s.port i) = frame 0 i) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 3 ∧ Complete s.port D :=
  repair_of_separation s.port
    (KempeBoundaryOrder.of_collar s cyclic connected planar) edges C initial

end
end FourColor.FanMixedPairRepair
