import MettapediaFourColor.FanMixedPairRepair

/-!
# Adaptive repair of an end-mixed fan at arbitrary width

The first free port has colour one; every later free port has colour three.
All hats initially have colour zero, and the two ends have colour two.
Every exchange uses a component of the current whole exterior. The original
spherical collar is retained when excluding connections to distant ports.
-/

namespace FourColor.FanEndMixedRepair

open Color SimpleGraph PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

variable {k : ℕ}

abbrev Port (k : ℕ) := Fin (2 * (k + 2) + 4)

def pre (i : Fin 8) : Port k := ⟨i.val, by have := i.isLt; omega⟩

def hats (i : Fin (k + 3)) : Port k := ⟨2 * i.val + 3, by have := i.isLt; omega⟩

def frees (i : Fin (k + 2)) : Port k := ⟨2 * i.val + 4, by have := i.isLt; omega⟩

def frame (s : Fin 3) (i : Port k) : Color :=
  if i.val = 0 ∨ i.val = 2 then c2
  else if i.val = 1 ∨ i.val = 4 then c1
  else if i.val = 3 then if s = 0 then c0 else c3
  else if i.val = 6 ∧ s = 2 then c2
  else if i.val % 2 = 1 then c0 else c3

theorem frame_pre (s : Fin 3) (i : Fin 8) :
    frame (k := k) s (pre i) = FanMixedPairRepair.frame s i := by
  fin_cases s <;> fin_cases i <;> norm_num [frame,pre,FanMixedPairRepair.frame]

theorem frame_hats (s : Fin 3) (i : Fin (k + 3)) :
    frame s (hats i) = if i.val = 0 then (if s = 0 then c0 else c3) else c0 := by
  unfold frame hats
  split_ifs <;> simp_all
  all_goals omega

theorem frame_frees (s : Fin 3) (i : Fin (k + 2)) :
    frame s (frees i) = if i.val = 0 then c1 else if i.val = 1 ∧ s = 2 then c2 else c3 := by
  unfold frame frees
  split_ifs <;> simp_all

variable {W : Type*} {H : SimpleGraph W} (port : Port k → W)

abbrev graph := target H (port (pre 0)) (port (pre 1)) (port (pre 2))
  (port ∘ hats) (port ∘ frees)

def Complete (C : H.Coloring Color) : Prop :=
  ∃ D : (graph (H := H) port).Coloring Color, ∀ w, D (.inl w) = C w

private theorem inactive (C : H.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (f : Port k → Color)
    (same : ∀ i, C (port i) = f i) (i : Port k) (ha : f i ≠ a) (hb : f i ≠ b) :
    port i ∉ C.kempeComponentSet a b K := by
  intro mem
  have active := C.mem_bicoloredSet_of_mem_kempeComponentSet mem
  rw [same] at active
  exact active.elim ha hb

private theorem unchanged (C : H.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (i : Port k)
    (absent : port i ∉ C.kempeComponentSet a b K) :
    (C.swapOnKempeComponent a b K) (port i) = C (port i) := by
  classical
  change (if port i ∈ C.kempeComponentSet a b K then
    Equiv.swap a b (C (port i)) else C (port i)) = _
  exact ite_eq_right absent

private theorem finish_e
    (edges : ∀ i : Fin 7, H.Adj (port (pre i.castSucc)) (port (pre i.succ)))
    (late : Bool) (C : H.Coloring Color)
    (same : ∀ i, C (port i) = frame (if late then 2 else 0) i)
    (K : (C.bicoloredSubgraph c2 c1).ConnectedComponent)
    (root : port (pre 4) ∈ C.kempeComponentSet c2 c1 K)
    (avoid : port (pre 2) ∉ C.kempeComponentSet c2 c1 K) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧ Complete port D := by
  classical
  have a1 : port (pre 1) ∉ C.kempeComponentSet c2 c1 K := by
    intro mem
    apply avoid
    apply C.mem_kempeComponentSet_of_adj mem (edges 1)
    left
    rw [same,frame_pre]
    cases late <;> rfl
  have a0 : port (pre 0) ∉ C.kempeComponentSet c2 c1 K := by
    intro mem
    apply a1
    apply C.mem_kempeComponentSet_of_adj mem (edges 0)
    right
    rw [same,frame_pre]
    cases late <;> rfl
  let D := C.swapOnKempeComponent c2 c1 K
  let F := FanEndMixedReconstruction.reconstruct_end (k := k + 1)
    H (port (pre 0)) (port (pre 1)) (port (pre 2))
    (port ∘ hats) (port ∘ frees) D
    (by rw [unchanged port C c2 c1 K _ a0,same,frame_pre]; cases late <;> rfl)
    (by rw [unchanged port C c2 c1 K _ a1,same,frame_pre]; cases late <;> rfl)
    (by rw [unchanged port C c2 c1 K _ avoid,same,frame_pre]; cases late <;> rfl)
    (by
      intro i hi
      change D (port (hats i)) = c0 ∨ D (port (hats i)) = c3
      have h0 : frame (if late then 2 else 0) (hats i) = c0 ∨
          frame (if late then 2 else 0) (hats i) = c3 := by
        rw [frame_hats,ite_eq_left hi]
        cases late <;> decide
      rw [unchanged port C c2 c1 K _ (inactive port C c2 c1 K _ same _
        (by rcases h0 with h | h <;> rw [h] <;> decide)
        (by rcases h0 with h | h <;> rw [h] <;> decide)),same]
      exact h0)
    (by
      intro i hi
      change D (port (hats i)) = c0
      have hv : frame (if late then 2 else 0) (hats i) = c0 := by
        rw [frame_hats,ite_eq_right (by omega)]
      rw [unchanged port C c2 c1 K _ (inactive port C c2 c1 K _ same _
        (by rw [hv]; decide) (by rw [hv]; decide)),same,hv])
    (by
      change (if port (frees 0) ∈ C.kempeComponentSet c2 c1 K then
        Equiv.swap c2 c1 (C (port (frees 0))) else C (port (frees 0))) = c2
      have eq : frees (0 : Fin (k + 2)) = pre 4 := by apply Fin.ext; rfl
      rw [eq,ite_eq_left root,same,frame_pre]
      cases late <;> rfl)
  exact ⟨D,.cons (.switch C c2 c1 K) (.refl D),rfl,F,fun _ => rfl⟩

private theorem finish_h
    (edges : ∀ i : Fin 7, H.Adj (port (pre i.castSucc)) (port (pre i.succ)))
    (C : H.Coloring Color) (same : ∀ i, C (port i) = frame 1 i)
    (K : (C.bicoloredSubgraph c0 c1).ConnectedComponent)
    (root : port (pre 7) ∈ C.kempeComponentSet c0 c1 K)
    (avoid : port (pre 5) ∉ C.kempeComponentSet c0 c1 K) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧ Complete port D := by
  classical
  have a4 : port (pre 4) ∉ C.kempeComponentSet c0 c1 K := by
    intro mem
    apply avoid
    apply C.mem_kempeComponentSet_of_adj mem (edges 4)
    left
    rw [same,frame_pre]
    rfl
  let D := C.swapOnKempeComponent c0 c1 K
  have still (i : Port k) (ha : frame 1 i ≠ c0) (hb : frame 1 i ≠ c1) :
      D (port i) = frame 1 i := by
    rw [unchanged port C c0 c1 K _ (inactive port C c0 c1 K _ same _ ha hb),same]
  have hat_values (i : Fin (k + 3)) (hi : 2 ≤ i.val) :
      D (port (hats i)) = c0 ∨ D (port (hats i)) = c1 := by
    change (if port (hats i) ∈ C.kempeComponentSet c0 c1 K then
      Equiv.swap c0 c1 (C (port (hats i))) else C (port (hats i))) = c0 ∨
      (if port (hats i) ∈ C.kempeComponentSet c0 c1 K then
        Equiv.swap c0 c1 (C (port (hats i))) else C (port (hats i))) = c1
    have not0 : i.val ≠ 0 := by omega
    simp only [same,frame_hats,ite_eq_right not0]
    split_ifs <;> decide
  let F := FanEndMixedReconstruction.reconstruct (m := k + 2) (by omega)
    H (port (pre 0)) (port (pre 1)) (port (pre 2))
    (port ∘ hats) (port ∘ frees) D
    (by rw [still _ (by rw [frame_pre]; decide) (by rw [frame_pre]; decide),frame_pre]; rfl)
    (by
      change (if port (pre 1) ∈ C.kempeComponentSet c0 c1 K then
        Equiv.swap c0 c1 (C (port (pre 1))) else C (port (pre 1))) = c0 ∨
        (if port (pre 1) ∈ C.kempeComponentSet c0 c1 K then
          Equiv.swap c0 c1 (C (port (pre 1))) else C (port (pre 1))) = c1
      simp only [same,frame_pre]
      split_ifs <;> decide)
    (by rw [still _ (by rw [frame_pre]; decide) (by rw [frame_pre]; decide),frame_pre]; rfl)
    (by
      intro i hi
      have eq : hats i = pre 3 := Fin.ext (by dsimp [hats,pre]; omega)
      change D (port (hats i)) = c3
      rw [eq,still _ (by rw [frame_pre]; decide) (by rw [frame_pre]; decide),frame_pre]
      rfl)
    (by
      intro i hi
      have eq : hats i = pre 5 := Fin.ext (by dsimp [hats,pre]; omega)
      change D (port (hats i)) = c0
      rw [eq,unchanged port C c0 c1 K _ avoid,same,frame_pre]
      rfl)
    (by
      intro i hi
      have eq : hats i = pre 7 := Fin.ext (by dsimp [hats,pre]; omega)
      change D (port (hats i)) = c1
      rw [eq]
      change (if port (pre 7) ∈ C.kempeComponentSet c0 c1 K then
        Equiv.swap c0 c1 (C (port (pre 7))) else C (port (pre 7))) = c1
      rw [ite_eq_left root,same,frame_pre]
      rfl)
    hat_values
    (by
      intro i
      change D (port (frees i)) = FanEndMixedReconstruction.blocked i
      by_cases hi : i.val = 0
      · have eq : frees i = pre 4 := Fin.ext (by dsimp [frees,pre]; omega)
        rw [eq,unchanged port C c0 c1 K _ a4,same,frame_pre]
        simp [FanEndMixedReconstruction.blocked,hi,FanMixedPairRepair.frame]
      · have hv : frame 1 (frees i) = c3 := by simp [frame_frees,hi]
        rw [still _ (by rw [hv]; decide) (by rw [hv]; decide),hv]
        simp [FanEndMixedReconstruction.blocked,hi])
  exact ⟨D,.cons (.switch C c0 c1 K) (.refl D),rfl,F,fun _ => rfl⟩


private theorem update01 (i : Port k) :
    (if i = pre 3 then Equiv.swap c0 c3 (frame 0 i) else frame 0 i) = frame 1 i := by
  by_cases hi : i.val = 3
  · have eq : i = pre 3 := Fin.ext hi
    subst i
    rw [ite_eq_left rfl,frame_pre,frame_pre]
    rfl
  · have ne : i ≠ pre 3 := by intro eq; exact hi (congrArg Fin.val eq)
    rw [ite_eq_right ne]
    simp [frame,hi]

private theorem update12 (i : Port k) :
    (if i = pre 6 then Equiv.swap c2 c3 (frame 1 i) else frame 1 i) = frame 2 i := by
  by_cases hi : i.val = 6
  · have eq : i = pre 6 := Fin.ext hi
    subst i
    rw [ite_eq_left rfl,frame_pre,frame_pre]
    rfl
  · have ne : i ≠ pre 6 := by intro eq; exact hi (congrArg Fin.val eq)
    rw [ite_eq_right ne]
    simp [frame,hi]

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {data : Data G}

private theorem isolated03 (s : FacialComponentBoundary.Collar H data (2 * (k + 2) + 4))
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (t : Fin 3) (C : H.Coloring Color) (same : ∀ i, C (s.port i) = frame t i)
    (K : (C.bicoloredSubgraph c2 c1).ConnectedComponent)
    (L : (C.bicoloredSubgraph c0 c3).ConnectedComponent)
    (at2 : s.port (pre 2) ∈ C.kempeComponentSet c2 c1 K)
    (at4 : s.port (pre 4) ∈ C.kempeComponentSet c2 c1 K)
    (at3 : s.port (pre 3) ∈ C.kempeComponentSet c0 c3 L) :
    ∀ i, s.port i ∈ C.kempeComponentSet c0 c3 L ↔ i = pre 3 := by
  intro i
  by_cases eq3 : i = pre 3
  · subst i
    simp only [at3]
  have ne3 : i.val ≠ 3 := by intro h; exact eq3 (Fin.ext h)
  have absent : s.port i ∉ C.kempeComponentSet c0 c3 L := by
    by_cases later : 4 < i.val
    · exact s.complementary cyclic connected planar C c2 c1 c0 c3
        (by decide +kernel) K L (pre 2) (pre 3) (pre 4) i
        (by change (2 : ℕ) < 3; decide) (by change (3 : ℕ) < 4; decide) later at2 at4 at3
    · have early : i.val = 0 ∨ i.val = 2 ∨ i.val = 1 ∨ i.val = 4 := by omega
      have value : frame t i = c1 ∨ frame t i = c2 := by
        rcases early with h | h | h | h <;> simp [frame,h]
      exact inactive s.port C c0 c3 L _ same i
        (by rcases value with h | h <;> rw [h] <;> decide)
        (by rcases value with h | h <;> rw [h] <;> decide)
  simp only [absent,eq3]

private theorem isolated23 (s : FacialComponentBoundary.Collar H data (2 * (k + 2) + 4))
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (C : H.Coloring Color) (same : ∀ i, C (s.port i) = frame 1 i)
    (K : (C.bicoloredSubgraph c0 c1).ConnectedComponent)
    (L : (C.bicoloredSubgraph c2 c3).ConnectedComponent)
    (at5 : s.port (pre 5) ∈ C.kempeComponentSet c0 c1 K)
    (at7 : s.port (pre 7) ∈ C.kempeComponentSet c0 c1 K)
    (at6 : s.port (pre 6) ∈ C.kempeComponentSet c2 c3 L) :
    ∀ i, s.port i ∈ C.kempeComponentSet c2 c3 L ↔ i = pre 6 := by
  intro i
  by_cases eq6 : i = pre 6
  · subst i
    simp only [at6]
  have ne6 : i.val ≠ 6 := by intro h; exact eq6 (Fin.ext h)
  have absent : s.port i ∉ C.kempeComponentSet c2 c3 L := by
    by_cases early : i.val < 5
    · intro bad
      exact s.complementary cyclic connected planar C c2 c3 c0 c1
        (by decide +kernel) L K i (pre 5) (pre 6) (pre 7)
        early (by change (5 : ℕ) < 6; decide) (by change (6 : ℕ) < 7; decide) bad at6 at5 at7
    by_cases later : 7 < i.val
    · exact s.complementary cyclic connected planar C c0 c1 c2 c3
        (by decide +kernel) K L (pre 5) (pre 6) (pre 7) i
        (by change (5 : ℕ) < 6; decide) (by change (6 : ℕ) < 7; decide) later at5 at7 at6
    have value : frame 1 i = c0 := by
      have cases : i.val = 5 ∨ i.val = 7 := by omega
      rcases cases with h | h <;> norm_num [frame,h]
    exact inactive s.port C c2 c3 L _ same i
      (by rw [value]; decide) (by rw [value]; decide)
  simp only [absent,eq6]

/-- At most three actual exchanges repair the end-mixed source for every
number of petal pairs at least two. The returned target retains the entire
final exterior field, not independently selected boundary values. -/
theorem repair (s : FacialComponentBoundary.Collar H data (2 * (k + 2) + 4))
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (edges : ∀ i : Fin 7, H.Adj (s.port (pre i.castSucc)) (s.port (pre i.succ)))
    (C : H.Coloring Color) (initial : ∀ i, C (s.port i) = frame 0 i) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 3 ∧ Complete s.port D := by
  classical
  have initial8 (i : Fin 8) : C (s.port (pre i)) = FanMixedPairRepair.frame 0 i := by
    rw [initial,frame_pre]
  let K := (C.bicoloredSubgraph c2 c1).connectedComponentMk
    ⟨s.port (pre 4),Or.inr (initial8 4)⟩
  have r4 : s.port (pre 4) ∈ C.kempeComponentSet c2 c1 K := C.mem_kempeComponentSet_self _
  by_cases at2 : s.port (pre 2) ∈ C.kempeComponentSet c2 c1 K
  · let L := (C.bicoloredSubgraph c0 c3).connectedComponentMk
      ⟨s.port (pre 3),Or.inl (initial8 3)⟩
    have r3 : s.port (pre 3) ∈ C.kempeComponentSet c0 c3 L := C.mem_kempeComponentSet_self _
    have members := isolated03 s cyclic connected planar 0 C initial K L at2 r4 r3
    let D := C.swapOnKempeComponent c0 c3 L
    have first : ∀ i, D (s.port i) = frame 1 i := by
      intro i
      change (if s.port i ∈ C.kempeComponentSet c0 c3 L then
        Equiv.swap c0 c3 (C (s.port i)) else C (s.port i)) = _
      rw [if_congr (members i) rfl rfl,initial]
      exact update01 i
    have first8 (i : Fin 8) : D (s.port (pre i)) = FanMixedPairRepair.frame 1 i := by
      rw [first,frame_pre]
    let M := (D.bicoloredSubgraph c0 c1).connectedComponentMk
      ⟨s.port (pre 7),Or.inl (first8 7)⟩
    have r7 : s.port (pre 7) ∈ D.kempeComponentSet c0 c1 M := D.mem_kempeComponentSet_self _
    by_cases at5 : s.port (pre 5) ∈ D.kempeComponentSet c0 c1 M
    · let N := (D.bicoloredSubgraph c2 c3).connectedComponentMk
        ⟨s.port (pre 6),Or.inr (first8 6)⟩
      have r6 : s.port (pre 6) ∈ D.kempeComponentSet c2 c3 N := D.mem_kempeComponentSet_self _
      have membersN := isolated23 s cyclic connected planar D first M N at5 r7 r6
      let E := D.swapOnKempeComponent c2 c3 N
      have second : ∀ i, E (s.port i) = frame 2 i := by
        intro i
        change (if s.port i ∈ D.kempeComponentSet c2 c3 N then
          Equiv.swap c2 c3 (D (s.port i)) else D (s.port i)) = _
        rw [if_congr (membersN i) rfl rfl,first]
        exact update12 i
      have second8 (i : Fin 8) : E (s.port (pre i)) = FanMixedPairRepair.frame 2 i := by
        rw [second,frame_pre]
      let A := (E.bicoloredSubgraph c2 c1).connectedComponentMk
        ⟨s.port (pre 4),Or.inr (second8 4)⟩
      have r4' : s.port (pre 4) ∈ E.kempeComponentSet c2 c1 A := E.mem_kempeComponentSet_self _
      by_cases e2 : s.port (pre 2) ∈ E.kempeComponentSet c2 c1 A
      · let B := (E.bicoloredSubgraph c0 c3).connectedComponentMk
          ⟨s.port (pre 3),Or.inr (second8 3)⟩
        have r3' : s.port (pre 3) ∈ E.kempeComponentSet c0 c3 B := E.mem_kempeComponentSet_self _
        have membersB := isolated03 s cyclic connected planar 2 E second A B e2 r4' r3'
        let F := E.swapOnKempeComponent c0 c3 B
        have value (i : Port k) : F (s.port i) =
            if i = pre 3 then Equiv.swap c0 c3 (frame 2 i) else frame 2 i := by
          change (if s.port i ∈ E.kempeComponentSet c0 c3 B then
            Equiv.swap c0 c3 (E (s.port i)) else E (s.port i)) = _
          rw [if_congr (membersB i) rfl rfl,second]
        have hat_values (i : Fin (k + 3)) : F (s.port (hats i)) = c0 := by
          rw [value]
          by_cases hi : i.val = 0
          · have eq : hats i = pre 3 := Fin.ext (by dsimp [hats,pre]; omega)
            rw [ite_eq_left eq,frame_hats,ite_eq_left hi]
            rfl
          · have ne : hats i ≠ pre 3 := by
              intro eq
              have := congrArg Fin.val eq
              dsimp [hats,pre] at this
              omega
            rw [ite_eq_right ne,frame_hats,ite_eq_right hi]
        have free_values (i : Fin (k + 2)) : F (s.port (frees i)) = frame 2 (frees i) := by
          rw [value,ite_eq_right]
          intro eq
          have := congrArg Fin.val eq
          dsimp [frees,pre] at this
          omega
        have filled : Complete s.port F := by
          apply (PairedFanReconstruction.reconstruct_iff H
            (s.port (pre 0)) (s.port (pre 1)) (s.port (pre 2))
            (s.port ∘ hats) (s.port ∘ frees) (by omega) F c0
            (by rw [value]; simp [pre,frame])
            (by rw [value]; simp [pre,frame])
            (by rw [value]; simp [pre,frame])
            hat_values
            (by
              intro i
              change F (s.port (frees i)) ≠ c0
              rw [free_values,frame_frees]
              split_ifs <;> decide)).mpr
          right
          refine ⟨⟨1,by omega⟩,?_⟩
          change F (s.port (frees ⟨1,by omega⟩)) = F (s.port (pre 0))
          rw [free_values,frame_frees,value]
          simp [pre,frame]
        exact ⟨F,.cons (.switch C c0 c3 L)
          (.cons (.switch D c2 c3 N) (.cons (.switch E c0 c3 B) (.refl F))),
          by rfl,filled⟩
      · obtain ⟨F,h,len,done⟩ := finish_e s.port edges true E second A r4' e2
        refine ⟨F,.cons (.switch C c0 c3 L) (.cons (.switch D c2 c3 N) h),?_,done⟩
        change (h.length + 1) + 1 ≤ 3
        omega
    · obtain ⟨E,h,len,done⟩ := finish_h s.port edges D first M r7 at5
      refine ⟨E,.cons (.switch C c0 c3 L) h,?_,done⟩
      change h.length + 1 ≤ 3
      omega
  · obtain ⟨D,h,len,done⟩ := finish_e s.port edges false C initial K r4 at2
    exact ⟨D,h,by omega,done⟩

end
end FourColor.FanEndMixedRepair
