import MettapediaFourColor.FanMixedPairRepair
import MettapediaFourColor.KempeComplementaryTransport

/-!
# Physical repair of Winn's all-middle degree-seven source

Case A(5) of C. E. Winn, On Certain Reductions in the Four Color Problem,
Journal of Mathematics and Physics 16 (1937), 159–171. The bracketed
branches are decoded using his explanation in A Case of Coloration in the
Four Color Problem, American Journal of Mathematics 59 (1937), 515–528.

Every exchange uses a whole actual component of the current exterior.
Complementary path separation supplies each boundary isolation. The one
component retained through another exchange belongs to a disjoint colour
pair, whose full induced graph is preserved. The target retains the same
complete final exterior colouring. Higher widths and ambient strict
reduction are separate obligations.
-/

namespace FourColor.FanAllMiddleRepair

open Color SimpleGraph PairedFanReconstruction FanMixedPairRepair
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

def source : Fin 8 → Color := ![c2,c1,c2,c0,c1,c0,c1,c0]
private def field1 : Fin 8 → Color := ![c3,c1,c2,c0,c1,c3,c1,c0]
private def field2 : Fin 8 → Color := ![c3,c1,c2,c0,c2,c3,c1,c0]
private def field3 : Fin 8 → Color := ![c1,c3,c2,c0,c2,c3,c1,c0]
private def field4 : Fin 8 → Color := ![c3,c1,c2,c0,c2,c3,c1,c2]
private def field5 : Fin 8 → Color := ![c3,c0,c2,c0,c2,c3,c1,c2]
private def field6 : Fin 8 → Color := ![c3,c1,c2,c0,c2,c3,c0,c2]
private def field7 : Fin 8 → Color := ![c2,c1,c2,c0,c2,c3,c1,c3]
private def field8 : Fin 8 → Color := ![c3,c1,c2,c0,c1,c3,c2,c0]
private def field9 : Fin 8 → Color := ![c1,c3,c2,c0,c1,c3,c2,c0]
private def field10 : Fin 8 → Color := ![c3,c1,c2,c0,c1,c3,c0,c2]
private def field11 : Fin 8 → Color := ![c3,c1,c2,c0,c1,c3,c0,c1]
private def field12 : Fin 8 → Color := ![c3,c2,c1,c0,c1,c3,c0,c2]
private def field13 : Fin 8 → Color := ![c3,c2,c1,c0,c1,c0,c3,c2]
private def field14 : Fin 8 → Color := ![c0,c1,c2,c0,c1,c3,c0,c2]
private def field15 : Fin 8 → Color := ![c0,c3,c2,c0,c1,c3,c0,c2]
private def field16 : Fin 8 → Color := ![c2,c1,c2,c0,c1,c3,c2,c0]
private def field17 : Fin 8 → Color := ![c2,c1,c2,c0,c1,c3,c1,c0]
private def field18 : Fin 8 → Color := ![c2,c0,c2,c0,c1,c3,c1,c0]
private def field19 : Fin 8 → Color := ![c2,c1,c2,c0,c1,c3,c0,c1]
private def field20 : Fin 8 → Color := ![c3,c1,c2,c0,c1,c0,c1,c0]

variable {W : Type*} {H : SimpleGraph W} (port : Fin 8 → W)

private theorem inactive (C : H.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (f : Fin 8 → Color)
    (same : ∀ i, C (port i) = f i) (i : Fin 8) (ha : f i ≠ a) (hb : f i ≠ b) :
    port i ∉ C.kempeComponentSet a b K := by
  intro mem
  have active := C.mem_bicoloredSet_of_mem_kempeComponentSet mem
  rw [same] at active
  exact active.elim ha hb

private theorem excludes (C : H.Coloring Color) (a b : Color)
    (K L : (C.bicoloredSubgraph a b).ConnectedComponent) {u v : Fin 8}
    (ku : port u ∈ C.kempeComponentSet a b K)
    (kv : port v ∉ C.kempeComponentSet a b K)
    (lv : port v ∈ C.kempeComponentSet a b L) :
    port u ∉ C.kempeComponentSet a b L := by
  intro lu
  have eq : K = L := by
    obtain ⟨_,hu⟩ := ku
    obtain ⟨_,hl⟩ := lu
    exact hu.symm.trans hl
  subst L
  exact kv lv

private theorem switch_field (C : H.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (f g : Fin 8 → Color) (selected : List (Fin 8))
    (same : ∀ i, C (port i) = f i)
    (members : ∀ i, port i ∈ C.kempeComponentSet a b K ↔ i ∈ selected)
    (update : ∀ i, (if i ∈ selected then Equiv.swap a b (f i) else f i) = g i) :
    ∀ i, (C.swapOnKempeComponent a b K) (port i) = g i := by
  classical
  intro i
  change (if port i ∈ C.kempeComponentSet a b K then
    Equiv.swap a b (C (port i)) else C (port i)) = _
  rw [if_congr (members i) rfl rfl,same]
  exact update i

private def Interlaces (u v r j : Fin 8) : Prop :=
  (u < r ∧ r < v ∧ v < j) ∨ (j < u ∧ u < r ∧ r < v) ∨
  (u < j ∧ j < v ∧ v < r) ∨ (r < u ∧ u < j ∧ j < v)
instance (u v r j : Fin 8) : Decidable (Interlaces u v r j) := by
  unfold Interlaces
  infer_instance

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {data : Data G}

private theorem crossing (s : FacialComponentBoundary.Collar H data 8)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (C : H.Coloring Color) (a b c d : Color)
    (apart : ∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent) (u v r j : Fin 8)
    (orders : Interlaces u v r j)
    (mu : s.port u ∈ C.kempeComponentSet a b K)
    (mv : s.port v ∈ C.kempeComponentSet a b K)
    (mr : s.port r ∈ C.kempeComponentSet c d L) :
    s.port j ∉ C.kempeComponentSet c d L := by
  rcases orders with ⟨ur,rv,vj⟩ | ⟨ju,ur,rv⟩ | ⟨uj,jv,vr⟩ | ⟨ru,uj,jv⟩
  · exact s.complementary cyclic connected planar C a b c d apart K L
      u r v j ur rv vj mu mv mr
  · intro mj
    exact s.complementary cyclic connected planar C c d a b (fun e h h' => apart e h' h)
      L K j u r v ju ur rv mj mr mu mv
  · intro mj
    exact s.complementary cyclic connected planar C a b c d apart K L
      u j v r uj jv vr mu mv mj mr
  · intro mj
    exact s.complementary cyclic connected planar C c d a b (fun e h h' => apart e h' h)
      L K r u j v ru uj jv mr mj mu mv

private theorem separated_e (s : FacialComponentBoundary.Collar H data 8)
    (_cyclic : data.IsVertexwiseCyclic) (_connected : G.Connected)
    (_planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (_edges : ∀ i : Fin 8, H.Adj (s.port i) (s.port (i+1)))
    (C : H.Coloring Color) (same : ∀ i, C (s.port i) = source i)
    (K : (C.bicoloredSubgraph c1 c2).ConnectedComponent)
    (root : s.port 4 ∈ C.kempeComponentSet c1 c2 K)
    (avoid : s.port 6 ∉ C.kempeComponentSet c1 c2 K) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 1 ∧ Complete s.port D := by
  classical
  let D := C.swapOnKempeComponent c1 c2 K
  have range (i : Fin 8) (active : source i = c1 ∨ source i = c2) :
      D (s.port i) = c1 ∨ D (s.port i) = c2 := by
    change (if s.port i ∈ C.kempeComponentSet c1 c2 K then
      Equiv.swap c1 c2 (C (s.port i)) else C (s.port i)) = c1 ∨
      (if s.port i ∈ C.kempeComponentSet c1 c2 K then
        Equiv.swap c1 c2 (C (s.port i)) else C (s.port i)) = c2
    simp only [same]
    rcases active with h | h <;> rw [h] <;> split_ifs <;> decide
  have h0 : D (s.port 4) = c2 := by
    change (if s.port 4 ∈ C.kempeComponentSet c1 c2 K then
      Equiv.swap c1 c2 (C (s.port 4)) else C (s.port 4)) = c2
    rw [ite_eq_left root,same]
    rfl
  have h1 : D (s.port 6) = c1 := by
    rw [show D (s.port 6) = C (s.port 6) from C.swapOnKempeComponent_apply_of_not_mem avoid,same]
    rfl
  have filled : Complete s.port D := by
    apply (PairedFanReconstruction.reconstruct_iff H (s.port 0) (s.port 1) (s.port 2)
      (s.port ∘ hats) (s.port ∘ frees) (by decide) D c0
      (by rcases range 0 (by decide) with h | h <;> rw [h] <;> decide)
      (by rcases range 1 (by decide) with h | h <;> rw [h] <;> decide)
      (by rcases range 2 (by decide) with h | h <;> rw [h] <;> decide)
      (by
        intro i
        fin_cases i
        all_goals change D (s.port _) = c0
        all_goals rw [show D (s.port _) = C (s.port _) from
          C.swapOnKempeComponent_apply_of_not_mem
            (inactive s.port C c1 c2 K source same _ (by decide) (by decide)),same]
        all_goals rfl)
      (by
        intro i
        fin_cases i
        · change D (s.port 4) ≠ c0
          rcases range 4 (by decide) with h | h <;> rw [h] <;> decide
        · change D (s.port 6) ≠ c0
          rcases range 6 (by decide) with h | h <;> rw [h] <;> decide)).mpr
    right
    by_cases hit : s.port 0 ∈ C.kempeComponentSet c1 c2 K
    · have ha : D (s.port 0) = c1 := by
        change (if s.port 0 ∈ C.kempeComponentSet c1 c2 K then
          Equiv.swap c1 c2 (C (s.port 0)) else C (s.port 0)) = c1
        rw [ite_eq_left hit,same]
        rfl
      exact ⟨1,by change D (s.port 6) = D (s.port 0); rw [h1,ha]⟩
    · have ha : D (s.port 0) = c2 := by
        rw [show D (s.port 0) = C (s.port 0) from C.swapOnKempeComponent_apply_of_not_mem hit,same]
        rfl
      exact ⟨0,by change D (s.port 4) = D (s.port 0); rw [h0,ha]⟩
  exact ⟨D,.cons (.switch C c1 c2 K) (.refl D),by rfl,filled⟩

private theorem left_branch (s : FacialComponentBoundary.Collar H data 8)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (edges : ∀ i : Fin 8, H.Adj (s.port i) (s.port (i+1)))
    (C : H.Coloring Color) (same : ∀ i, C (s.port i) = field1 i)
    (F : (C.bicoloredSubgraph c0 c3).ConnectedComponent)
    (rootF : s.port 5 ∈ C.kempeComponentSet c0 c3 F)
    (hitF : s.port 3 ∈ C.kempeComponentSet c0 c3 F):
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 3 ∧ Complete s.port D := by
  classical
  have at1 : s.port 1 ∉ C.kempeComponentSet c0 c3 F :=
    inactive s.port C c0 c3 F field1 same 1 (by decide) (by decide)
  have at2 : s.port 2 ∉ C.kempeComponentSet c0 c3 F :=
    inactive s.port C c0 c3 F field1 same 2 (by decide) (by decide)
  have at3 : s.port 4 ∉ C.kempeComponentSet c0 c3 F :=
    inactive s.port C c0 c3 F field1 same 4 (by decide) (by decide)
  have at4 : s.port 6 ∉ C.kempeComponentSet c0 c3 F :=
    inactive s.port C c0 c3 F field1 same 6 (by decide) (by decide)
  let K8 := (C.bicoloredSubgraph c1 c2).connectedComponentMk
    ⟨s.port 4,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,same]; decide⟩
  have root9 : s.port 4 ∈ C.kempeComponentSet c1 c2 K8 :=
    C.mem_kempeComponentSet_self _
  have at12 : s.port 0 ∉ C.kempeComponentSet c1 c2 K8 :=
    inactive s.port C c1 c2 K8 field1 same 0 (by decide) (by decide)
  have at13 : s.port 1 ∉ C.kempeComponentSet c1 c2 K8 :=
    crossing s cyclic connected planar C c0 c3 c1 c2 (by decide +kernel)
      F K8 3 5 4 1 (by decide)
      hitF rootF root9
  have at14 : s.port 2 ∉ C.kempeComponentSet c1 c2 K8 := by
    intro hit
    exact at13 (C.mem_kempeComponentSet_of_adj hit (edges 1).symm
      (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,same]; decide))
  have at15 : s.port 3 ∉ C.kempeComponentSet c1 c2 K8 :=
    inactive s.port C c1 c2 K8 field1 same 3 (by decide) (by decide)
  have at16 : s.port 5 ∉ C.kempeComponentSet c1 c2 K8 :=
    inactive s.port C c1 c2 K8 field1 same 5 (by decide) (by decide)
  have at17 : s.port 6 ∉ C.kempeComponentSet c1 c2 K8 :=
    crossing s cyclic connected planar C c0 c3 c1 c2 (by decide +kernel)
      F K8 3 5 4 6 (by decide)
      hitF rootF root9
  have at18 : s.port 7 ∉ C.kempeComponentSet c1 c2 K8 :=
    inactive s.port C c1 c2 K8 field1 same 7 (by decide) (by decide)
  have trace23 : ∀ i : Fin 8, s.port i ∈ C.kempeComponentSet c1 c2 K8 ↔
      i ∈ ([4] : List (Fin 8)) := by
    intro i
    fin_cases i
    · simpa using at12
    · simpa using at13
    · simpa using at14
    · simpa using at15
    · simpa using root9
    · simpa using at16
    · simpa using at17
    · simpa using at18
  let C24 := C.swapOnKempeComponent c1 c2 K8
  have values25 : ∀ i, C24 (s.port i) = field2 i :=
    switch_field s.port C c1 c2 K8 field1 field2
      [4] same trace23 (by decide +kernel)
  let K26 := (C24.bicoloredSubgraph c0 c2).connectedComponentMk
    ⟨s.port 7,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values25]; decide⟩
  have root27 : s.port 7 ∈ C24.kempeComponentSet c0 c2 K26 :=
    C24.mem_kempeComponentSet_self _
  have at28 : s.port 0 ∉ C24.kempeComponentSet c0 c2 K26 :=
    inactive s.port C24 c0 c2 K26 field2 values25 0 (by decide) (by decide)
  have at29 : s.port 1 ∉ C24.kempeComponentSet c0 c2 K26 :=
    inactive s.port C24 c0 c2 K26 field2 values25 1 (by decide) (by decide)
  have at33 : s.port 5 ∉ C24.kempeComponentSet c0 c2 K26 :=
    inactive s.port C24 c0 c2 K26 field2 values25 5 (by decide) (by decide)
  have at34 : s.port 6 ∉ C24.kempeComponentSet c0 c2 K26 :=
    inactive s.port C24 c0 c2 K26 field2 values25 6 (by decide) (by decide)
  by_cases hit38 : s.port 2 ∈ C24.kempeComponentSet c0 c2 K26
  · have at39 : s.port 3 ∈ C24.kempeComponentSet c0 c2 K26 :=
      C24.mem_kempeComponentSet_of_adj hit38 (edges 2)
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values25]; decide)
    have at40 : s.port 4 ∈ C24.kempeComponentSet c0 c2 K26 :=
      C24.mem_kempeComponentSet_of_adj at39 (edges 3)
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values25]; decide)
    let K41 := (C24.bicoloredSubgraph c1 c3).connectedComponentMk
      ⟨s.port 0,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values25]; decide⟩
    have root42 : s.port 0 ∈ C24.kempeComponentSet c1 c3 K41 :=
      C24.mem_kempeComponentSet_self _
    have at43 : s.port 1 ∈ C24.kempeComponentSet c1 c3 K41 :=
      C24.mem_kempeComponentSet_of_adj root42 (edges 0)
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values25]; decide)
    have at44 : s.port 2 ∉ C24.kempeComponentSet c1 c3 K41 :=
      inactive s.port C24 c1 c3 K41 field2 values25 2 (by decide) (by decide)
    have at45 : s.port 3 ∉ C24.kempeComponentSet c1 c3 K41 :=
      inactive s.port C24 c1 c3 K41 field2 values25 3 (by decide) (by decide)
    have at46 : s.port 4 ∉ C24.kempeComponentSet c1 c3 K41 :=
      inactive s.port C24 c1 c3 K41 field2 values25 4 (by decide) (by decide)
    have at47 : s.port 5 ∉ C24.kempeComponentSet c1 c3 K41 :=
      crossing s cyclic connected planar C24 c0 c2 c1 c3 (by decide +kernel)
        K26 K41 2 7 0 5 (by decide)
        hit38 root27 root42
    have at48 : s.port 6 ∉ C24.kempeComponentSet c1 c3 K41 := by
      intro hit
      exact at47 (C24.mem_kempeComponentSet_of_adj hit (edges 5).symm
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values25]; decide))
    have at49 : s.port 7 ∉ C24.kempeComponentSet c1 c3 K41 :=
      inactive s.port C24 c1 c3 K41 field2 values25 7 (by decide) (by decide)
    have trace50 : ∀ i : Fin 8, s.port i ∈ C24.kempeComponentSet c1 c3 K41 ↔
        i ∈ ([0,1] : List (Fin 8)) := by
      intro i
      fin_cases i
      · simpa using root42
      · simpa using at43
      · simpa using at44
      · simpa using at45
      · simpa using at46
      · simpa using at47
      · simpa using at48
      · simpa using at49
    let C51 := C24.swapOnKempeComponent c1 c3 K41
    have values52 : ∀ i, C51 (s.port i) = field3 i :=
      switch_field s.port C24 c1 c3 K41 field2 field3
        [0,1] values25 trace50 (by decide +kernel)
    have path54 : FanDominoRepair.PathColours c0 (field3 2) (field3 0)
        (fun i : Fin 2 => field3 (frees i)) ![c3,c2] ![c1,c3] := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals decide +kernel
    let F53 := PairedFanReconstruction.fill_general H
      (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
      C51 c0 ![c3,c2] ![c1,c3]
      (by rw [values52]; decide) (by rw [values52]; decide) (by rw [values52]; decide)
      (by intro i; fin_cases i <;> rw [Function.comp_apply,values52] <;> decide)
      (by intro i; fin_cases i <;> rw [Function.comp_apply,values52] <;> decide)
      (by simpa only [Function.comp_apply,values52] using path54)
    exact ⟨C51,(.cons (.switch C c1 c2 K8)
      (.cons (.switch C24 c1 c3 K41)
      (.refl C51))),by change (2 : ℕ) ≤ 3; decide,
      F53,fun _ => rfl⟩
  · have at55 : s.port 3 ∉ C24.kempeComponentSet c0 c2 K26 := by
      intro hit
      exact hit38 (C24.mem_kempeComponentSet_of_adj hit (edges 2).symm
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values25]; decide))
    have at56 : s.port 4 ∉ C24.kempeComponentSet c0 c2 K26 := by
      intro hit
      exact at55 (C24.mem_kempeComponentSet_of_adj hit (edges 3).symm
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values25]; decide))
    have trace57 : ∀ i : Fin 8, s.port i ∈ C24.kempeComponentSet c0 c2 K26 ↔
        i ∈ ([7] : List (Fin 8)) := by
      intro i
      fin_cases i
      · simpa using at28
      · simpa using at29
      · simpa using hit38
      · simpa using at55
      · simpa using at56
      · simpa using at33
      · simpa using at34
      · simpa using root27
    let C58 := C24.swapOnKempeComponent c0 c2 K26
    have values59 : ∀ i, C58 (s.port i) = field4 i :=
      switch_field s.port C24 c0 c2 K26 field2 field4
        [7] values25 trace57 (by decide +kernel)
    let K60 := (C58.bicoloredSubgraph c2 c3).connectedComponentMk
      ⟨s.port 7,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values59]; decide⟩
    have root61 : s.port 7 ∈ C58.kempeComponentSet c2 c3 K60 :=
      C58.mem_kempeComponentSet_self _
    have at62 : s.port 0 ∈ C58.kempeComponentSet c2 c3 K60 :=
      C58.mem_kempeComponentSet_of_adj root61 (edges 7)
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values59]; decide)
    have at63 : s.port 1 ∉ C58.kempeComponentSet c2 c3 K60 :=
      inactive s.port C58 c2 c3 K60 field4 values59 1 (by decide) (by decide)
    have at65 : s.port 3 ∉ C58.kempeComponentSet c2 c3 K60 :=
      inactive s.port C58 c2 c3 K60 field4 values59 3 (by decide) (by decide)
    have at68 : s.port 6 ∉ C58.kempeComponentSet c2 c3 K60 :=
      inactive s.port C58 c2 c3 K60 field4 values59 6 (by decide) (by decide)
    by_cases hit72 : s.port 2 ∈ C58.kempeComponentSet c2 c3 K60
    · let K75 := (C58.bicoloredSubgraph c0 c1).connectedComponentMk
        ⟨s.port 1,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values59]; decide⟩
      have root76 : s.port 1 ∈ C58.kempeComponentSet c0 c1 K75 :=
        C58.mem_kempeComponentSet_self _
      have at79 : s.port 0 ∉ C58.kempeComponentSet c0 c1 K75 :=
        inactive s.port C58 c0 c1 K75 field4 values59 0 (by decide) (by decide)
      have at80 : s.port 2 ∉ C58.kempeComponentSet c0 c1 K75 :=
        inactive s.port C58 c0 c1 K75 field4 values59 2 (by decide) (by decide)
      have at81 : s.port 3 ∉ C58.kempeComponentSet c0 c1 K75 :=
        crossing s cyclic connected planar C58 c2 c3 c0 c1 (by decide +kernel)
          K60 K75 0 2 1 3 (by decide)
          at62 hit72 root76
      have at82 : s.port 4 ∉ C58.kempeComponentSet c0 c1 K75 :=
        inactive s.port C58 c0 c1 K75 field4 values59 4 (by decide) (by decide)
      have at83 : s.port 5 ∉ C58.kempeComponentSet c0 c1 K75 :=
        inactive s.port C58 c0 c1 K75 field4 values59 5 (by decide) (by decide)
      have at84 : s.port 6 ∉ C58.kempeComponentSet c0 c1 K75 :=
        crossing s cyclic connected planar C58 c2 c3 c0 c1 (by decide +kernel)
          K60 K75 0 2 1 6 (by decide)
          at62 hit72 root76
      have at85 : s.port 7 ∉ C58.kempeComponentSet c0 c1 K75 :=
        inactive s.port C58 c0 c1 K75 field4 values59 7 (by decide) (by decide)
      have trace90 : ∀ i : Fin 8, s.port i ∈ C58.kempeComponentSet c0 c1 K75 ↔
          i ∈ ([1] : List (Fin 8)) := by
        intro i
        fin_cases i
        · simpa using at79
        · simpa using root76
        · simpa using at80
        · simpa using at81
        · simpa using at82
        · simpa using at83
        · simpa using at84
        · simpa using at85
      let C91 := C58.swapOnKempeComponent c0 c1 K75
      have values92 : ∀ i, C91 (s.port i) = field5 i :=
        switch_field s.port C58 c0 c1 K75 field4 field5
          [1] values59 trace90 (by decide +kernel)
      have path94 : FanDominoRepair.PathColours c1 (field5 2) (field5 0)
          (fun i : Fin 2 => field5 (frees i)) ![c3,c2] ![c0,c0] := by
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals decide +kernel
      let F93 := PairedFanReconstruction.fill_general H
        (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
        C91 c1 ![c3,c2] ![c0,c0]
        (by rw [values92]; decide) (by rw [values92]; decide) (by rw [values92]; decide)
        (by intro i; fin_cases i <;> rw [Function.comp_apply,values92] <;> decide)
        (by intro i; fin_cases i <;> rw [Function.comp_apply,values92] <;> decide)
        (by simpa only [Function.comp_apply,values92] using path94)
      exact ⟨C91,(.cons (.switch C c1 c2 K8)
        (.cons (.switch C24 c0 c2 K26)
        (.cons (.switch C58 c0 c1 K75)
        (.refl C91)))),by change (3 : ℕ) ≤ 3; decide,
        F93,fun _ => rfl⟩
    · by_cases hit97 : s.port 5 ∈ C58.kempeComponentSet c2 c3 K60
      · have at98 : s.port 4 ∈ C58.kempeComponentSet c2 c3 K60 :=
          C58.mem_kempeComponentSet_of_adj hit97 (edges 4).symm
            (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values59]; decide)
        let K99 := (C58.bicoloredSubgraph c0 c1).connectedComponentMk
          ⟨s.port 6,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values59]; decide⟩
        have root100 : s.port 6 ∈ C58.kempeComponentSet c0 c1 K99 :=
          C58.mem_kempeComponentSet_self _
        have at101 : s.port 0 ∉ C58.kempeComponentSet c0 c1 K99 :=
          inactive s.port C58 c0 c1 K99 field4 values59 0 (by decide) (by decide)
        have at102 : s.port 1 ∉ C58.kempeComponentSet c0 c1 K99 :=
          crossing s cyclic connected planar C58 c2 c3 c0 c1 (by decide +kernel)
            K60 K99 0 4 6 1 (by decide)
            at62 at98 root100
        have at103 : s.port 2 ∉ C58.kempeComponentSet c0 c1 K99 :=
          inactive s.port C58 c0 c1 K99 field4 values59 2 (by decide) (by decide)
        have at104 : s.port 3 ∉ C58.kempeComponentSet c0 c1 K99 :=
          crossing s cyclic connected planar C58 c2 c3 c0 c1 (by decide +kernel)
            K60 K99 0 4 6 3 (by decide)
            at62 at98 root100
        have at105 : s.port 4 ∉ C58.kempeComponentSet c0 c1 K99 :=
          inactive s.port C58 c0 c1 K99 field4 values59 4 (by decide) (by decide)
        have at106 : s.port 5 ∉ C58.kempeComponentSet c0 c1 K99 :=
          inactive s.port C58 c0 c1 K99 field4 values59 5 (by decide) (by decide)
        have at107 : s.port 7 ∉ C58.kempeComponentSet c0 c1 K99 :=
          inactive s.port C58 c0 c1 K99 field4 values59 7 (by decide) (by decide)
        have trace108 : ∀ i : Fin 8, s.port i ∈ C58.kempeComponentSet c0 c1 K99 ↔
            i ∈ ([6] : List (Fin 8)) := by
          intro i
          fin_cases i
          · simpa using at101
          · simpa using at102
          · simpa using at103
          · simpa using at104
          · simpa using at105
          · simpa using at106
          · simpa using root100
          · simpa using at107
        let C109 := C58.swapOnKempeComponent c0 c1 K99
        have values110 : ∀ i, C109 (s.port i) = field6 i :=
          switch_field s.port C58 c0 c1 K99 field4 field6
            [6] values59 trace108 (by decide +kernel)
        have path112 : FanDominoRepair.PathColours c0 (field6 2) (field6 0)
            (fun i : Fin 2 => field6 (frees i)) ![c3,c2] ![c1,c1] := by
          refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
          all_goals decide +kernel
        let F111 := PairedFanReconstruction.fill_general H
          (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
          C109 c0 ![c3,c2] ![c1,c1]
          (by rw [values110]; decide) (by rw [values110]; decide) (by rw [values110]; decide)
          (by intro i; fin_cases i <;> rw [Function.comp_apply,values110] <;> decide)
          (by intro i; fin_cases i <;> rw [Function.comp_apply,values110] <;> decide)
          (by simpa only [Function.comp_apply,values110] using path112)
        exact ⟨C109,(.cons (.switch C c1 c2 K8)
          (.cons (.switch C24 c0 c2 K26)
          (.cons (.switch C58 c0 c1 K99)
          (.refl C109)))),by change (3 : ℕ) ≤ 3; decide,
          F111,fun _ => rfl⟩
      · have at113 : s.port 4 ∉ C58.kempeComponentSet c2 c3 K60 := by
          intro hit
          exact hit97 (C58.mem_kempeComponentSet_of_adj hit (edges 4).symm.symm
            (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values59]; decide))
        have trace114 : ∀ i : Fin 8, s.port i ∈ C58.kempeComponentSet c2 c3 K60 ↔
            i ∈ ([0,7] : List (Fin 8)) := by
          intro i
          fin_cases i
          · simpa using at62
          · simpa using at63
          · simpa using hit72
          · simpa using at65
          · simpa using at113
          · simpa using hit97
          · simpa using at68
          · simpa using root61
        let C115 := C58.swapOnKempeComponent c2 c3 K60
        have values116 : ∀ i, C115 (s.port i) = field7 i :=
          switch_field s.port C58 c2 c3 K60 field4 field7
            [0,7] values59 trace114 (by decide +kernel)
        have path118 : FanDominoRepair.PathColours c3 (field7 2) (field7 0)
            (fun i : Fin 2 => field7 (frees i)) ![c1,c2] ![c0,c0] := by
          refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
          all_goals decide +kernel
        let F117 := PairedFanReconstruction.fill_general H
          (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
          C115 c3 ![c1,c2] ![c0,c0]
          (by rw [values116]; decide) (by rw [values116]; decide) (by rw [values116]; decide)
          (by intro i; fin_cases i <;> rw [Function.comp_apply,values116] <;> decide)
          (by intro i; fin_cases i <;> rw [Function.comp_apply,values116] <;> decide)
          (by simpa only [Function.comp_apply,values116] using path118)
        exact ⟨C115,(.cons (.switch C c1 c2 K8)
          (.cons (.switch C24 c0 c2 K26)
          (.cons (.switch C58 c2 c3 K60)
          (.refl C115)))),by change (3 : ℕ) ≤ 3; decide,
          F117,fun _ => rfl⟩

private theorem right_branch (s : FacialComponentBoundary.Collar H data 8)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (edges : ∀ i : Fin 8, H.Adj (s.port i) (s.port (i+1)))
    (C : H.Coloring Color) (same : ∀ i, C (s.port i) = field1 i)
    (F : (C.bicoloredSubgraph c0 c3).ConnectedComponent)
    (rootF : s.port 5 ∈ C.kempeComponentSet c0 c3 F)
    (hitF : s.port 7 ∈ C.kempeComponentSet c0 c3 F):
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 4 ∧ Complete s.port D := by
  classical
  have at119 : s.port 0 ∈ C.kempeComponentSet c0 c3 F :=
    C.mem_kempeComponentSet_of_adj hitF (edges 7)
      (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,same]; decide)
  have at120 : s.port 1 ∉ C.kempeComponentSet c0 c3 F :=
    inactive s.port C c0 c3 F field1 same 1 (by decide) (by decide)
  have at121 : s.port 2 ∉ C.kempeComponentSet c0 c3 F :=
    inactive s.port C c0 c3 F field1 same 2 (by decide) (by decide)
  have at123 : s.port 4 ∉ C.kempeComponentSet c0 c3 F :=
    inactive s.port C c0 c3 F field1 same 4 (by decide) (by decide)
  have at124 : s.port 6 ∉ C.kempeComponentSet c0 c3 F :=
    inactive s.port C c0 c3 F field1 same 6 (by decide) (by decide)
  let K126 := (C.bicoloredSubgraph c1 c2).connectedComponentMk
    ⟨s.port 6,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,same]; decide⟩
  have root127 : s.port 6 ∈ C.kempeComponentSet c1 c2 K126 :=
    C.mem_kempeComponentSet_self _
  have at129 : s.port 0 ∉ C.kempeComponentSet c1 c2 K126 :=
    inactive s.port C c1 c2 K126 field1 same 0 (by decide) (by decide)
  have at130 : s.port 1 ∉ C.kempeComponentSet c1 c2 K126 :=
    crossing s cyclic connected planar C c0 c3 c1 c2 (by decide +kernel)
      F K126 0 5 6 1 (by decide)
      at119 rootF root127
  have at131 : s.port 2 ∉ C.kempeComponentSet c1 c2 K126 := by
    intro hit
    exact at130 (C.mem_kempeComponentSet_of_adj hit (edges 1).symm
      (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,same]; decide))
  have at132 : s.port 3 ∉ C.kempeComponentSet c1 c2 K126 :=
    inactive s.port C c1 c2 K126 field1 same 3 (by decide) (by decide)
  have at133 : s.port 4 ∉ C.kempeComponentSet c1 c2 K126 :=
    crossing s cyclic connected planar C c0 c3 c1 c2 (by decide +kernel)
      F K126 0 5 6 4 (by decide)
      at119 rootF root127
  have at134 : s.port 5 ∉ C.kempeComponentSet c1 c2 K126 :=
    inactive s.port C c1 c2 K126 field1 same 5 (by decide) (by decide)
  have at135 : s.port 7 ∉ C.kempeComponentSet c1 c2 K126 :=
    inactive s.port C c1 c2 K126 field1 same 7 (by decide) (by decide)
  have trace138 : ∀ i : Fin 8, s.port i ∈ C.kempeComponentSet c1 c2 K126 ↔
      i ∈ ([6] : List (Fin 8)) := by
    intro i
    fin_cases i
    · simpa using at129
    · simpa using at130
    · simpa using at131
    · simpa using at132
    · simpa using at133
    · simpa using at134
    · simpa using root127
    · simpa using at135
  let C139 := C.swapOnKempeComponent c1 c2 K126
  have values140 : ∀ i, C139 (s.port i) = field8 i :=
    switch_field s.port C c1 c2 K126 field1 field8
      [6] same trace138 (by decide +kernel)
  let K141 := (C139.bicoloredSubgraph c0 c2).connectedComponentMk
    ⟨s.port 7,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values140]; decide⟩
  have root142 : s.port 7 ∈ C139.kempeComponentSet c0 c2 K141 :=
    C139.mem_kempeComponentSet_self _
  have at143 : s.port 0 ∉ C139.kempeComponentSet c0 c2 K141 :=
    inactive s.port C139 c0 c2 K141 field8 values140 0 (by decide) (by decide)
  have at144 : s.port 1 ∉ C139.kempeComponentSet c0 c2 K141 :=
    inactive s.port C139 c0 c2 K141 field8 values140 1 (by decide) (by decide)
  have at147 : s.port 4 ∉ C139.kempeComponentSet c0 c2 K141 :=
    inactive s.port C139 c0 c2 K141 field8 values140 4 (by decide) (by decide)
  have at148 : s.port 5 ∉ C139.kempeComponentSet c0 c2 K141 :=
    inactive s.port C139 c0 c2 K141 field8 values140 5 (by decide) (by decide)
  have at149 : s.port 6 ∈ C139.kempeComponentSet c0 c2 K141 :=
    C139.mem_kempeComponentSet_of_adj root142 (edges 6).symm
      (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values140]; decide)
  by_cases hit152 : s.port 2 ∈ C139.kempeComponentSet c0 c2 K141
  · have at153 : s.port 3 ∈ C139.kempeComponentSet c0 c2 K141 :=
      C139.mem_kempeComponentSet_of_adj hit152 (edges 2)
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values140]; decide)
    let K154 := (C139.bicoloredSubgraph c1 c3).connectedComponentMk
      ⟨s.port 0,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values140]; decide⟩
    have root155 : s.port 0 ∈ C139.kempeComponentSet c1 c3 K154 :=
      C139.mem_kempeComponentSet_self _
    have at156 : s.port 1 ∈ C139.kempeComponentSet c1 c3 K154 :=
      C139.mem_kempeComponentSet_of_adj root155 (edges 0)
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values140]; decide)
    have at157 : s.port 2 ∉ C139.kempeComponentSet c1 c3 K154 :=
      inactive s.port C139 c1 c3 K154 field8 values140 2 (by decide) (by decide)
    have at158 : s.port 3 ∉ C139.kempeComponentSet c1 c3 K154 :=
      inactive s.port C139 c1 c3 K154 field8 values140 3 (by decide) (by decide)
    have at159 : s.port 4 ∉ C139.kempeComponentSet c1 c3 K154 :=
      crossing s cyclic connected planar C139 c0 c2 c1 c3 (by decide +kernel)
        K141 K154 2 6 0 4 (by decide)
        hit152 at149 root155
    have at160 : s.port 5 ∉ C139.kempeComponentSet c1 c3 K154 := by
      intro hit
      exact at159 (C139.mem_kempeComponentSet_of_adj hit (edges 4).symm
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values140]; decide))
    have at161 : s.port 6 ∉ C139.kempeComponentSet c1 c3 K154 :=
      inactive s.port C139 c1 c3 K154 field8 values140 6 (by decide) (by decide)
    have at162 : s.port 7 ∉ C139.kempeComponentSet c1 c3 K154 :=
      inactive s.port C139 c1 c3 K154 field8 values140 7 (by decide) (by decide)
    have trace163 : ∀ i : Fin 8, s.port i ∈ C139.kempeComponentSet c1 c3 K154 ↔
        i ∈ ([0,1] : List (Fin 8)) := by
      intro i
      fin_cases i
      · simpa using root155
      · simpa using at156
      · simpa using at157
      · simpa using at158
      · simpa using at159
      · simpa using at160
      · simpa using at161
      · simpa using at162
    let C164 := C139.swapOnKempeComponent c1 c3 K154
    have values165 : ∀ i, C164 (s.port i) = field9 i :=
      switch_field s.port C139 c1 c3 K154 field8 field9
        [0,1] values140 trace163 (by decide +kernel)
    have path167 : FanDominoRepair.PathColours c0 (field9 2) (field9 0)
        (fun i : Fin 2 => field9 (frees i)) ![c3,c1] ![c2,c3] := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals decide +kernel
    let F166 := PairedFanReconstruction.fill_general H
      (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
      C164 c0 ![c3,c1] ![c2,c3]
      (by rw [values165]; decide) (by rw [values165]; decide) (by rw [values165]; decide)
      (by intro i; fin_cases i <;> rw [Function.comp_apply,values165] <;> decide)
      (by intro i; fin_cases i <;> rw [Function.comp_apply,values165] <;> decide)
      (by simpa only [Function.comp_apply,values165] using path167)
    exact ⟨C164,(.cons (.switch C c1 c2 K126)
      (.cons (.switch C139 c1 c3 K154)
      (.refl C164))),by change (2 : ℕ) ≤ 4; decide,
      F166,fun _ => rfl⟩
  · have at168 : s.port 3 ∉ C139.kempeComponentSet c0 c2 K141 := by
      intro hit
      exact hit152 (C139.mem_kempeComponentSet_of_adj hit (edges 2).symm
        (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values140]; decide))
    have trace169 : ∀ i : Fin 8, s.port i ∈ C139.kempeComponentSet c0 c2 K141 ↔
        i ∈ ([6,7] : List (Fin 8)) := by
      intro i
      fin_cases i
      · simpa using at143
      · simpa using at144
      · simpa using hit152
      · simpa using at168
      · simpa using at147
      · simpa using at148
      · simpa using at149
      · simpa using root142
    let C170 := C139.swapOnKempeComponent c0 c2 K141
    have values171 : ∀ i, C170 (s.port i) = field10 i :=
      switch_field s.port C139 c0 c2 K141 field8 field10
        [6,7] values140 trace169 (by decide +kernel)
    let K172 := (C170.bicoloredSubgraph c0 c3).connectedComponentMk
      ⟨s.port 0,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values171]; decide⟩
    have root173 : s.port 0 ∈ C170.kempeComponentSet c0 c3 K172 :=
      C170.mem_kempeComponentSet_self _
    have at174 : s.port 1 ∉ C170.kempeComponentSet c0 c3 K172 :=
      inactive s.port C170 c0 c3 K172 field10 values171 1 (by decide) (by decide)
    have at175 : s.port 2 ∉ C170.kempeComponentSet c0 c3 K172 :=
      inactive s.port C170 c0 c3 K172 field10 values171 2 (by decide) (by decide)
    have at177 : s.port 4 ∉ C170.kempeComponentSet c0 c3 K172 :=
      inactive s.port C170 c0 c3 K172 field10 values171 4 (by decide) (by decide)
    have at180 : s.port 7 ∉ C170.kempeComponentSet c0 c3 K172 :=
      inactive s.port C170 c0 c3 K172 field10 values171 7 (by decide) (by decide)
    by_cases hit184 : s.port 6 ∈ C170.kempeComponentSet c0 c3 K172
    · have at186 : s.port 5 ∈ C170.kempeComponentSet c0 c3 K172 :=
        C170.mem_kempeComponentSet_of_adj hit184 (edges 5).symm
          (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values171]; decide)
      let K188 := (C170.bicoloredSubgraph c1 c2).connectedComponentMk
        ⟨s.port 7,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values171]; decide⟩
      have root189 : s.port 7 ∈ C170.kempeComponentSet c1 c2 K188 :=
        C170.mem_kempeComponentSet_self _
      have at191 : s.port 0 ∉ C170.kempeComponentSet c1 c2 K188 :=
        inactive s.port C170 c1 c2 K188 field10 values171 0 (by decide) (by decide)
      have at192 : s.port 1 ∉ C170.kempeComponentSet c1 c2 K188 :=
        crossing s cyclic connected planar C170 c0 c3 c1 c2 (by decide +kernel)
          K172 K188 0 5 7 1 (by decide)
          root173 at186 root189
      have at193 : s.port 2 ∉ C170.kempeComponentSet c1 c2 K188 := by
        intro hit
        exact at192 (C170.mem_kempeComponentSet_of_adj hit (edges 1).symm
          (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values171]; decide))
      have at194 : s.port 3 ∉ C170.kempeComponentSet c1 c2 K188 :=
        inactive s.port C170 c1 c2 K188 field10 values171 3 (by decide) (by decide)
      have at195 : s.port 4 ∉ C170.kempeComponentSet c1 c2 K188 :=
        crossing s cyclic connected planar C170 c0 c3 c1 c2 (by decide +kernel)
          K172 K188 0 5 7 4 (by decide)
          root173 at186 root189
      have at196 : s.port 5 ∉ C170.kempeComponentSet c1 c2 K188 :=
        inactive s.port C170 c1 c2 K188 field10 values171 5 (by decide) (by decide)
      have at197 : s.port 6 ∉ C170.kempeComponentSet c1 c2 K188 :=
        inactive s.port C170 c1 c2 K188 field10 values171 6 (by decide) (by decide)
      have trace200 : ∀ i : Fin 8, s.port i ∈ C170.kempeComponentSet c1 c2 K188 ↔
          i ∈ ([7] : List (Fin 8)) := by
        intro i
        fin_cases i
        · simpa using at191
        · simpa using at192
        · simpa using at193
        · simpa using at194
        · simpa using at195
        · simpa using at196
        · simpa using at197
        · simpa using root189
      let C201 := C170.swapOnKempeComponent c1 c2 K188
      have values202 : ∀ i, C201 (s.port i) = field11 i :=
        switch_field s.port C170 c1 c2 K188 field10 field11
          [7] values171 trace200 (by decide +kernel)
      have path204 : FanDominoRepair.PathColours c0 (field11 2) (field11 0)
          (fun i : Fin 2 => field11 (frees i)) ![c3,c1] ![c2,c2] := by
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals decide +kernel
      let F203 := PairedFanReconstruction.fill_general H
        (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
        C201 c0 ![c3,c1] ![c2,c2]
        (by rw [values202]; decide) (by rw [values202]; decide) (by rw [values202]; decide)
        (by intro i; fin_cases i <;> rw [Function.comp_apply,values202] <;> decide)
        (by intro i; fin_cases i <;> rw [Function.comp_apply,values202] <;> decide)
        (by simpa only [Function.comp_apply,values202] using path204)
      exact ⟨C201,(.cons (.switch C c1 c2 K126)
        (.cons (.switch C139 c0 c2 K141)
        (.cons (.switch C170 c1 c2 K188)
        (.refl C201)))),by change (3 : ℕ) ≤ 4; decide,
        F203,fun _ => rfl⟩
    · have at206 : s.port 5 ∉ C170.kempeComponentSet c0 c3 K172 := by
        intro hit
        exact hit184 (C170.mem_kempeComponentSet_of_adj hit (edges 5).symm.symm
          (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values171]; decide))
      by_cases hit208 : s.port 3 ∈ C170.kempeComponentSet c0 c3 K172
      · let K209 := (C170.bicoloredSubgraph c0 c3).connectedComponentMk
          ⟨s.port 5,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values171]; decide⟩
        have root210 : s.port 5 ∈ C170.kempeComponentSet c0 c3 K209 :=
          C170.mem_kempeComponentSet_self _
        have at211 : s.port 0 ∉ C170.kempeComponentSet c0 c3 K209 :=
          excludes s.port C170 c0 c3 K172 K209
            root173 at206 root210
        have at212 : s.port 1 ∉ C170.kempeComponentSet c0 c3 K209 :=
          inactive s.port C170 c0 c3 K209 field10 values171 1 (by decide) (by decide)
        have at213 : s.port 2 ∉ C170.kempeComponentSet c0 c3 K209 :=
          inactive s.port C170 c0 c3 K209 field10 values171 2 (by decide) (by decide)
        have at214 : s.port 3 ∉ C170.kempeComponentSet c0 c3 K209 :=
          excludes s.port C170 c0 c3 K172 K209
            hit208 at206 root210
        have at215 : s.port 4 ∉ C170.kempeComponentSet c0 c3 K209 :=
          inactive s.port C170 c0 c3 K209 field10 values171 4 (by decide) (by decide)
        have at216 : s.port 6 ∈ C170.kempeComponentSet c0 c3 K209 :=
          C170.mem_kempeComponentSet_of_adj root210 (edges 5)
            (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values171]; decide)
        have at217 : s.port 7 ∉ C170.kempeComponentSet c0 c3 K209 :=
          inactive s.port C170 c0 c3 K209 field10 values171 7 (by decide) (by decide)
        let K218 := (C170.bicoloredSubgraph c1 c2).connectedComponentMk
          ⟨s.port 1,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values171]; decide⟩
        have root219 : s.port 1 ∈ C170.kempeComponentSet c1 c2 K218 :=
          C170.mem_kempeComponentSet_self _
        have at220 : s.port 0 ∉ C170.kempeComponentSet c1 c2 K218 :=
          inactive s.port C170 c1 c2 K218 field10 values171 0 (by decide) (by decide)
        have at221 : s.port 2 ∈ C170.kempeComponentSet c1 c2 K218 :=
          C170.mem_kempeComponentSet_of_adj root219 (edges 1)
            (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values171]; decide)
        have at222 : s.port 3 ∉ C170.kempeComponentSet c1 c2 K218 :=
          inactive s.port C170 c1 c2 K218 field10 values171 3 (by decide) (by decide)
        have at223 : s.port 4 ∉ C170.kempeComponentSet c1 c2 K218 :=
          crossing s cyclic connected planar C170 c0 c3 c1 c2 (by decide +kernel)
            K172 K218 0 3 1 4 (by decide)
            root173 hit208 root219
        have at224 : s.port 5 ∉ C170.kempeComponentSet c1 c2 K218 :=
          inactive s.port C170 c1 c2 K218 field10 values171 5 (by decide) (by decide)
        have at225 : s.port 6 ∉ C170.kempeComponentSet c1 c2 K218 :=
          inactive s.port C170 c1 c2 K218 field10 values171 6 (by decide) (by decide)
        have at226 : s.port 7 ∉ C170.kempeComponentSet c1 c2 K218 :=
          crossing s cyclic connected planar C170 c0 c3 c1 c2 (by decide +kernel)
            K172 K218 0 3 1 7 (by decide)
            root173 hit208 root219
        have trace227 : ∀ i : Fin 8, s.port i ∈ C170.kempeComponentSet c1 c2 K218 ↔
            i ∈ ([1,2] : List (Fin 8)) := by
          intro i
          fin_cases i
          · simpa using at220
          · simpa using root219
          · simpa using at221
          · simpa using at222
          · simpa using at223
          · simpa using at224
          · simpa using at225
          · simpa using at226
        let C228 := C170.swapOnKempeComponent c1 c2 K218
        have values229 : ∀ i, C228 (s.port i) = field12 i :=
          switch_field s.port C170 c1 c2 K218 field10 field12
            [1,2] values171 trace227 (by decide +kernel)
        let K230 := KempeComplementaryTransport.component C170 c1 c2 c0 c3
          (by decide +kernel) K218 K209
        have at231 : s.port 5 ∈ C228.kempeComponentSet c0 c3 K230 :=
          (KempeComplementaryTransport.membership C170 c1 c2 c0 c3
          (by decide +kernel) K218 K209 (s.port 5)).mpr root210
        have at232 : s.port 6 ∈ C228.kempeComponentSet c0 c3 K230 :=
          (KempeComplementaryTransport.membership C170 c1 c2 c0 c3
          (by decide +kernel) K218 K209 (s.port 6)).mpr at216
        have at233 : s.port 0 ∉ C228.kempeComponentSet c0 c3 K230 :=
          fun hit => at211 ((KempeComplementaryTransport.membership C170 c1 c2 c0 c3
          (by decide +kernel) K218 K209 (s.port 0)).mp hit)
        have at234 : s.port 1 ∉ C228.kempeComponentSet c0 c3 K230 :=
          fun hit => at212 ((KempeComplementaryTransport.membership C170 c1 c2 c0 c3
          (by decide +kernel) K218 K209 (s.port 1)).mp hit)
        have at235 : s.port 2 ∉ C228.kempeComponentSet c0 c3 K230 :=
          fun hit => at213 ((KempeComplementaryTransport.membership C170 c1 c2 c0 c3
          (by decide +kernel) K218 K209 (s.port 2)).mp hit)
        have at236 : s.port 3 ∉ C228.kempeComponentSet c0 c3 K230 :=
          fun hit => at214 ((KempeComplementaryTransport.membership C170 c1 c2 c0 c3
          (by decide +kernel) K218 K209 (s.port 3)).mp hit)
        have at237 : s.port 4 ∉ C228.kempeComponentSet c0 c3 K230 :=
          fun hit => at215 ((KempeComplementaryTransport.membership C170 c1 c2 c0 c3
          (by decide +kernel) K218 K209 (s.port 4)).mp hit)
        have at238 : s.port 7 ∉ C228.kempeComponentSet c0 c3 K230 :=
          fun hit => at217 ((KempeComplementaryTransport.membership C170 c1 c2 c0 c3
          (by decide +kernel) K218 K209 (s.port 7)).mp hit)
        have trace239 : ∀ i : Fin 8, s.port i ∈ C228.kempeComponentSet c0 c3 K230 ↔
            i ∈ ([5,6] : List (Fin 8)) := by
          intro i
          fin_cases i
          · simpa using at233
          · simpa using at234
          · simpa using at235
          · simpa using at236
          · simpa using at237
          · simpa using at231
          · simpa using at232
          · simpa using at238
        let C240 := C228.swapOnKempeComponent c0 c3 K230
        have values241 : ∀ i, C240 (s.port i) = field13 i :=
          switch_field s.port C228 c0 c3 K230 field12 field13
            [5,6] values229 trace239 (by decide +kernel)
        have path243 : FanDominoRepair.PathColours c0 (field13 2) (field13 0)
            (fun i : Fin 2 => field13 (frees i)) ![c2,c2] ![c3,c1] := by
          refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
          all_goals decide +kernel
        let F242 := PairedFanReconstruction.fill_general H
          (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
          C240 c0 ![c2,c2] ![c3,c1]
          (by rw [values241]; decide) (by rw [values241]; decide) (by rw [values241]; decide)
          (by intro i; fin_cases i <;> rw [Function.comp_apply,values241] <;> decide)
          (by intro i; fin_cases i <;> rw [Function.comp_apply,values241] <;> decide)
          (by simpa only [Function.comp_apply,values241] using path243)
        exact ⟨C240,(.cons (.switch C c1 c2 K126)
          (.cons (.switch C139 c0 c2 K141)
          (.cons (.switch C170 c1 c2 K218)
          (.cons (.switch C228 c0 c3 K230)
          (.refl C240))))),by change (4 : ℕ) ≤ 4; decide,
          F242,fun _ => rfl⟩
      · have trace244 : ∀ i : Fin 8, s.port i ∈ C170.kempeComponentSet c0 c3 K172 ↔
            i ∈ ([0] : List (Fin 8)) := by
          intro i
          fin_cases i
          · simpa using root173
          · simpa using at174
          · simpa using at175
          · simpa using hit208
          · simpa using at177
          · simpa using at206
          · simpa using hit184
          · simpa using at180
        let C245 := C170.swapOnKempeComponent c0 c3 K172
        have values246 : ∀ i, C245 (s.port i) = field14 i :=
          switch_field s.port C170 c0 c3 K172 field10 field14
            [0] values171 trace244 (by decide +kernel)
        let K247 := (C245.bicoloredSubgraph c0 c2).connectedComponentMk
          ⟨s.port 0,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values246]; decide⟩
        have root248 : s.port 0 ∈ C245.kempeComponentSet c0 c2 K247 :=
          C245.mem_kempeComponentSet_self _
        have at249 : s.port 1 ∉ C245.kempeComponentSet c0 c2 K247 :=
          inactive s.port C245 c0 c2 K247 field14 values246 1 (by decide) (by decide)
        have at252 : s.port 4 ∉ C245.kempeComponentSet c0 c2 K247 :=
          inactive s.port C245 c0 c2 K247 field14 values246 4 (by decide) (by decide)
        have at253 : s.port 5 ∉ C245.kempeComponentSet c0 c2 K247 :=
          inactive s.port C245 c0 c2 K247 field14 values246 5 (by decide) (by decide)
        have at255 : s.port 7 ∈ C245.kempeComponentSet c0 c2 K247 :=
          C245.mem_kempeComponentSet_of_adj root248 (edges 7).symm
            (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values246]; decide)
        have at258 : s.port 6 ∈ C245.kempeComponentSet c0 c2 K247 :=
          C245.mem_kempeComponentSet_of_adj at255 (edges 6).symm
            (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values246]; decide)
        by_cases hit261 : s.port 2 ∈ C245.kempeComponentSet c0 c2 K247
        · have at262 : s.port 3 ∈ C245.kempeComponentSet c0 c2 K247 :=
            C245.mem_kempeComponentSet_of_adj hit261 (edges 2)
              (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values246]; decide)
          let K263 := (C245.bicoloredSubgraph c1 c3).connectedComponentMk
            ⟨s.port 1,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values246]; decide⟩
          have root264 : s.port 1 ∈ C245.kempeComponentSet c1 c3 K263 :=
            C245.mem_kempeComponentSet_self _
          have at265 : s.port 0 ∉ C245.kempeComponentSet c1 c3 K263 :=
            inactive s.port C245 c1 c3 K263 field14 values246 0 (by decide) (by decide)
          have at266 : s.port 2 ∉ C245.kempeComponentSet c1 c3 K263 :=
            inactive s.port C245 c1 c3 K263 field14 values246 2 (by decide) (by decide)
          have at267 : s.port 3 ∉ C245.kempeComponentSet c1 c3 K263 :=
            inactive s.port C245 c1 c3 K263 field14 values246 3 (by decide) (by decide)
          have at268 : s.port 4 ∉ C245.kempeComponentSet c1 c3 K263 :=
            crossing s cyclic connected planar C245 c0 c2 c1 c3 (by decide +kernel)
              K247 K263 0 2 1 4 (by decide)
              root248 hit261 root264
          have at269 : s.port 5 ∉ C245.kempeComponentSet c1 c3 K263 := by
            intro hit
            exact at268 (C245.mem_kempeComponentSet_of_adj hit (edges 4).symm
              (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values246]; decide))
          have at270 : s.port 6 ∉ C245.kempeComponentSet c1 c3 K263 :=
            inactive s.port C245 c1 c3 K263 field14 values246 6 (by decide) (by decide)
          have at271 : s.port 7 ∉ C245.kempeComponentSet c1 c3 K263 :=
            inactive s.port C245 c1 c3 K263 field14 values246 7 (by decide) (by decide)
          have trace272 : ∀ i : Fin 8, s.port i ∈ C245.kempeComponentSet c1 c3 K263 ↔
              i ∈ ([1] : List (Fin 8)) := by
            intro i
            fin_cases i
            · simpa using at265
            · simpa using root264
            · simpa using at266
            · simpa using at267
            · simpa using at268
            · simpa using at269
            · simpa using at270
            · simpa using at271
          let C273 := C245.swapOnKempeComponent c1 c3 K263
          have values274 : ∀ i, C273 (s.port i) = field15 i :=
            switch_field s.port C245 c1 c3 K263 field14 field15
              [1] values246 trace272 (by decide +kernel)
          have path276 : FanDominoRepair.PathColours c1 (field15 2) (field15 0)
              (fun i : Fin 2 => field15 (frees i)) ![c3,c2] ![c0,c3] := by
            refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
            all_goals decide +kernel
          let F275 := PairedFanReconstruction.fill_general H
            (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
            C273 c1 ![c3,c2] ![c0,c3]
            (by rw [values274]; decide) (by rw [values274]; decide) (by rw [values274]; decide)
            (by intro i; fin_cases i <;> rw [Function.comp_apply,values274] <;> decide)
            (by intro i; fin_cases i <;> rw [Function.comp_apply,values274] <;> decide)
            (by simpa only [Function.comp_apply,values274] using path276)
          exact ⟨C273,(.cons (.switch C c1 c2 K126)
            (.cons (.switch C139 c0 c2 K141)
            (.cons (.switch C170 c0 c3 K172)
            (.cons (.switch C245 c1 c3 K263)
            (.refl C273))))),by change (4 : ℕ) ≤ 4; decide,
            F275,fun _ => rfl⟩
        · have at277 : s.port 3 ∉ C245.kempeComponentSet c0 c2 K247 := by
            intro hit
            exact hit261 (C245.mem_kempeComponentSet_of_adj hit (edges 2).symm
              (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values246]; decide))
          have trace278 : ∀ i : Fin 8, s.port i ∈ C245.kempeComponentSet c0 c2 K247 ↔
              i ∈ ([0,6,7] : List (Fin 8)) := by
            intro i
            fin_cases i
            · simpa using root248
            · simpa using at249
            · simpa using hit261
            · simpa using at277
            · simpa using at252
            · simpa using at253
            · simpa using at258
            · simpa using at255
          let C279 := C245.swapOnKempeComponent c0 c2 K247
          have values280 : ∀ i, C279 (s.port i) = field16 i :=
            switch_field s.port C245 c0 c2 K247 field14 field16
              [0,6,7] values246 trace278 (by decide +kernel)
          have path282 : FanDominoRepair.PathColours c0 (field16 2) (field16 0)
              (fun i : Fin 2 => field16 (frees i)) ![c3,c1] ![c2,c3] := by
            refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
            all_goals decide +kernel
          let F281 := PairedFanReconstruction.fill_general H
            (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
            C279 c0 ![c3,c1] ![c2,c3]
            (by rw [values280]; decide) (by rw [values280]; decide) (by rw [values280]; decide)
            (by intro i; fin_cases i <;> rw [Function.comp_apply,values280] <;> decide)
            (by intro i; fin_cases i <;> rw [Function.comp_apply,values280] <;> decide)
            (by simpa only [Function.comp_apply,values280] using path282)
          exact ⟨C279,(.cons (.switch C c1 c2 K126)
            (.cons (.switch C139 c0 c2 K141)
            (.cons (.switch C170 c0 c3 K172)
            (.cons (.switch C245 c0 c2 K247)
            (.refl C279))))),by change (4 : ℕ) ≤ 4; decide,
            F281,fun _ => rfl⟩

theorem repair (s : FacialComponentBoundary.Collar H data 8)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (edges : ∀ i : Fin 8, H.Adj (s.port i) (s.port (i+1)))
    (C : H.Coloring Color) (same : ∀ i, C (s.port i) = source i):
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 6 ∧ Complete s.port D := by
  classical
  let K283 := (C.bicoloredSubgraph c1 c2).connectedComponentMk
    ⟨s.port 4,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,same]; decide⟩
  have root284 : s.port 4 ∈ C.kempeComponentSet c1 c2 K283 :=
    C.mem_kempeComponentSet_self _
  have at288 : s.port 3 ∉ C.kempeComponentSet c1 c2 K283 :=
    inactive s.port C c1 c2 K283 source same 3 (by decide) (by decide)
  have at289 : s.port 5 ∉ C.kempeComponentSet c1 c2 K283 :=
    inactive s.port C c1 c2 K283 source same 5 (by decide) (by decide)
  have at291 : s.port 7 ∉ C.kempeComponentSet c1 c2 K283 :=
    inactive s.port C c1 c2 K283 source same 7 (by decide) (by decide)
  by_cases hit296 : s.port 6 ∈ C.kempeComponentSet c1 c2 K283
  · let K300 := (C.bicoloredSubgraph c0 c3).connectedComponentMk
      ⟨s.port 5,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,same]; decide⟩
    have root301 : s.port 5 ∈ C.kempeComponentSet c0 c3 K300 :=
      C.mem_kempeComponentSet_self _
    have at305 : s.port 0 ∉ C.kempeComponentSet c0 c3 K300 :=
      inactive s.port C c0 c3 K300 source same 0 (by decide) (by decide)
    have at306 : s.port 1 ∉ C.kempeComponentSet c0 c3 K300 :=
      inactive s.port C c0 c3 K300 source same 1 (by decide) (by decide)
    have at307 : s.port 2 ∉ C.kempeComponentSet c0 c3 K300 :=
      inactive s.port C c0 c3 K300 source same 2 (by decide) (by decide)
    have at308 : s.port 3 ∉ C.kempeComponentSet c0 c3 K300 :=
      crossing s cyclic connected planar C c1 c2 c0 c3 (by decide +kernel)
        K283 K300 4 6 5 3 (by decide)
        root284 hit296 root301
    have at309 : s.port 4 ∉ C.kempeComponentSet c0 c3 K300 :=
      inactive s.port C c0 c3 K300 source same 4 (by decide) (by decide)
    have at310 : s.port 6 ∉ C.kempeComponentSet c0 c3 K300 :=
      inactive s.port C c0 c3 K300 source same 6 (by decide) (by decide)
    have at311 : s.port 7 ∉ C.kempeComponentSet c0 c3 K300 :=
      crossing s cyclic connected planar C c1 c2 c0 c3 (by decide +kernel)
        K283 K300 4 6 5 7 (by decide)
        root284 hit296 root301
    have trace318 : ∀ i : Fin 8, s.port i ∈ C.kempeComponentSet c0 c3 K300 ↔
        i ∈ ([5] : List (Fin 8)) := by
      intro i
      fin_cases i
      · simpa using at305
      · simpa using at306
      · simpa using at307
      · simpa using at308
      · simpa using at309
      · simpa using root301
      · simpa using at310
      · simpa using at311
    let C319 := C.swapOnKempeComponent c0 c3 K300
    have values320 : ∀ i, C319 (s.port i) = field17 i :=
      switch_field s.port C c0 c3 K300 source field17
        [5] same trace318 (by decide +kernel)
    let K321 := (C319.bicoloredSubgraph c2 c3).connectedComponentMk
      ⟨s.port 0,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values320]; decide⟩
    have root322 : s.port 0 ∈ C319.kempeComponentSet c2 c3 K321 :=
      C319.mem_kempeComponentSet_self _
    have at323 : s.port 1 ∉ C319.kempeComponentSet c2 c3 K321 :=
      inactive s.port C319 c2 c3 K321 field17 values320 1 (by decide) (by decide)
    have at325 : s.port 3 ∉ C319.kempeComponentSet c2 c3 K321 :=
      inactive s.port C319 c2 c3 K321 field17 values320 3 (by decide) (by decide)
    have at326 : s.port 4 ∉ C319.kempeComponentSet c2 c3 K321 :=
      inactive s.port C319 c2 c3 K321 field17 values320 4 (by decide) (by decide)
    have at328 : s.port 6 ∉ C319.kempeComponentSet c2 c3 K321 :=
      inactive s.port C319 c2 c3 K321 field17 values320 6 (by decide) (by decide)
    have at329 : s.port 7 ∉ C319.kempeComponentSet c2 c3 K321 :=
      inactive s.port C319 c2 c3 K321 field17 values320 7 (by decide) (by decide)
    by_cases hit332 : s.port 2 ∈ C319.kempeComponentSet c2 c3 K321
    · let K334 := (C319.bicoloredSubgraph c0 c1).connectedComponentMk
        ⟨s.port 1,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values320]; decide⟩
      have root335 : s.port 1 ∈ C319.kempeComponentSet c0 c1 K334 :=
        C319.mem_kempeComponentSet_self _
      have at337 : s.port 0 ∉ C319.kempeComponentSet c0 c1 K334 :=
        inactive s.port C319 c0 c1 K334 field17 values320 0 (by decide) (by decide)
      have at338 : s.port 2 ∉ C319.kempeComponentSet c0 c1 K334 :=
        inactive s.port C319 c0 c1 K334 field17 values320 2 (by decide) (by decide)
      have at339 : s.port 3 ∉ C319.kempeComponentSet c0 c1 K334 :=
        crossing s cyclic connected planar C319 c2 c3 c0 c1 (by decide +kernel)
          K321 K334 0 2 1 3 (by decide)
          root322 hit332 root335
      have at340 : s.port 4 ∉ C319.kempeComponentSet c0 c1 K334 := by
        intro hit
        exact at339 (C319.mem_kempeComponentSet_of_adj hit (edges 3).symm
          (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values320]; decide))
      have at341 : s.port 5 ∉ C319.kempeComponentSet c0 c1 K334 :=
        inactive s.port C319 c0 c1 K334 field17 values320 5 (by decide) (by decide)
      have at342 : s.port 6 ∉ C319.kempeComponentSet c0 c1 K334 :=
        crossing s cyclic connected planar C319 c2 c3 c0 c1 (by decide +kernel)
          K321 K334 0 2 1 6 (by decide)
          root322 hit332 root335
      have at343 : s.port 7 ∉ C319.kempeComponentSet c0 c1 K334 := by
        intro hit
        exact at342 (C319.mem_kempeComponentSet_of_adj hit (edges 6).symm
          (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values320]; decide))
      have trace346 : ∀ i : Fin 8, s.port i ∈ C319.kempeComponentSet c0 c1 K334 ↔
          i ∈ ([1] : List (Fin 8)) := by
        intro i
        fin_cases i
        · simpa using at337
        · simpa using root335
        · simpa using at338
        · simpa using at339
        · simpa using at340
        · simpa using at341
        · simpa using at342
        · simpa using at343
      let C347 := C319.swapOnKempeComponent c0 c1 K334
      have values348 : ∀ i, C347 (s.port i) = field18 i :=
        switch_field s.port C319 c0 c1 K334 field17 field18
          [1] values320 trace346 (by decide +kernel)
      have path350 : FanDominoRepair.PathColours c1 (field18 2) (field18 0)
          (fun i : Fin 2 => field18 (frees i)) ![c3,c2] ![c0,c3] := by
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals decide +kernel
      let F349 := PairedFanReconstruction.fill_general H
        (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
        C347 c1 ![c3,c2] ![c0,c3]
        (by rw [values348]; decide) (by rw [values348]; decide) (by rw [values348]; decide)
        (by intro i; fin_cases i <;> rw [Function.comp_apply,values348] <;> decide)
        (by intro i; fin_cases i <;> rw [Function.comp_apply,values348] <;> decide)
        (by simpa only [Function.comp_apply,values348] using path350)
      exact ⟨C347,(.cons (.switch C c0 c3 K300)
        (.cons (.switch C319 c0 c1 K334)
        (.refl C347))),by change (2 : ℕ) ≤ 6; decide,
        F349,fun _ => rfl⟩
    · by_cases hit352 : s.port 5 ∈ C319.kempeComponentSet c2 c3 K321
      · let K353 := (C319.bicoloredSubgraph c0 c1).connectedComponentMk
          ⟨s.port 6,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values320]; decide⟩
        have root354 : s.port 6 ∈ C319.kempeComponentSet c0 c1 K353 :=
          C319.mem_kempeComponentSet_self _
        have at355 : s.port 0 ∉ C319.kempeComponentSet c0 c1 K353 :=
          inactive s.port C319 c0 c1 K353 field17 values320 0 (by decide) (by decide)
        have at356 : s.port 1 ∉ C319.kempeComponentSet c0 c1 K353 :=
          crossing s cyclic connected planar C319 c2 c3 c0 c1 (by decide +kernel)
            K321 K353 0 5 6 1 (by decide)
            root322 hit352 root354
        have at357 : s.port 2 ∉ C319.kempeComponentSet c0 c1 K353 :=
          inactive s.port C319 c0 c1 K353 field17 values320 2 (by decide) (by decide)
        have at358 : s.port 3 ∉ C319.kempeComponentSet c0 c1 K353 :=
          crossing s cyclic connected planar C319 c2 c3 c0 c1 (by decide +kernel)
            K321 K353 0 5 6 3 (by decide)
            root322 hit352 root354
        have at359 : s.port 4 ∉ C319.kempeComponentSet c0 c1 K353 := by
          intro hit
          exact at358 (C319.mem_kempeComponentSet_of_adj hit (edges 3).symm
            (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values320]; decide))
        have at360 : s.port 5 ∉ C319.kempeComponentSet c0 c1 K353 :=
          inactive s.port C319 c0 c1 K353 field17 values320 5 (by decide) (by decide)
        have at361 : s.port 7 ∈ C319.kempeComponentSet c0 c1 K353 :=
          C319.mem_kempeComponentSet_of_adj root354 (edges 6)
            (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values320]; decide)
        have trace362 : ∀ i : Fin 8, s.port i ∈ C319.kempeComponentSet c0 c1 K353 ↔
            i ∈ ([6,7] : List (Fin 8)) := by
          intro i
          fin_cases i
          · simpa using at355
          · simpa using at356
          · simpa using at357
          · simpa using at358
          · simpa using at359
          · simpa using at360
          · simpa using root354
          · simpa using at361
        let C363 := C319.swapOnKempeComponent c0 c1 K353
        have values364 : ∀ i, C363 (s.port i) = field19 i :=
          switch_field s.port C319 c0 c1 K353 field17 field19
            [6,7] values320 trace362 (by decide +kernel)
        have path366 : FanDominoRepair.PathColours c0 (field19 2) (field19 0)
            (fun i : Fin 2 => field19 (frees i)) ![c3,c1] ![c2,c3] := by
          refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
          all_goals decide +kernel
        let F365 := PairedFanReconstruction.fill_general H
          (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
          C363 c0 ![c3,c1] ![c2,c3]
          (by rw [values364]; decide) (by rw [values364]; decide) (by rw [values364]; decide)
          (by intro i; fin_cases i <;> rw [Function.comp_apply,values364] <;> decide)
          (by intro i; fin_cases i <;> rw [Function.comp_apply,values364] <;> decide)
          (by simpa only [Function.comp_apply,values364] using path366)
        exact ⟨C363,(.cons (.switch C c0 c3 K300)
          (.cons (.switch C319 c0 c1 K353)
          (.refl C363))),by change (2 : ℕ) ≤ 6; decide,
          F365,fun _ => rfl⟩
      · have trace367 : ∀ i : Fin 8, s.port i ∈ C319.kempeComponentSet c2 c3 K321 ↔
            i ∈ ([0] : List (Fin 8)) := by
          intro i
          fin_cases i
          · simpa using root322
          · simpa using at323
          · simpa using hit332
          · simpa using at325
          · simpa using at326
          · simpa using hit352
          · simpa using at328
          · simpa using at329
        let C368 := C319.swapOnKempeComponent c2 c3 K321
        have values369 : ∀ i, C368 (s.port i) = field1 i :=
          switch_field s.port C319 c2 c3 K321 field17 field1
            [0] values320 trace367 (by decide +kernel)
        let K370 := (C368.bicoloredSubgraph c0 c3).connectedComponentMk
          ⟨s.port 5,by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values369]; decide⟩
        have root371 : s.port 5 ∈ C368.kempeComponentSet c0 c3 K370 :=
          C368.mem_kempeComponentSet_self _
        have at373 : s.port 1 ∉ C368.kempeComponentSet c0 c3 K370 :=
          inactive s.port C368 c0 c3 K370 field1 values369 1 (by decide) (by decide)
        have at374 : s.port 2 ∉ C368.kempeComponentSet c0 c3 K370 :=
          inactive s.port C368 c0 c3 K370 field1 values369 2 (by decide) (by decide)
        have at376 : s.port 4 ∉ C368.kempeComponentSet c0 c3 K370 :=
          inactive s.port C368 c0 c3 K370 field1 values369 4 (by decide) (by decide)
        have at377 : s.port 6 ∉ C368.kempeComponentSet c0 c3 K370 :=
          inactive s.port C368 c0 c3 K370 field1 values369 6 (by decide) (by decide)
        by_cases hit382 : s.port 3 ∈ C368.kempeComponentSet c0 c3 K370
        · obtain ⟨D385,h386,len387,complete388⟩ := left_branch s cyclic connected planar edges
            C368 values369 K370 root371 hit382
          refine ⟨D385,(.cons (.switch C c0 c3 K300)
            (.cons (.switch C319 c2 c3 K321)
            h386)),?_,complete388⟩
          change h386.length + 2 ≤ 6
          omega
        · by_cases hit391 : s.port 7 ∈ C368.kempeComponentSet c0 c3 K370
          · have at392 : s.port 0 ∈ C368.kempeComponentSet c0 c3 K370 :=
              C368.mem_kempeComponentSet_of_adj hit391 (edges 7)
                (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values369]; decide)
            obtain ⟨D393,h394,len395,complete396⟩ := right_branch s cyclic connected planar edges
              C368 values369 K370 root371 hit391
            refine ⟨D393,(.cons (.switch C c0 c3 K300)
              (.cons (.switch C319 c2 c3 K321)
              h394)),?_,complete396⟩
            change h394.length + 2 ≤ 6
            omega
          · have at397 : s.port 0 ∉ C368.kempeComponentSet c0 c3 K370 := by
              intro hit
              exact hit391 (C368.mem_kempeComponentSet_of_adj hit (edges 7).symm
                (by simp only [Coloring.bicoloredSet,Set.mem_ofPred_eq,values369]; decide))
            have trace398 : ∀ i : Fin 8, s.port i ∈ C368.kempeComponentSet c0 c3 K370 ↔
                i ∈ ([5] : List (Fin 8)) := by
              intro i
              fin_cases i
              · simpa using at397
              · simpa using at373
              · simpa using at374
              · simpa using hit382
              · simpa using at376
              · simpa using root371
              · simpa using at377
              · simpa using hit391
            let C399 := C368.swapOnKempeComponent c0 c3 K370
            have values400 : ∀ i, C399 (s.port i) = field20 i :=
              switch_field s.port C368 c0 c3 K370 field1 field20
                [5] values369 trace398 (by decide +kernel)
            have path402 : FanDominoRepair.PathColours c0 (field20 2) (field20 0)
                (fun i : Fin 2 => field20 (frees i)) ![c3,c3] ![c2,c2] := by
              refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
              all_goals decide +kernel
            let F401 := PairedFanReconstruction.fill_general H
              (s.port 0) (s.port 1) (s.port 2) (s.port ∘ hats) (s.port ∘ frees)
              C399 c0 ![c3,c3] ![c2,c2]
              (by rw [values400]; decide) (by rw [values400]; decide) (by rw [values400]; decide)
              (by intro i; fin_cases i <;> rw [Function.comp_apply,values400] <;> decide)
              (by intro i; fin_cases i <;> rw [Function.comp_apply,values400] <;> decide)
              (by simpa only [Function.comp_apply,values400] using path402)
            exact ⟨C399,(.cons (.switch C c0 c3 K300)
              (.cons (.switch C319 c2 c3 K321)
              (.cons (.switch C368 c0 c3 K370)
              (.refl C399)))),by change (3 : ℕ) ≤ 6; decide,
              F401,fun _ => rfl⟩
  · obtain ⟨D406,h407,len408,complete409⟩ := separated_e s cyclic connected planar edges
      C same K283 root284 hit296
    refine ⟨D406,h407,?_,complete409⟩
    change h407.length + 0 ≤ 6
    omega


end
end FourColor.FanAllMiddleRepair
