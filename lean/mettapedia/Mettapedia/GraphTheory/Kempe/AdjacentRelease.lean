import Mettapedia.GraphTheory.Kempe.SeparatedChains

/-!
# Releasing an adjacent pair through an overlapping switch

An a/b component changes a neighbour w from b to a while its neighbour u
keeps colour c. It removes every other active exit from u; w has no other
c-coloured neighbour. The pair u,w is then an actual a/c component.
Switching that pair changes both vertices, including w for the second time.
The graph, palette and first component sizes are unrestricted.
-/

namespace SimpleGraph.KempeAdjacentRelease

open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V α : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableEq α]
  (C : G.Coloring α) (a b c : α)
  (K : (C.bicoloredSubgraph a b).ConnectedComponent) (u w : V)
  (cu : C u = c) (cw : C w = b) (uw : G.Adj u w)
  (ca : c ≠ a) (cb : c ≠ b) (ba : b ≠ a)
  (mw : w ∈ C.kempeComponentSet a b K)
  (exits : ∀ v, G.Adj u v → C v = a → v ∈ C.kempeComponentSet a b K)
  (entry : ∀ v ∈ C.kempeComponentSet a b K, G.Adj u v → C v = b → v = w)
  (sole : ∀ v, G.Adj w v → C v = c → v = u)

include cu ca cb in
omit [DecidableEq V] in
theorem outside : u ∉ C.kempeComponentSet a b K := by
  intro hit
  exact hit.1.elim (fun eq => ca (cu.symm.trans eq))
    (fun eq => cb (cu.symm.trans eq))

include cu cw ca cb ba mw exits entry sole in
omit [DecidableEq V] in
theorem pair_closed : ∀ x ∈ ([u,w] : List V), ∀ v, G.Adj x v →
    ((C.swapOnKempeComponent a b K) v = a ∨
      (C.swapOnKempeComponent a b K) v = c) → v ∈ ([u,w] : List V) := by
  let D := C.swapOnKempeComponent a b K
  have du : D u = c := by
    rw [C.swapOnKempeComponent_apply_of_not_mem (outside C a b c K u cu ca cb),cu]
  have dw : D w = a := by
    rw [C.swapOnKempeComponent_apply_of_mem mw,cw,Equiv.swap_apply_right]
  intro x hx v edge active
  rcases List.mem_cons.mp hx with rfl | hx
  · have va : D v = a := active.resolve_right
      (fun vc => D.valid edge (du.trans vc.symm))
    have old : C v = b := by
      by_cases hit : v ∈ C.kempeComponentSet a b K
      · rcases hit.1 with old | old
        · have vb : D v = b := by
            rw [C.swapOnKempeComponent_apply_of_mem hit,old,Equiv.swap_apply_left]
          exact (ba (vb.symm.trans va)).elim
        · exact old
      · have old : C v = a := by
          simpa only [D,C.swapOnKempeComponent_apply_of_not_mem hit] using va
        exact (hit (exits v edge old)).elim
    have hit : v ∈ C.kempeComponentSet a b K := by
      by_contra absent
      have vb : D v = b := by
        rw [C.swapOnKempeComponent_apply_of_not_mem absent,old]
      exact ba (vb.symm.trans va)
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (entry v hit edge old))
  · have same : x = w := List.mem_singleton.mp hx
    subst x
    have vc : D v = c := active.resolve_left
      (fun va => D.valid edge (dw.trans va.symm))
    have absent : v ∉ C.kempeComponentSet a b K := by
      intro hit
      rcases hit.1 with old | old
      · have vb : D v = b := by
          rw [C.swapOnKempeComponent_apply_of_mem hit,old,Equiv.swap_apply_left]
        exact cb (vc.symm.trans vb)
      · have va : D v = a := by
          rw [C.swapOnKempeComponent_apply_of_mem hit,old,Equiv.swap_apply_right]
        exact ca (vc.symm.trans va)
    have old : C v = c := by
      simpa only [D,C.swapOnKempeComponent_apply_of_not_mem absent] using vc
    exact List.mem_cons.mpr (Or.inl (sole v edge old))

noncomputable def second :
    KempeSeparatedChains.Certificate (C.swapOnKempeComponent a b K) a c where
  vertices := [u,w]
  root := u
  root_mem := by simp
  connected := by simp [uw]
  active := by
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]
      right
      rw [C.swapOnKempeComponent_apply_of_not_mem (outside C a b c K u cu ca cb),cu]
    · have same := List.mem_singleton.mp hx
      subst x
      left
      rw [C.swapOnKempeComponent_apply_of_mem mw,cw,Equiv.swap_apply_right]
  closed := pair_closed C a b c K u w cu cw ca cb ba mw exits entry sole

noncomputable def history :
    History C (second C a b c K u w cu cw uw ca cb ba mw exits entry sole).swap :=
  .cons (.switch C a b K)
    (.cons (second C a b c K u w cu cw uw ca cb ba mw exits entry sole).step (.refl _))

theorem history_length :
    (history C a b c K u w cu cw uw ca cb ba mw exits entry sole).length = 2 := rfl

theorem endpoint (x : V) :
    (second C a b c K u w cu cw uw ca cb ba mw exits entry sole).swap x =
      if x = u then a else if x = w then c else C.swapOnKempeComponent a b K x := by
  rw [KempeSeparatedChains.Certificate.swap_apply]
  change (if x ∈ [u,w] then _ else _) = _
  by_cases xu : x = u
  · subst x
    simp only [List.mem_cons, true_or, ite_true]
    rw [C.swapOnKempeComponent_apply_of_not_mem (outside C a b c K u cu ca cb),
      cu,Equiv.swap_apply_right]
  · by_cases xw : x = w
    · subst x
      simp only [List.mem_cons,List.mem_singleton,xu,false_or,ite_true,ite_false]
      rw [C.swapOnKempeComponent_apply_of_mem mw,cw,
        Equiv.swap_apply_right,Equiv.swap_apply_left]
      simp
    · simp [xu,xw]

/-- The second component intersects the first at the moved source vertex. -/
theorem shared_vertex : w ∈ C.kempeComponentSet a b K ∧
    w ∈ (C.swapOnKempeComponent a b K).kempeComponentSet a c
      (second C a b c K u w cu cw uw ca cb ba mw exits entry sole).component := by
  exact ⟨mw,((second C a b c K u w cu cw uw ca cb ba mw exits entry sole).component_mem w).mpr
    (by change w ∈ ([u,w] : List V); simp)⟩

end SimpleGraph.KempeAdjacentRelease
