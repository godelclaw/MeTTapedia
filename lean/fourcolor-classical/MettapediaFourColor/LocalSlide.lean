import MettapediaFourColor.LocalPatch

/-!
# Sliding toward a target matching at fixed signs

At a free vertex take the target edge and discard its rival, if any.
Each discarded edge is optional. A move changes at most two edges
meeting at a vertex. The target need not agree with the source on the
other optional edges.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N T : SimpleGraph V} {p : V → F2} {x y z : V}

def Touching (G : SimpleGraph V) : Region V := fun E =>
  Width 2 E ∧ Radius G 1 E

theorem two_touch (h : G.Adj x y) (l : G.Adj y z) :
    Touching G {s(x,y),s(y,z)} := by
  refine ⟨(Finset.card_insert_le _ _).trans (by simp),y,?_⟩
  have a := (dist_eq_one_iff_adj.mpr h.symm).le
  have b := (dist_eq_one_iff_adj.mpr l).le
  intro i j k
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at k
  rcases k with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)) <;> simp [a,b]

variable [Fintype V]

theorem discard (s : State G M p) (e : M.Adj y z) (n : ¬ N.Adj y z) (t : State G N p) :
    ∃ B, State G B p ∧ B ≤ M ∧ Free B y ∧ rank B = rank M + 2 ∧
      (∀ i j, M.Adj i j → ¬ B.Adj i j → s(i,j) = s(y,z)) ∧
      (∀ i j, N.Adj i j → M.Adj i j → B.Adj i j) := by
  classical
  let B := M.deleteEdges ({s(y,z)} : Finset (Sym2 V))
  have d {i j} : B.Adj i j ↔ M.Adj i j ∧ s(i,j) ≠ s(y,z) := by simp [B]
  have sub : B ≤ M := fun _ _ h => (d.mp h).1
  have keep (i j) (h : N.Adj i j) (a : M.Adj i j) : B.Adj i j := by
    refine d.mpr ⟨a,fun u => n ?_⟩
    change s(y,z) ∈ N.edgeSet
    rw [← u]
    exact h
  have b : State G B p := by
    refine ⟨sub.trans s.sub,fun _ _ _ a k => s.unique (sub a) (sub k),?_⟩
    intro i j a k r
    exact k (keep i j (forced t ⟨a,r⟩) (forced s ⟨a,r⟩))
  refine ⟨_,b,sub,fun j a => (d.mp a).2 (by rw [s.unique (sub a) e]),?_,
    fun i j a k => Classical.byContradiction fun c => k (d.mpr ⟨a,c⟩),keep⟩
  have c : size B + 1 = size M := by
    unfold B size
    rw [edgeFinset_deleteEdges, Finset.sdiff_singleton_eq_erase]
    exact Finset.card_erase_add_one (mem_edgeFinset.mpr e)
  have := count (G := G) (M := M) ⟨s.sub,s.unique⟩
  have := count (G := G) (M := B) ⟨b.sub,b.unique⟩
  omega

theorem size_strict (k : M < N) : size M < size N :=
  Finset.card_lt_card (edgeFinset_strict_mono k)

theorem slide (s : State G M p) (t : State G N p) (f : Free M x) (h : N.Adj x y) :
    ∃ T, State G T p ∧ rank T ≤ rank M ∧ Fits (Touching G) (Change M T) ∧
      size (N \ T) < size (N \ M) := by
  classical
  have take : ∃ B z, State G B p ∧ B ≤ M ∧ Free B y ∧ rank B ≤ rank M + 2 ∧
      G.Adj y z ∧ (∀ i j, M.Adj i j → ¬ B.Adj i j → s(i,j) = s(y,z)) ∧
      (∀ i j, N.Adj i j → M.Adj i j → B.Adj i j) := by
    by_cases b : Free M y
    · exact ⟨M,x,s,le_rfl,b,by omega,t.sub h.symm,
        fun _ _ e k => (k e).elim,fun _ _ _ m => m⟩
    obtain ⟨z,e⟩ := not_forall_not.mp b
    have ne : ¬N.Adj y z := fun a => f y ((t.unique a h.symm) ▸ e.symm)
    obtain ⟨B,r,k,j,c,l,v⟩ := discard s e ne t
    exact ⟨B,z,r,k,j,c.le,s.sub e,l,v⟩
  obtain ⟨B,z,b,sub,j,c,l,v,w⟩ := take
  obtain ⟨T,a,d,g,k⟩ := extend_edge b (t.sub h) (fun _ m => f _ (sub m)) j
  refine ⟨T,a,by omega,⟨_,two_touch (t.sub h) l,?_⟩,?_⟩
  · rintro i u (⟨m,n⟩|⟨m,n⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (v _ _ m (fun r => n (g r))))
    exact Finset.mem_insert.mpr (.inl (k i u m (fun r => n (sub r))))
  have hit : T.Adj x y := by
    have lt : B < T := lt_of_le_of_ne g fun e => by subst T; omega
    obtain ⟨i,u,m,r⟩ := (show ∃ i u, T.Adj i u ∧ ¬ B.Adj i u by
      by_contra! no
      exact lt.not_ge (fun _ _ a => no _ _ a))
    change s(x,y) ∈ T.edgeSet
    rw [← k _ _ m r]
    exact m
  have lt : N \ T < N \ M := by
    refine lt_of_le_not_ge (fun i u r => ⟨r.1,fun e => r.2 (g (w _ _ r.1 e))⟩) ?_
    intro z
    exact (z (show (N \ M).Adj x y from ⟨h,f y⟩)).2 hit
  exact size_strict lt

end
end FourColor.Augment.Local
