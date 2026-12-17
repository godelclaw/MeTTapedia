import MettapediaFourColor.LocalHistory

/-!
# The cost of the last strict move

With only two free vertices, strict descent has to finish immediately.
Some changed edge crosses each set separating those vertices. Otherwise
using the old matching inside the set and the new one outside would
leave just one free vertex. Distance layers give disjoint charges.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M N : SimpleGraph V} {x y : V}

structure Gap (M : SimpleGraph V) (x y : V) : Prop where
  diff : x ≠ y
  holes : ∀ i, Free M i ↔ i = x ∨ i = y

theorem Gap.count_free (e : Gap M x y) : rank M = 2 := by
  classical
  have t : Finset.univ.filter (Free M) = {x,y} := by ext; simp [e.holes]
  simp [rank,t,e.diff]

theorem Gap.cross (e : Gap M x y) (m : PairingChange G M) (n : PairingChange G N)
    (lt : rank N < rank M) (S : Set V) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, Change M N i j := by
  classical
  have a := count m
  have b := count n
  have c := e.count_free
  have z : rank N = 0 := by omega
  have full (i) : ¬ Free N i := fun f =>
    (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩ :
      0 < (Finset.univ.filter (Free N)).card).ne z.symm
  by_contra! h
  have keep (i j) (u : i ∈ S) (v : j ∉ S) : M.Adj i j ↔ N.Adj i j :=
    ⟨fun l => Classical.byContradiction fun d => h i u j v (.inl ⟨l,d⟩),
     fun l => Classical.byContradiction fun d => h i u j v (.inr ⟨l,d⟩)⟩
  let P : SimpleGraph V := {
    Adj := fun i j => if i ∈ S then M.Adj i j else N.Adj i j
    symm := by
      constructor
      intro i j
      split_ifs with u v v
      · exact Adj.symm
      · exact fun d => ((keep i j u v).mp d).symm
      · exact fun d => (keep j i v u).mpr d.symm
      · exact Adj.symm
    loopless := by constructor; intro i; split <;> exact fun d => d.ne rfl }
  have t : PairingChange G P := by
    constructor
    · intro i j
      change (if i ∈ S then M.Adj i j else N.Adj i j) → _
      split
      · exact fun h => m.sub h
      exact fun h => n.sub h
    intro i j k
    by_cases u : i ∈ S
    · simpa only [P,u,ite_true,ite_false] using (m.unique (x := i) (y := j) (z := k))
    simpa only [P,u,ite_true,ite_false] using (n.unique (x := i) (y := j) (z := k))
  have one : Finset.univ.filter (Free P) = {x} := by
    ext i
    rw [Finset.mem_filter,Finset.mem_singleton,and_iff_right (Finset.mem_univ _)]
    by_cases u : i ∈ S
    · have ne : i ≠ y := by rintro rfl; contradiction
      simpa only [Free,P,u,ite_true,ne,or_false] using e.holes i
    have ne : i ≠ x := by rintro rfl; contradiction
    simp only [Free,P,u,ne,iff_false]
    exact full i
  have d := count t
  rw [rank,one,Finset.card_singleton] at d
  omega

variable {a b : Actual G} {ok : Region V}

theorem Gap.first (e : Gap a.val.1 x y) (p : StrictPath ok a b) (z : value b = 0) :
    ∃ E, ok E ∧ ∀ S : Set V, x ∈ S → y ∉ S → ∃ i ∈ S, ∃ j ∉ S, G.Adj i j ∧ s(i,j) ∈ E := by
  rcases p.cases_head with rfl|⟨t,⟨⟨E,k,h⟩,lt⟩,_⟩
  · exact (absurd (z.symm.trans e.count_free) (by decide))
  refine ⟨E,k,fun S u v => ?_⟩
  obtain ⟨i,l,j,r,d⟩ := e.cross (G := G) (N := t.val.1)
    ⟨a.property.sub,a.property.unique⟩ ⟨t.property.sub,t.property.unique⟩ lt S u v
  exact ⟨i,l,j,r,d.elim (fun f => a.property.sub f.1) (fun f => t.property.sub f.1),h i j d⟩

variable {k : ℕ}

theorem Gap.width (e : Gap a.val.1 x y) (g : G.Connected)
    (p : StrictPath (Width k) a b) (z : value b = 0) : G.dist x y ≤ k := by
  classical
  obtain ⟨E,l,h⟩ := e.first p z
  have f (i) (d : i < G.dist x y) :
      ∃ u v, G.dist x u = i ∧ G.dist x v = i+1 ∧ s(u,v) ∈ E := by
    obtain ⟨u,hu,v,hv,j,m⟩ := h {t | G.dist x t ≤ i} (by simp) (not_le.mpr d)
    change G.dist x u ≤ i at hu
    change ¬G.dist x v ≤ i at hv
    have t := g.dist_triangle (u := x) (v := u) (w := v)
    rw [dist_eq_one_iff_adj.mpr j] at t
    exact ⟨u,v,by omega,by omega,m⟩
  choose u v w using fun i : Fin (G.dist x y) => f i i.isLt
  have inj : Function.Injective (fun i => s(u i,v i)) := by
    intro i j eq
    obtain ⟨c,d,_⟩ := w i
    obtain ⟨r,s,_⟩ := w j
    apply Fin.ext
    rcases Sym2.eq_iff.mp eq with ⟨a,_⟩|⟨a,b⟩
    · rw [← c,a,r]
    rw [a] at c
    rw [b] at d
    omega
  have d := Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := E) (fun i => s(u i,v i)) (fun i _ => (w i).2.2) inj.injOn
  simpa using d.trans l

theorem Gap.radius (e : Gap a.val.1 x y) (g : G.Connected)
    (p : StrictPath (Radius G k) a b) (z : value b = 0) : G.dist x y ≤ 2*k := by
  obtain ⟨E,⟨c,l⟩,h⟩ := e.first p z
  obtain ⟨i,hi,j,_,_,m⟩ := h {x} rfl (Ne.symm e.diff)
  obtain ⟨u,_,v,hv,_,n⟩ := h {z | z ≠ y} e.diff (by simp)
  have := (l i j m).1
  have t := (l u v n).2
  change i = x at hi
  change ¬ v ≠ y at hv
  rw [hi,dist_comm] at this
  rw [not_not.mp hv] at t
  have := g.dist_triangle (u := x) (v := c) (w := y)
  omega

end
end FourColor.Augment.Local
