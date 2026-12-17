import MettapediaFourColor.LocalOpening

/-! # The spatial support and size of an opening -/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G M N : SimpleGraph V} {p q : V → F2} {c : V}

structure Near (G : SimpleGraph V) (c : V) (M N : SimpleGraph V) (p q : V → F2) : Prop where
  adj : ∀ i, G.dist c i ≤ 4 → ∀ j, M.Adj i j ↔ N.Adj i j
  sign : ∀ i, G.dist c i ≤ 4 → p i = q i

omit [Fintype V] in
theorem Near.free (h : Near G c M N p q) {i : V} (d : G.dist c i ≤ 4)
    (f : Free M i) : Free N i := fun j e => f j ((h.adj i d j).mpr e)

structure Patch (G : SimpleGraph V) (c : V) (M N : SimpleGraph V) (p q : V → F2) : Prop where
  state : State G N q
  gain : rank N + 2 ≤ rank M
  small : Fits (Width 7) (Change M N)
  support : ∀ i j, Change M N i j → G.dist c i ≤ 4
  signs : ∀ i, p i ≠ q i → G.dist c i ≤ 4

theorem extend_edge {i j : V} (s : State G M p) (e : G.Adj i j)
    (a : Free M i) (b : Free M j) :
    ∃ B, State G B p ∧ rank B + 2 ≤ rank M ∧ M ≤ B ∧
      ∀ x y, B.Adj x y → ¬M.Adj x y → s(x,y) = s(i,j) := by
  let t : Batch G M Unit :=
    ⟨fun _ => i,fun _ => j,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => e.ne,fun _ => e,
      fun _ y h => (h.elim (a y) (b y)).elim,⟨(),.inl a⟩⟩
  have act : ∀ x, t.active x → Free M x := by
    rintro x ⟨w,rfl|rfl⟩
    · exact a
    exact b
  have k : State G t.result p := by
    simpa only [add_zero] using t.repair s (fun _ => 0)
      (fun _ _ _ _ bad => (bad rfl).elim) (fun x y h m => (act x h y m).elim)
  refine ⟨_,k,?_,?_,?_⟩
  · have l := t.strict s
    have u := count (G := G) (M := M) ⟨s.sub,s.unique⟩
    have v := count (G := G) (M := t.result) ⟨k.sub,k.unique⟩
    omega
  · exact fun x y h => .inr ⟨h,fun f => act x f y h,fun f => act y f x h.symm⟩
  rintro x y (⟨w,⟨d,r⟩|⟨d,r⟩⟩|h) n
  · exact Sym2.eq_iff.mpr (.inl ⟨d.symm,r.symm⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨d.symm,r.symm⟩)
  exact (n h.1).elim

variable [DecidableRel G.Adj]

theorem patch_edge (g : Geometry G) {i j} (s : State G M p) (e : G.Adj i j)
    (a : Free M i) (b : Free M j) (d : G.dist c i ≤ 3) : ∃ B, Patch G c M B p p := by
  obtain ⟨B,k,l,t,u⟩ := extend_edge s e a b
  have eq {x y} (h : Change M B x y) : s(x,y) = s(i,j) :=
    h.elim (fun v => (v.2 (t v.1)).elim) (fun v => u _ _ v.1 v.2)
  refine ⟨B,k,l,⟨{s(i,j)},by simp [Width],fun _ _ h => Finset.mem_singleton.mpr (eq h)⟩,
    ?_,fun _ n => (n rfl).elim⟩
  intro x y h
  rcases Sym2.eq_iff.mp (eq h) with e'|e'
  · exact e'.1.symm ▸ d.trans (by decide)
  exact e'.1.symm ▸ next_dist g d e

theorem patch_star (g : Geometry G) (s : State G M p)
    (b : Star G M c (Fin 3)) (same : ∀ i, p (b.mid i) = p (b.mate i)) :
    ∃ B r, Patch G c M B p r := by
  have first (i) : G.dist c (b.mid i) ≤ 1 :=
    (dist_eq_one_iff_adj.mpr ((b.atHub _).mpr ⟨i,rfl⟩)).le
  have second (i) : G.dist c (b.mate i) ≤ 2 :=
    next_dist g (first i) (s.sub (b.old i))
  have tip (i) : G.dist c (b.tip i) ≤ 2 :=
    next_dist g (first i) ((b.atMid i _).mpr (.inr (.inl rfl)))
  let A := Finset.univ.image (fun i => s(b.mid i,b.mate i))
  let D := Finset.univ.image (fun i => s(b.mid i,b.tip i))
  have localize (x y) (h : Change M b.shifted x y) :
      s(x,y) ∈ A ∪ D ∧ G.dist c x ≤ 2 := by
    rcases h with ⟨m,n⟩|⟨h,n⟩
    · by_cases a : ∃ i, b.mid i = x
      · obtain ⟨i,rfl⟩ := a
        exact ⟨Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
          ⟨i,Finset.mem_univ _,by rw [s.unique (b.old i) m]⟩)),(first i).trans (by decide)⟩
      have t : ∃ i, b.mid i = y := by
        by_contra! h
        exact n (.inr ⟨m,not_exists.mp a,h⟩)
      obtain ⟨i,rfl⟩ := t
      have eq := s.unique m.symm (b.old i)
      subst x
      exact ⟨Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨i,Finset.mem_univ _,Sym2.eq_swap⟩)),second i⟩
    rcases h with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|h
    · exact ⟨Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),
        (first i).trans (by decide)⟩
    · exact ⟨Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨i,Finset.mem_univ _,Sym2.eq_swap⟩)),tip i⟩
    exact (n h.1).elim
  obtain ⟨i,z,e,z0,out⟩ := b.exit
  have a : Free b.shifted (b.mate i) := by
    rintro w (⟨j,h|h⟩|⟨m,_,n⟩)
    · exact b.disjoint i j h.1.symm
    · exact b.tip_mate i j h.1.symm
    exact n i (s.unique (b.old i).symm m)
  have f : Free b.shifted z := by
    rintro w (⟨j,h|h⟩|⟨m,_⟩)
    · exact z0 _ (h.1 ▸ b.old j)
    · exact out j h.1.symm
    exact z0 _ m
  obtain ⟨B,k,l,t,u⟩ := extend_edge (b.state s same) e a f
  have cover (x y) (h : Change M B x y) :
      s(x,y) ∈ insert s(b.mate i,z) (A ∪ D) ∧ G.dist c x ≤ 4 := by
    by_cases v : Change M b.shifted x y
    · have h' := localize x y v
      exact ⟨Finset.mem_insert_of_mem h'.1,h'.2.trans (by decide)⟩
    have w : s(x,y) = s(b.mate i,z) := by
      rcases h with ⟨j,n⟩|⟨j,n⟩
      · exact (v (.inl ⟨j,fun r => n (t r)⟩)).elim
      exact u _ _ j fun r => v (.inr ⟨r,n⟩)
    refine ⟨Finset.mem_insert.mpr (.inl w),?_⟩
    rcases Sym2.eq_iff.mp w with l'|l'
    · exact l'.1.symm ▸ (second i).trans (by decide)
    exact l'.1.symm ▸ (next_dist g (second i) e).trans (by decide)
  refine ⟨_,_,k,l.trans (b.rank_le s),⟨_,?_,fun x y h => (cover x y h).1⟩,
    fun x y h => (cover x y h).2,?_⟩
  · have m : A.card ≤ 3 := Finset.card_image_le.trans (by simp)
    have n : D.card ≤ 3 := Finset.card_image_le.trans (by simp)
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add m n)) 1)
  intro x h
  unfold Star.paint at h
  split at h
  next a =>
    rcases a with rfl|⟨j,rfl⟩
    · simp
    exact (first j).trans (by decide)
  exact (h rfl).elim

end
end FourColor.Augment.Local
