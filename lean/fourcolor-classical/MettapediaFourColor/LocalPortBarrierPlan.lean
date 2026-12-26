import MettapediaFourColor.LocalPortBarrierFigure

/-!
# Joining a partial exterior matching to a rim

The involution s pairs vertices inside the rim. Its fixed points
are precisely the bases of the spokes used in the matching.
T lists the tips already covered by the exterior.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] {K M : SimpleGraph V} {n : ℕ}
  {v : Fin n ↪ V} {p : Fin 6 ↪ Fin n} {u : Fin 6 ↪ V} {E : Fin n → Finset (Fin n)}
  {s : Fin n → Fin n} {T : Finset (Fin 6)} {x y : V}


structure Plan (p : Fin 6 ↪ Fin n) (E : Fin n → Finset (Fin n))
    (T : Finset (Fin 6)) (s : Fin n → Fin n) : Prop where
  turn : Function.Involutive s
  side : ∀ i, s i ≠ i → s i ∈ E i
  fixed : ∀ j, s j = j ↔ ∃ k ∉ T, p k = j

def patchEdge (v : Fin n ↪ V) (p : Fin 6 ↪ Fin n) (u : Fin 6 ↪ V)
    (T : Finset (Fin 6)) (s : Fin n → Fin n) (x y : V) :=
  (∃ i, s i ≠ i ∧ v i = x ∧ v (s i) = y) ∨
  (∃ k ∉ T, v (p k) = x ∧ u k = y) ∨
  (∃ k ∉ T, u k = x ∧ v (p k) = y)

def filled (M : SimpleGraph V) (v : Fin n ↪ V) (p : Fin 6 ↪ Fin n) (u : Fin 6 ↪ V)
    (T : Finset (Fin 6)) (s : Fin n → Fin n) :=
  M ⊔ fromRel (patchEdge v p u T s)

def vacancy (v : Fin n ↪ V) (u : Fin 6 ↪ V) (T : Finset (Fin 6)) :=
  halo (rimSet v) u \ T.image u

variable (f : Figure K v p u E) (q : Plan p E T s)

include q in
omit [DecidableEq V] in
theorem Plan.reverse (e : patchEdge v p u T s x y) : patchEdge v p u T s y x := by
  rcases e with ⟨i,n,rfl,rfl⟩|⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
  · exact .inl ⟨s i,fun e => n (q.turn.injective e),rfl,congrArg v (q.turn i)⟩
  · exact .inr (.inr ⟨k,t,rfl,rfl⟩)
  exact .inr (.inl ⟨k,t,rfl,rfl⟩)

include f q in
theorem Plan.edge (e : patchEdge v p u T s x y) : K.Adj x y := by
  rcases e with ⟨i,n,rfl,rfl⟩|⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
  · exact (f.internal _ _).mpr (q.side i n)
  · exact f.tips.edge k
  exact (f.tips.edge k).symm

include f q in
theorem Plan.read (x y : V) :
    (filled M v p u T s).Adj x y ↔ M.Adj x y ∨ patchEdge v p u T s x y := by
  apply or_congr_right
  exact ⟨fun h => h.2.elim id (q.reverse),fun e => ⟨(q.edge f e).ne,.inl e⟩⟩

include f in
theorem Figure.off (i : Fin 6) (j : Fin n) : u i ≠ v j :=
  fun e => f.tips.away i (e.symm ▸ on_rim v j)

include f in
theorem Figure.rim (i : Fin n) : v i ∈ vacancy v u T := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (on_rim v i),?_⟩
  intro h
  obtain ⟨k,_,e⟩ := Finset.mem_image.mp h
  exact f.off k i e

theorem tip (i : Fin 6) (t : i ∉ T) : u i ∈ vacancy v u T := by
  refine Finset.mem_sdiff.mpr ⟨tip_mem _ _ i,?_⟩
  intro h
  obtain ⟨k,m,e⟩ := Finset.mem_image.mp h
  exact t (u.injective e ▸ m)

include f in
theorem Figure.patch_out (h : patchEdge v p u T s x y) : x ∈ vacancy v u T := by
  rcases h with ⟨i,n,rfl,rfl⟩|⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
  · exact f.rim _
  · exact f.rim _
  exact tip _ t

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
