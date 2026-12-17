import MettapediaFourColor.LocalCrownFrame

/-!
# Lifting a bounded exchange off a single sheet

Each edit lists a superset of the symmetric difference, with a centre
and short paths to the endpoints. The cost of the other sheets cancels.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

structure Policy where
  width : ℕ
  radius : ℕ
  spare : ℕ
  strict : Bool

def Policy.region (p : Policy) {V : Type} (G : SimpleGraph V) : Region V :=
  fun E => Width p.width E ∧ Radius G p.radius E

def close (r : ℕ) (c x : X) :=
  c = x ∨ 1 ≤ r ∧ localEdge c x ∨
    2 ≤ r ∧ ∃ j, localEdge c (port c j) ∧ localEdge (port c j) x
instance (r : ℕ) (c x : X) : Decidable (close r c x) := by unfold close; infer_instance

abbrev Patch := List (X × X)

def mentions (a b : Frame) (E : Patch) :=
  ∀ x, a.mate x ≠ x → a.mate x ≠ b.mate x →
    (x,a.mate x) ∈ E ∨ (a.mate x,x) ∈ E

instance (a b : Frame) (E : Patch) : Decidable (mentions a b E) := by
  unfold mentions
  infer_instance

def vicinity (r : ℕ) (c : X) (E : List (X × X)) :=
  ∀ e ∈ E, close r c e.1 ∧ close r c e.2
instance (r : ℕ) (c : X) (E : List (X × X)) : Decidable (vicinity r c E) := by
  unfold vicinity
  infer_instance

def edit (p : Policy) (a b : Frame) (c : X) (E : Patch) :=
  E.length ≤ p.width ∧
  vicinity p.radius c E ∧
  mentions a b E ∧ mentions b a E
instance (p : Policy) (a b : Frame) (c : X) (E : Patch) : Decidable (edit p a b c E) := by
  unfold edit
  infer_instance

variable {I : Type} (σ : Equiv.Perm I)

theorem close_dist (i : I) {r : ℕ} {c x : X} (h : close r c x) :
    (graph σ).dist (i,c) (i,x) ≤ r := by
  rcases h with rfl|⟨t,a⟩|⟨t,j,a,b⟩
  · simp
  · exact (dist_eq_one_iff_adj.mpr (local_adj σ i a)).le.trans t
  exact (SimpleGraph.dist_le (.cons (local_adj σ i a)
    (.cons (local_adj σ i b) .nil))).trans (by simpa using t)

variable [DecidableEq I] (A : I → Tile) (i : I)
private def links (E : Patch) :=
  E.toFinset.image fun e => s((i,e.1),(i,e.2))

private theorem side {a b : Tile} {E : Patch} (t : mentions a.val b.val E)
    {u v : I × X} (h : (chosen (Function.update A i a)).Adj u v)
    (k : ¬(chosen (Function.update A i b)).Adj u v) : s(u,v) ∈ links i E := by
  obtain ⟨j,x⟩ := u
  obtain ⟨l,y⟩ := v
  obtain ⟨rfl,n,e⟩ := h
  change (Function.update A i a j).val.mate x = y at e
  by_cases z : j = i
  · subst j
    rw [Function.update_self] at e
    subst y
    have d : a.val.mate x ≠ b.val.mate x := by
      intro r
      exact k ⟨rfl,n,by
        change (Function.update A i b i).val.mate x = _
        rw [Function.update_self,r]⟩
    rcases t x (Ne.symm n) d with m|m
    · exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr m,rfl⟩
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr m,Sym2.eq_swap ..⟩
  rw [Function.update_of_ne z] at e
  exact (k ⟨rfl,n,by
    change (Function.update A i b j).val.mate x = _
    rw [Function.update_of_ne z,e]⟩).elim

theorem lift_edit {p : Policy} {a b : Tile} {c : X} {E : Patch}
    (t : edit p a.val b.val c E) : Leg (p.region (graph σ))
      (select σ (Function.update A i a)) (select σ (Function.update A i b)) := by
  refine ⟨links i E,⟨?_,(i,c),?_⟩,?_⟩
  · exact Finset.card_image_le.trans ((List.toFinset_card_le E).trans t.1)
  · intro x y h
    obtain ⟨e,m,k⟩ := Finset.mem_image.mp h
    obtain ⟨u,v⟩ := (t.2.1 e (List.mem_toFinset.mp m))
    rcases Sym2.eq_iff.mp k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨close_dist σ i u,close_dist σ i v⟩
    exact ⟨close_dist σ i v,close_dist σ i u⟩
  · rintro x y (⟨h,k⟩|⟨h,k⟩)
    · exact side A i (a := a) (b := b) t.2.2.1 h k
    exact side A i (a := b) (b := a) t.2.2.2 h k

variable [Fintype I]

def others := ∑ j ∈ Finset.univ.erase i, cost (A j).val

theorem updated (a : Tile) :
    value (select σ (Function.update A i a)) = cost a.val + others A i := by
  rw [additive,← Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j h
  rw [Function.update_of_ne (Finset.mem_erase.mp h).1]

end FourColor.Augment.Local.Crown
