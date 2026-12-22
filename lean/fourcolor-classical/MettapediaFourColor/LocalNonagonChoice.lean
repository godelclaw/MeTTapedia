import MettapediaFourColor.LocalNonagonMap
import MettapediaFourColor.LocalPairComplement

/-!
# All exchanges along one face, and the escape through the other

Even with freedom to pick a different boundary edge at each step, the
nine-sided face confines the process to exactly six perfect matchings.
None has a bipartite complement. A single exchange through the other
face reaches an actual colour class of a Tait colouring.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor

section
variable {V : Type} {G F H : SimpleGraph V} {x y : V}

/-- Bipartiteness forces an even number of vertices on the marked
component. The partner misses just one there if the ends are separated. -/
theorem Partner.connected_of_state [Fintype V] [DecidableRel G.Adj]
    (p : Partner G F H x y) (g : Geometry G) {q : V → F2} (s : State G F q) :
    (G \ F).Reachable x y := by
  classical
  have empty : Finset.univ.filter (Free F) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i h
    obtain ⟨j,e⟩ := p.first.hit i
    exact (Finset.mem_filter.mp h).2 j e
  obtain ⟨B,b⟩ := complementary_of_cap
    (fun i => (degree_instance_independent i _ _).trans (g.cubic i)) s (by simp [empty])
  let S := (G \ F).Reachable x
  have flat : ∀ i j, S i → (G \ F).Adj i j → S j := fun _ _ h e => h.trans e.reachable
  have w : weight S = 0 := by
    apply weight_pair b.toPairingChange
    intro i l
    obtain ⟨j,e⟩ := b.hit i
    exact ⟨j,e,flat _ _ l (b.sub e)⟩
  have a : S x := .refl x
  by_contra n
  have d : ¬S y := n
  have t := (p.weight_iff S flat).symm.trans w
  simp [a,d] at t

/-- Either orientation of a boundary edge is allowed, by Partner.rev. -/
def OnRim {n : ℕ} [NeZero n] (G : SimpleGraph V) (a : Fin n → V)
    (F H : SimpleGraph V) := ∃ i, Partner G F H (a i) (a (i+1))

end

namespace Nonagon
open Slots

theorem pinned {b : Row} {K : SimpleGraph V}
    (w : Relation.ReflTransGen (OnRim graph arc) (field b) K) :
    Pinned graph 37 38 (field b) K := by
  induction w with
  | refl => exact Relation.ReflTransGen.refl
  | @tail A B _ step ih =>
    obtain ⟨i,p⟩ := step
    by_cases h : i.val < 8
    · let j : Fin 8 := ⟨i.val,h⟩
      have u : i = j.castSucc := rfl
      have v : i+1 = j.succ := by apply Fin.ext; simp [Fin.val_add,j]; omega
      rw [v,u] at p
      exact ((closed ih).2 j ⟨B,p⟩).elim
    have e : i = 8 := by apply Fin.ext; change i.val = 8; omega
    subst i
    exact Relation.ReflTransGen.tail ih p.rev

theorem reach (b k : Row) :
    Relation.ReflTransGen (OnRim graph arc) (field b) (field (b+k)) := by
  induction k using Fin.induction with
  | zero => rw [add_zero]
  | succ k ih =>
    have step : b + k.succ = right (b + k.castSucc) := by clear ih; revert b k; decide
    rw [step]
    exact .tail ih ⟨8,(adjacent _ _ (.inr rfl)).rev⟩

theorem exact_class (b : Row) (K : SimpleGraph V) :
    Relation.ReflTransGen (OnRim graph arc) (field b) K ↔ ∃ t, K = field t := by
  constructor
  · intro w
    refine (pinned w).closed (C := fun H => ∃ t, H = field t) ?_ ⟨b,rfl⟩
    rintro _ _ ⟨i,rfl⟩ p
    rcases only p with l|r
    · exact ⟨_,l⟩
    exact ⟨_,r⟩
  rintro ⟨t,rfl⟩
  have eq : b + (t-b) = t := by revert b t; decide +kernel
  have h := reach b (t-b)
  rwa [eq] at h

theorem distinct : Function.Injective field := by
  have sep : ∀ i j, (∀ v, mate i v = mate j v) → i = j := by decide +kernel
  intro i j h
  apply sep
  intro v
  have e : (field j).Adj v (mate i v) := h ▸ (valid i).chosen v
  exact (valid j).full.unique e ((valid j).chosen v)

/-- All partners reachable through the nine-sided face fail to support
any legal signs themselves, even after arbitrary global reassignment. -/
theorem trapped {b : Row} {K : SimpleGraph V}
    (w : Relation.ReflTransGen (OnRim graph arc) (field b) K) :
    ∀ q, ¬State graph K q := by
  intro q s
  have no := (closed (pinned w)).1
  obtain ⟨t,rfl⟩ := (exact_class _ _).mp w
  exact no ((adjacent t (left t) (.inl rfl)).connected_of_state geometry s)

theorem escape (b : Row) :
    ∃ P : Fin 3 → SimpleGraph V, OnRim graph side (field b) (P 0) ∧
      (∀ k, Full graph (P k)) ∧ (∀ i j, graph.Adj i j → ∃ k, (P k).Adj i j) ∧
      TaitColorable graph := by
  obtain ⟨p,h,c,t⟩ := other_side b
  refine ⟨fun k => matching (palette b k),?_,h,c,t⟩
  unfold nextTip at p
  split at p
  · exact ⟨2,p⟩
  exact ⟨1,p.rev⟩

end Nonagon
end FourColor.Augment.Local
