import MettapediaFourColor.LocalHistory
import MettapediaFourColor.LocalPad

/-!
# Stabilizing a matching with a small exceptional set

For a fixed matching, correct the signs by descent, then replace the
edges in conflict with the new signs. One exceptional edge accounts
for at most three edits and at most two free vertices in either direction.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N P : SimpleGraph V} {q : V → F2} {k l : ℕ}

abbrev Edits (k : ℕ) (M N : SimpleGraph V) := Fits (Width k) (Change M N)

theorem Edits.rev (a : Edits k M N) : Edits k N M := by
  obtain ⟨E,i,h⟩ := a
  exact ⟨E,i,fun _ _ z => h _ _ z.symm⟩

theorem Edits.more (a : Edits k M N) (b : k ≤ l) : Edits l M N := by
  obtain ⟨E,i,h⟩ := a
  exact ⟨E,le_trans i b,h⟩

theorem Edits.chain (a : Edits k M N) (b : Edits l N P) : Edits (k+l) M P := by
  obtain ⟨E,i,h⟩ := a
  obtain ⟨F,j,t⟩ := b
  refine ⟨E ∪ F,(Finset.card_union_le _ _).trans (Nat.add_le_add i j),?_⟩
  intro x y z
  apply Finset.mem_union.mpr
  by_cases e : N.Adj x y
  · exact z.elim (fun d => .inr (t _ _ (.inl ⟨e,d.2⟩)))
      (fun d => .inl (h _ _ (.inr ⟨e,d.2⟩)))
  exact z.elim (fun d => .inl (h _ _ (.inl ⟨d.1,e⟩)))
    (fun d => .inr (t _ _ (.inr ⟨d.1,e⟩)))

theorem endpoints (E : Finset (Sym2 V)) :
    (E.biUnion Sym2.toFinset).card ≤ 2 * E.card := by
  rw [mul_comm]
  refine Finset.card_biUnion_le.trans ?_
  simpa using Finset.sum_le_sum (s := E)
    (f := fun z => z.toFinset.card) (g := fun _ => 2)
    (fun i _ => by rw [Sym2.card_toFinset]; split <;> decide)

variable [Fintype V]

theorem pad_estimates (m : PairingChange G P)
    {E : Finset (Sym2 V)} (e : Exceptions P E G q) :
    Edits (3 * E.card) P (pad (req G q) P) ∧
    rank (pad (req G q) P) ≤ rank P + 2 * E.card ∧
    rank P ≤ rank (pad (req G q) P) + 2 * E.card := by
  classical
  have pick (x : V) : ∃ t, ∀ y, P.Adj x y → y = t := by
    by_cases h : Free P x
    · exact ⟨x,fun y k => (h y k).elim⟩
    obtain ⟨t,a⟩ := not_forall_not.mp h
    exact ⟨t,fun _ k => m.unique k a⟩
  choose t ht using pick
  let D := E.biUnion Sym2.toFinset
  let B := pad (req G q) P
  have d : D.card ≤ 2 * E.card := endpoints E
  have hit {i j} (a : (req G q).Adj i j) (b : ¬P.Adj i j) : i ∈ D :=
    Finset.mem_biUnion.mpr ⟨_,(e i j a).resolve_left b,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
  have out {i j} (a : P.Adj i j) (n : ¬B.Adj i j) :
      (i ∈ D ∧ ¬Free B i) ∨ (j ∈ D ∧ ¬Free B j) := by
    have r : Reject (req G q) i j := Classical.byContradiction fun k => n (.inr ⟨a,k⟩)
    rcases r with ⟨z,k,h⟩|⟨z,k,h⟩
    · exact .inl ⟨hit k (fun y => h (m.unique y a)),fun f => f _ (.inl k)⟩
    exact .inr ⟨hit k (fun y => h (m.unique y a.symm)),fun f => f _ (.inl k)⟩
  refine ⟨⟨E ∪ D.image (fun i => s(i,t i)),?_,?_⟩,?_,?_⟩
  · exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add_left (Finset.card_image_le.trans d) _).trans (by omega))
  · rintro i j (⟨a,n⟩|⟨k|k,n⟩)
    · apply Finset.mem_union_right
      rcases out a n with h|h
      · exact Finset.mem_image.mpr ⟨i,h.1,by rw [ht i j a]⟩
      exact Finset.mem_image.mpr ⟨j,h.1,by rw [ht j i a.symm,Sym2.eq_swap]⟩
    · exact Finset.mem_union_left _ ((e i j k).resolve_left n)
    exact (n k.1).elim
  · refine (Finset.card_le_card (t := (Finset.univ.filter (Free P)) ∪ D.image t) ?_).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_image_le.trans d) _))
    intro i hi
    have f : Free B i := (Finset.mem_filter.mp hi).2
    by_cases u : Free P i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩)
    obtain ⟨j,a⟩ := not_forall_not.mp u
    have b := (out a (f j)).resolve_left fun h => h.2 f
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,b.1,(ht j i a.symm).symm⟩)
  refine (Finset.card_le_card (t := (Finset.univ.filter (Free B)) ∪ D) ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left d _))
  intro i hi
  have f : Free P i := (Finset.mem_filter.mp hi).2
  by_cases u : Free B i
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩)
  obtain ⟨j,a⟩ := not_forall_not.mp u
  exact Finset.mem_union_right _ (hit (a.resolve_right fun h => f _ h.1) (f j))

theorem stabilize [DecidableRel G.Adj] (g : Geometry G)
    (m : PairingChange G P) {E : Finset (Sym2 V)} (e : Exceptions P E G q) :
    ∃ b : Actual G, Edits (3 * E.card) P b.val.1 ∧
      value b ≤ rank P + 2 * E.card ∧ rank P ≤ value b + 2 * E.card := by
  obtain ⟨r,h⟩ := settle g q
  obtain ⟨F,u,a⟩ := cool_hold g m e h
  obtain ⟨i,j,k⟩ := pad_estimates m a
  exact ⟨now (pad_state r.property m), i.more (by omega),
    j.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ u) _),
    k.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ u) _)⟩

end
end FourColor.Augment.Local
