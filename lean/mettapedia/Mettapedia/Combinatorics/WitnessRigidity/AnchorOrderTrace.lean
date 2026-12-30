import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderClipped

/-!
# Locating each directed edge on its unique path
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Completion

variable {H L : ℕ} {t δ : ℝ} {f : X → ℝ}

variable {G : Paths} {u w V Z : ℕ} {v q : G.Values H}

open Paths Paths.Values

theorem location (v : G.Values H) {i j : G.Vertex} (hg : G.graph i j) (hn : i ≠ j) :
    (∃ k < G.l, v.fee i j = inc H 0 v.shared k ∧ i.val = k+1 ∧ j.val = k) ∨
    (∃ k < G.x, v.fee i j = inc H v.shared v.fst k ∧
      (k+1 = G.x → i = G.root ∧ j = G.first)) ∨
    (∃ k < G.b-G.l, v.fee i j = inc H v.shared v.snd k) := by
  have hx := G.left
  have hb := G.join
  rcases hg with he|⟨rfl,h|h⟩|⟨hne,hp⟩
  · contradiction
  · subst j
    refine .inr (.inl ⟨G.x-1,by omega,?_,fun _ => ⟨rfl,rfl⟩⟩)
    have hs : G.b ≤ G.sites-1 := by have := G.beyond; omega
    simp only [fee,G.different,ite_true,and_false,and_self,ite_false,add_zero,inc]
    rw [first_arm v G.first.val hs,show G.first.val+1-G.b = G.x-1 by
      change G.sites-1+1-G.b = _
      unfold sites
      omega]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ G.x),finish v.long,
      show G.root.val = 0 from rfl,at_zero]
    ring
  · subst j
    refine .inr (.inr ⟨G.b-1-G.l,by omega,?_⟩)
    simp only [fee,G.different.symm,ite_true,and_false,and_self,ite_false,zero_add,inc]
    have hh : G.l ≤ G.b-1 := by omega
    rw [second_arm v G.second.val hh (Nat.sub_lt (by omega) (by decide)),
      show G.b-1-G.l+1 = G.b-G.l by omega,finish v.short,
      show G.root.val = 0 from rfl,at_zero]
    simp only [second,sub_eq_add_neg,zero_add]
  have hi := (G.off i).mp hne
  simp only [fee,hne,false_and,ite_false,zero_add,hp]
  rcases lt_trichotomy i.val G.b with h|h|h
  · rw [parent,ite_eq_right h.ne]
    rcases le_or_gt i.val G.l with hl|hl
    · refine .inl ⟨i.val-1,by omega,?_,by omega,rfl⟩
      rw [Paths.Values.potential,ite_eq_left hl,Paths.Values.potential,ite_eq_left (show i.val-1 ≤ G.l by omega),
        inc,Nat.sub_add_cancel hi]
    refine .inr (.inr ⟨i.val-1-G.l,by omega,?_⟩)
    rw [second_arm _ _ hl.le h,second_arm _ _ (by omega) (by omega),inc,
      show i.val-1-G.l+1 = i.val-G.l by omega]
  · refine .inr (.inl ⟨0,by omega,?_,by omega⟩)
    rw [h,parent,ite_eq_left rfl,first_arm _ _ le_rfl,tail_end]
    simp [inc,start]
  have hi' := i.isLt
  unfold sites at hi'
  refine .inr (.inl ⟨i.val-G.b,by omega,?_,by omega⟩)
  rw [parent,ite_eq_right h.ne',first_arm _ _ h.le,first_arm _ _ (by omega),inc,
    show i.val-1+1-G.b = i.val-G.b by omega,show i.val-G.b+1 = i.val+1-G.b by omega]

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
