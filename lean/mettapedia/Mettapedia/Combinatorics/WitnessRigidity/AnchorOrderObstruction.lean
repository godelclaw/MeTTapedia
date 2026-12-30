import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderShape

/-!
# One bad cycle or a primitive finite obstruction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

variable {C D : Cycle R} {l x y u w H : ℕ}

def Fails (R : X → X → Prop) (c p : X → X → ℝ) (n : ℕ) :=
  ∃ x y : Fin n → X, Balanced univ x y ∧ Dangerous R c (Fin n) x y ∧ 0 < bill p x y

theorem single_bad (C : Cycle R) (hc : C.weight c ≤ 0) (hp : 0 < C.weight p) :
    Fails R c p C.nodes.card := by
  obtain ⟨x,y,hb,hr,he⟩ := concatenate C C 1 0
  have hh : Fails R c p (1*C.nodes.card+0*C.nodes.card) :=
    ⟨x,y,hb,⟨hr,by simpa [he] using hc⟩,by simpa [he] using hp⟩
  simpa using hh

theorem double_bad {g : ℕ} (hg : 0 < g) (ha : C.weight c = (u:ℝ)*g)
    (hb : D.weight c = -((w:ℝ)*g)) (hz : 0 < charge (totals R c) (totals R p) C D) :
    Fails R c p (w*C.nodes.card+u*D.nodes.card) := by
  obtain ⟨x,y,hbal,hr,he⟩ := concatenate C D w u
  refine ⟨x,y,hbal,⟨hr,?_⟩,?_⟩
  · rw [he,ha,hb]
    exact le_of_eq (by ring)
  unfold charge totals at hz
  rw [ha,hb] at hz
  rw [he]
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (g:ℝ))
  linarith

variable [Fintype X]

theorem obstruction (hc : Normal c) (hp : Normal p) (h : integral R c H)
    (hf : ¬ Refines R c R p) :
    (∃ n, n ≤ Fintype.card X ∧ Fails R c p n) ∨
    ∃ l x y u w, Shape (Fintype.card X) H l x y u w ∧ Fails R c p (span l x y u w) := by
  by_cases hs : Single (totals R c) (totals R p)
  · right
    obtain ⟨C,D,ho,hz,hd⟩ := sparse hc hs (mt (criterion hc hp).mpr hf)
    obtain ⟨l,x,y,hl,hx,hy⟩ := common C D
    obtain ⟨a,ha,ha'⟩ := h.positive C ho.1
    obtain ⟨b,hb,hb'⟩ := h.negative D ho.2
    obtain ⟨u,w,g,hu,hw,hg,hcop,eu,ew⟩ := cancel ha hb
    have hu' : u ≤ a := eu.symm ▸ Nat.le_mul_of_pos_right u hg
    have hw' : w ≤ b := ew.symm ▸ Nat.le_mul_of_pos_right w hg
    have he := h.bound C
    have hh := h.bound D
    rw [ha',abs_of_nonneg (by positivity),hx] at he
    rw [hb',abs_neg,abs_of_nonneg (by positivity),hy] at hh
    have ht := h.difference hl hx hy
    rw [ha',hb',sub_neg_eq_add] at ht
    have hf' : Fails R c p (w*C.nodes.card+u*D.nodes.card) :=
      double_bad hg (by rw [ha',eu,Nat.cast_mul]) (by rw [hb',ew,Nat.cast_mul]) hz
    refine ⟨l,x,y,u,w,⟨?_,hu,hw,hcop,hu'.trans ?_,hw'.trans ?_,(Nat.add_le_add hu' hw').trans ?_⟩,?_⟩
    · have := union_bound hd
      omega
    · exact_mod_cast he
    · exact_mod_cast hh
    · exact_mod_cast ht
    simpa only [hx,hy,span,mul_comm w,mul_comm u] using hf'
  unfold Single at hs
  push Not at hs
  obtain ⟨C,ha,hb⟩ := hs
  exact .inl ⟨_,card_le_univ C.nodes,single_bad C ha hb⟩

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
