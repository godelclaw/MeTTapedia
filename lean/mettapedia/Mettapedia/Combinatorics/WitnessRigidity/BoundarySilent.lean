import Mettapedia.Combinatorics.WitnessRigidity.BoundarySquare

/-!
# Vanishing contractions and repeated residuals

If leading contractions along all pivot coordinates vanish, a
predictor can multiply a residual without lowering its order. A
repeated bit then costs one degree less by idempotence.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


def Silent (f : Finset ι → F) (Y : Finset ι) :=
  ∀ u ∈ residualSpace f Y, ∀ i ∈ Y, ∀ b, Vanishes (cut F i b u) (Y.card-1)

theorem First.silent (h : First f n 4) (p : Pivot f (insert i Y)) (hi : i ∉ Y)
    (e : Y.card = n) (x : Tight (cut F i b f) n s) (sm : s ≤ 2) :
    Silent (cut F i b f) Y := by
  subst n
  intro u hu j mem a
  obtain ⟨Z,hj,rfl⟩ : ∃ Z, j ∉ Z ∧ Y = insert j Z :=
    ⟨Y.erase j,notMem_erase _ _,(insert_erase mem).symm⟩
  have ii : i ∉ Z := fun k => hi (mem_insert_of_mem k)
  have jj : j ∉ insert i Z := by simp only [mem_insert] at hi ⊢; grind
  have p' : Pivot f (insert j (insert i Z)) := by rwa [insert_comm]
  have z : (insert i Z).card = (insert j Z).card := by simp [ii,hj]
  obtain ⟨c,t,w,small⟩ := h.split_pivot p' jj z
  have eq := h.eq
  have rk := h.rank_eq p (card_insert_of_notMem hi)
  rw [← card_insert_of_notMem hi] at eq
  have r := square p hi hj (z ▸ w : Tight _ (insert i Z).card t) x eq rk sm (by omega)
  have all : leading (cut F j a (cut F i b f)) Z = 0 := by
    rcases (show a = c ∨ a = !c by cases a <;> cases c <;> simp) with e|e
    · exact e.symm ▸ r
    rw [e,← leading_swap (branch_pivot p hi b) hj]
    exact r
  let V := residualSpace (cut F j a (cut F i b f)) Z
  have sub : V ≤ level V Z.card :=
    (Submodule.eq_of_le_of_finrank_le (level_le V Z.card)
      (Nat.sub_eq_zero_iff_le.mp all)).ge
  rw [card_insert_of_notMem hj,Nat.add_sub_cancel]
  apply (sub.trans inf_le_right)
  unfold V
  rw [← residual_cut (branch_pivot p hi b) hj]
  exact ⟨_,hu,rfl⟩

theorem Silent.predictor (d : Silent f Y) (p : Pivot f Y) (hu : u ∈ residualSpace f Y)
    (i : ι) : Vanishes (u * predict f Y i) (Y.card-1) := by
  obtain ⟨a,b,e⟩ := p.predict_linear i
  have w (x) : (u * predict f Y i) x = u x * a + ∑ j ∈ Y, cut F j true u x * b j := by
    rw [Pi.mul_apply,predict_eq (show x ∩ Y = _ from rfl),e,mul_add,mul_sum]
    congr 1
    rw [inter_comm,← filter_mem_eq_inter, sum_filter]
    exact sum_congr rfl fun j _ => by simp [cut_apply,onSide,ite_mul]
  intro S hs
  unfold face
  simp_rw [w]
  rw [sum_add_distrib,← sum_mul,sum_comm (s := univ.filter fun x : Finset ι => x ∩ S = ∅)]
  change face u S ∅ * a + _ = 0
  rw [show face u S ∅ = 0 from (full f Y).order p hu S hs,zero_mul,zero_add]
  exact sum_eq_zero fun j hj => by
    rw [← sum_mul,show (∑ x : Finset ι with x ∩ S = ∅,cut F j true u x) = 0 from
      d u hu j hj true S hs,zero_mul]

theorem Silent.repeat_bit (d : Silent f Y) (p : Pivot f Y) (i j : ι) :
    Vanishes (residual f Y i * bit F i * bit F j) (Y.card-1-1) := by
  have a (k) : residual f Y k ∈ residualSpace f Y := ⟨_,p.centered_bit k,rfl⟩
  have e := (d.predictor p (a i) j).mul_bit i
  have v := (d.predictor p (a j) i).mul_bit i
  have l := (p.residual_order j).mul_bit i
  convert (e.sub v).sub (l.scale (-1)) using 1
  funext x
  simp only [Pi.mul_apply,residual]
  have z : bit F i x * bit F i x = bit F i x := by rcases bit_eq_zero_or_one F i x with h|h <;> simp [h]
  linear_combination f x * (bit F j x - predict f Y j x) * z

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
