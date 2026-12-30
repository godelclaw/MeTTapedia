import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDual

/-!
# A maximizing pair and a common supporting inequality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

variable {v w l : I → ℝ} {i j : I} {t z : ℝ}

def charge (v w : I → ℝ) (i j : I) := -v j * w i + v i * w j

def Opposes (v : I → ℝ) (i j : I) := 0 < v i ∧ v j < 0

def Hits (v w l : I → ℝ) (t z : ℝ) (i : I) := w i = t * v i + z * l i

theorem charged (h : Opposes v i j) (hl : ∀ i, 0 < l i) : 0 < charge v l i j :=
  add_pos (mul_pos (neg_pos.mpr h.2) (hl i)) (mul_pos h.1 (hl j))

theorem face [Finite I] (hl : ∀ i, 0 < l i) (hs : Single v w) (hf : ¬ Certified v w) :
    ∃ t z : ℝ, 0 < z ∧ (∀ i, w i ≤ t*v i + z*l i) ∧
      ∃ i j, Opposes v i j ∧ Hits v w l t z i ∧ Hits v w l t z j := by
  let _ := Fintype.ofFinite I
  let A := univ.filter (fun y : I × I => Opposes v y.1 y.2)
  let r (y : I × I) := charge v w y.1 y.2 / charge v l y.1 y.2
  obtain ⟨a,b,ha,hb,hp⟩ : ∃ a b, 0 < v a ∧ v b < 0 ∧ 0 < charge v w a b := by
    by_contra! h
    exact hf ⟨hs,h⟩
  have ha' : (a,b) ∈ A := mem_filter.mpr ⟨mem_univ _,ha,hb⟩
  obtain ⟨⟨i,j⟩,hij,hm⟩ := exists_max_image A r ⟨_,ha'⟩
  have ho : Opposes v i j := (mem_filter.mp hij).2
  let z := r (i,j)
  have hz : 0 < z :=
    lt_of_lt_of_le (div_pos hp (charged (show Opposes v a b from ⟨ha,hb⟩) hl)) (hm _ ha')
  let u (x) := w x - z*l x
  have hu : Certified v u := by
    constructor
    · exact fun x hx => sub_nonpos.mpr ((hs x hx).trans (mul_pos hz (hl x)).le)
    intro x y hx hy
    have hh : charge v w x y / charge v l x y ≤ z :=
      hm (x,y) (mem_filter.mpr ⟨mem_univ _,hx,hy⟩)
    have he := (div_le_iff₀ (charged (show Opposes v x y from ⟨hx,hy⟩) hl)).mp hh
    unfold charge at he
    unfold u
    linarith
  obtain ⟨t,_,ht⟩ := hu.bound
  have he (x) : w x ≤ t*v x + z*l x := sub_le_iff_le_add.mp (ht x)
  have hh : z * charge v l i j = charge v w i j := div_mul_cancel₀ _ (charged ho hl).ne'
  unfold charge at hh
  refine ⟨t,z,hz,he,i,j,ho,le_antisymm (he i) ?_,le_antisymm (he j) ?_⟩
  · apply le_of_mul_le_mul_left _ (neg_pos.mpr ho.2)
    linarith [mul_le_mul_of_nonneg_left (he j) ho.1.le]
  apply le_of_mul_le_mul_left _ ho.1
  linarith [mul_le_mul_of_nonneg_left (he i) (neg_pos.mpr ho.2).le]

theorem win (ho : Opposes v i j) (hl : ∀ i, 0 < l i) (hz : 0 < z)
    (hi : Hits v w l t z i) (hj : Hits v w l t z j) : 0 < charge v w i j := by
  unfold Hits at hi hj
  have hh := mul_pos hz (charged ho hl)
  unfold charge at *
  rw [hi,hj]
  linarith

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
