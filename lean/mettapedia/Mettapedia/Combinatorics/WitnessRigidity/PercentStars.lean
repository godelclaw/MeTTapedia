import Mettapedia.Combinatorics.WitnessRigidity.PercentCenters

/-!
# Charging only shared centers with at least two active neighbors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section

variable {I B : Type*} {G : I → I → Prop} {x y z : Bits I} {i j : I}
variable {U F : Finset I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ}
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I} {h r e f : ℕ}
variable [Fintype B] [Fintype I]

variable {P : Bits I → Prop}

def decay : ℝ := 1 - (1 - 3/4) * (1/180) * (1/180)

theorem arm_saving_on (hc : Corners G d P) (hs : Across G side) (hn : a ≠ c)
    (hm : Law G (fixedSide G side t (outside d a c) z) z 179 m)
    (hP : ∀ x, P x → ArmProfile G d a c side t h r e f x) :
    (bulk m P)^3 * (3/4)^f ≤ (armCost r e)^2 * decay^h := by
  let U := outside d a c z
  have ha (x) (hx : keep m P x ≠ 0) : Agrees z x U :=
    fun i hi => (hm.support (kept hx).1).2 _ (fixed_contains _ _ _ _ _ hi)
  have ho (x) (hx : keep m P x ≠ 0) : U = outside d a c x :=
    (stable_out _ _ _ _ _ (ha x hx)).symm
  have cell : Cell (fun _ _ => False) d a c U z (keep m P) :=
    ⟨fun _ _ _ _ he => he.elim,keep_pos hm.pos P,fun x hx => (hP _ (kept hx).2).pass,ha,
      fun x hx => (ho x hx).symm.subset⟩
  have hi := hm.product (fun _ hj => fixed_unblocked hs hj)
  have hp := cell.slice.independent hm.toDistribution (keep_le hm.pos P)
    (deterministic _ ha) (deterministic _ ha)
    (show 0 < armCost r e by unfold armCost; positivity) hi (by
      intro x hx
      have hh := hP _ (kept hx).2
      rw [read_overlap (ha x hx) (ho x hx),← hh.active,← hh.live]
      exact arm_price hm (kept hx).1 hs (stable_out _ _ _) _)
  have hd : 0 < decay := by norm_num [decay]
  rw [← le_div_iff₀ (by positivity : 0 < (3/4:ℝ)^f),mul_div_assoc]
  apply cell.slice.density hp (by positivity)
  intro x hx
  obtain ⟨u,v,k,hg,hk,ht⟩ := (hP x (kept hx).2).stars
  refine ⟨fun y => m y * (3/4) ^ count u v y / (3/4)^f,fun y => ?_,?_,?_⟩
  · have := hm.pos y
    positivity
  · intro y hy
    have hu := (centers_on cell hc (fun _ h => (kept h).2) hs hm.sym hn hx
      (ho x hx) (ho y hy.1) hg hk ht hy).trans
      (hP _ (kept hy.1).2).centers
    rw [le_div_iff₀ (by positivity : 0 < (3/4:ℝ)^f)]
    exact mul_le_mul (keep_le hm.pos P y)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu) (by positivity) (hm.pos y)
  · simp only [div_eq_mul_inv,← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have ht' (i : I) (hn : i ∉ outside d a c x) (h₁ : side i = t) (h₂ : Clear G x i) :
        Fresh m i (1/180) := by
      have he := fixed_stable hs t (stable_out d a c) z x (hm.support (kept hx).1).2
      have hh := hi i
      rwa [← he,intensity,ite_eq_right (free_iff.mpr ⟨hn,h₁,h₂⟩)] at hh
    have hh (j) : Fresh m (u j) (1/180) ∧ Fresh m (v j) (1/180) :=
      ⟨ht' _ ((ht j).left.out _) (ht j).colorL (ht j).freeL,
       ht' _ ((ht j).right.out' _) (ht j).colorR (ht j).freeR⟩
    simp_rw [counts]
    exact (hg.moment hm.toDistribution hh (3/4) univ).trans_le
      (by rw [card_univ,Fintype.card_fin]; exact le_rfl)

theorem arm_bulk_on (hc : Corners G d P) (hs : Across G side) (hl : ∀ i j, G i j → G j i)
    (hn : a ≠ c) (hP : ∀ x, P x → ArmProfile G d a c side t h r e f x)
    (hb : 0 < bulk (source G) P) :
    (bulk (source G) P)^3 * (3/4)^f ≤ (armCost r e)^2 * decay^h := by
  have hm := source_law hl (fun i hh => hs i i hh rfl)
  obtain ⟨z,m,_,_,hp,hq⟩ := hm.pin (fixed_stable hs t (stable_out d a c))
    (fun _ => empty_subset _) hb
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hq 3) (by positivity))
    (arm_saving_on hc hs hn hp hP)

theorem arm_saving (hc : Correct G d) (hs : Across G side) (hn : a ≠ c)
    (hm : Law G (fixedSide G side t (outside d a c) z) z 179 m)
    (hP : ∀ x, P x → ArmProfile G d a c side t h r e f x) :
    (bulk m P)^3 * (3/4)^f ≤ (armCost r e)^2 * decay^h :=
  arm_saving_on (corners hc _) hs hn hm hP

theorem arm_bulk (hc : Correct G d) (hs : Across G side) (hl : ∀ i j, G i j → G j i)
    (hn : a ≠ c) (hP : ∀ x, P x → ArmProfile G d a c side t h r e f x)
    (hb : 0 < bulk (source G) P) :
    (bulk (source G) P)^3 * (3/4)^f ≤ (armCost r e)^2 * decay^h :=
  arm_bulk_on (corners hc _) hs hl hn hP hb

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
