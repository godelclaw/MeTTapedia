import Mettapedia.Combinatorics.WitnessRigidity.CrossReadSavings
import Mettapedia.Combinatorics.WitnessRigidity.GapMass

/-!
# The price of an imperfect cut in the matching and star tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B} {g : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B]
variable {u v c : Bits I → J → I} {t C : ℝ} {D k : ℕ}

theorem Safe.edge_mass {W : I → I → Prop} (h : Safe edge g L R E)
    (sl : Slice W L R E p s w)
    (hc : Costed p s w C) (hs : Separate L R E)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (ht : 0 ≤ t)
    (hmat : ∀ x, w x ≠ 0 → Matching edge L R (p x) (s x) (u x) (v x) ∧
      ∀ j, Reversible m (u x j) (v x j) t)
    (hd : 0 < D) (hn : Fintype.card I ≤ 2*D*k) (hg : 8*D*g ≤ k) :
    (∑ x, w x)^3 ≤ C ^ 2 * (2^(2*k) * t ^ Fintype.card J) := by
  apply sl.density hc (by positivity)
  intro x hx
  refine ⟨fun y => if Partners E p s w x y then w y else 0,?_,?_,?_⟩
  · intro y
    dsimp only
    split
    · exact sl.pos _
    · exact le_rfl
  · intro y hy
    simp [hy]
  · exact h.partner_mass hs sl.follow (hmat x hx).1 (hmat x hx).2 ht hm hw sl.pos hd hn hg

theorem Safe.edge_savings {W : I → I → Prop} {U : Type*} [Fintype U] {l r : U → I}
    {e : ℕ} (h : Safe edge g L R E) (sl : Slice W L R E p s w)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (hp : Determines L p w) (hs : Determines R s w) (ha : Separate L R E)
    (ht : 0 ≤ t) (hd' : Pairs l r) (he : ∀ j, Isolated m (l j) (r j) t)
    (hf : ∀ x, w x ≠ 0 → FrozenOff m x (L.reads (p x) ∪ R.reads (s x)) univ l r)
    (ht' : t ≤ 1)
    (hc : ∀ x, w x ≠ 0 → (activeEdges l r x (L.reads (p x)) (R.reads (s x))).card ≤ e)
    (hmat : ∀ x, w x ≠ 0 → Matching edge L R (p x) (s x) (u x) (v x) ∧
      ∀ j, Link l r (u x j) (v x j))
    (hd : 0 < D) (hn : Fintype.card I ≤ 2*D*k) (hg : 8*D*g ≤ k) :
    (∑ x, w x)^3 * (1 + t) ^ Fintype.card J ≤ 2^(2*k) * (1 + t) ^ (2*e) := by
  rw [← le_div_iff₀ (by positivity : 0 < (1+t)^Fintype.card J),div_eq_mul_inv,← inv_pow,
    Nat.mul_comm 2 e,pow_mul (1+t),mul_comm (2^(2*k) : ℝ),mul_assoc]
  apply h.edge_mass sl _ ha hm hw (by positivity) _ hd hn hg (u := u) (v := v)
  · apply sl.price hm hw hp hs (by positivity)
    intro x hx
    have hu := ((sl.pos x).lt_of_ne (Ne.symm hx)).trans_le (hw x)
    rw [Ratio,hd'.likelihood hm he (hf x hx) hu.ne' ht (ha (sl.active x hx))]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (cyl_pos hm _ _) (cyl_pos hm _ _))
    exact (active_bound ht ht' _ _ _ _ _).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+t) (hc x hx))
  · intro x hx
    refine ⟨(hmat x hx).1,fun j => ?_⟩
    obtain ⟨i,hi⟩ := (hmat x hx).2 j
    have hv := reversible hm (he i) (hd'.2.2 i i)
    rcases hi with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [← ha,← hb]
      exact hv.1
    · rw [← ha,← hb]
      exact hv.2

theorem Safe.star_mass {W : I → I → Prop} {r : ℕ} {a₀ : I → ℝ} {q : ℝ}
    (h : Safe edge g L R E) (sl : Slice W L R E p s w)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (hp : Determines L p w) (hs : Determines R s w)
    (hi : Independent m a₀) (hc : 0 < C)
    (hc' : ∀ x, w x ≠ 0 →
      1 ≤ C * ∏ i ∈ L.reads (p x) ∩ R.reads (s x), matchProb a₀ x i)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : 0 < q) (hl : q ≤ 1)
    (hr : ∀ x, w x ≠ 0 → (Overlaps L R (p x) (s x)).card ≤ r)
    (ha : ∀ x, w x ≠ 0 → Function.Injective (c x) ∧
      ∀ j, SkippedStar edge L R (p x) (s x) (u x j) (v x j) (c x j))
    (hf : ∀ x, w x ≠ 0 → Pairs (u x) (v x) ∧
      ∀ j, a₀ (u x j) = t ∧ a₀ (v x j) = t) :
    (∑ x, w x)^3 * q ^ (r+2*g) ≤ C ^ 2 * (1 - (1 - q) * t * t) ^ Fintype.card J := by
  have hn : 0 ≤ 1 - (1 - q) * t * t := by
    have hh := mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by linarith) ht
    have hh' := mul_le_mul_of_nonneg_right hh ht
    nlinarith
  rw [← le_div_iff₀ (by positivity : 0 < q ^ (r+2*g)),mul_div_assoc]
  apply sl.density (sl.independent hm hw hp hs hc hi hc') (by positivity)
  intro x hx
  refine ⟨fun y => m y * q ^ count (u x) (v x) y / q ^ (r+2*g),fun y => ?_,?_,?_⟩
  · have := hm.pos y
    positivity
  · intro y hy
    have hu := (h.stars hy.2 (sl.follow y hy.1) (ha x hx).1 (ha x hx).2).trans
      (Nat.add_le_add_right (hr _ hy.1) _)
    rw [le_div_iff₀ (by positivity : 0 < q ^ (r+2*g))]
    exact mul_le_mul (hw y) (pow_le_pow_of_le_one hq.le hl hu)
      (by positivity) (hm.pos y)
  · simp only [div_eq_mul_inv,← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hh (j) : Fresh m (u x j) t ∧ Fresh m (v x j) t := by
      constructor
      · rw [← ((hf x hx).2 j).1]; exact hi _
      · rw [← ((hf x hx).2 j).2]; exact hi _
    simp_rw [counts]
    exact ((hf x hx).1.moment hm hh q univ).trans_le (by rw [card_univ])

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
