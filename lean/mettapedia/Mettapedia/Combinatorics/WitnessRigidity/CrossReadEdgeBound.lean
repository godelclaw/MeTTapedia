import Mettapedia.Combinatorics.WitnessRigidity.CrossReadEdgeProduct

/-!
# Adaptive probes on a product of isolated edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}
variable {p : Bits I → A} {s : Bits I → B} {w : Bits I → ℝ}
variable [Fintype I] [Fintype A] [Fintype B] {C : ℝ}
variable {m : Bits I → ℝ} {S T : Finset I}
variable {D J : Type*} [Fintype D] [Fintype J] {u v : D → I}
variable {t : ℝ} {a₁ b₁ : Bits I → J → I}

def Link (u v : D → I) (i j : I) := ∃ k, (u k = i ∧ v k = j) ∨ (u k = j ∧ v k = i)

omit [Fintype A] [Fintype B] [Fintype D] [Fintype J] in
theorem Link.chances (h : Link u v i j) (hp : Pairs u v)
    (he : ∀ k, Isolated m (u k) (v k) t) :
    Chance m i j (1 + t)⁻¹ ∧ Chance m j i (1 + t)⁻¹ := by
  obtain ⟨k,hk⟩ := h
  have hh := (he k).chances (hp.2.2 k k)
  rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hh
  · exact hh.symm

theorem Slice.edgeBound (h : Slice edge L R E p s w)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (hp : Determines L p w) (hs : Determines R s w) (hd : Separate L R E)
    (ht : 0 ≤ t) (hd' : Pairs u v) (he : ∀ k, Isolated m (u k) (v k) t)
    (hf : ∀ x, w x ≠ 0 → FrozenOff m x (L.reads (p x) ∪ R.reads (s x)) univ u v)
    (hc : 0 < C)
    (hc' : ∀ x, w x ≠ 0 →
      ∏ k, factor t x (u k) (v k) (L.reads (p x)) (R.reads (s x)) ≤ C)
    (hmat : ∀ x, w x ≠ 0 → Matching edge L R (p x) (s x) (a₁ x) (b₁ x) ∧
      ∀ j, Link u v (a₁ x j) (b₁ x j)) :
    (∑ x, w x)^3 * (1 + t) ^ Fintype.card J ≤ C ^ 2 := by
  rw [← le_div_iff₀ (by positivity : 0 < (1 + t) ^ Fintype.card J),div_eq_mul_inv,← inv_pow]
  apply h.matching (u := a₁) (v := b₁) _ hd hm hw (by positivity)
  · intro x hx
    exact ⟨(hmat x hx).1,fun j => ((hmat x hx).2 j).chances hd' he⟩
  · apply h.price hm hw hp hs hc
    intro x hx
    have hg : 0 < m x := lt_of_lt_of_le ((h.pos x).lt_of_ne (Ne.symm hx)) (hw x)
    rw [Ratio,hd'.likelihood hm he (hf x hx) hg.ne' ht (hd (h.active x hx))]
    exact mul_le_mul_of_nonneg_right (hc' x hx) (mul_nonneg (cyl_pos hm _ _) (cyl_pos hm _ _))

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
