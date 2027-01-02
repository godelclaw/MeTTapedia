import Mettapedia.Combinatorics.WitnessRigidity.CrossReadEdgeBound

/-!
# Charging only active split edges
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

def activeEdges (u v : D → I) (x : Bits I) (S T : Finset I) :=
  univ.filter (fun k => divided S T (u k) (v k) ∧ (x (u k) || x (v k)) = true)

omit [Fintype I] [Fintype A] [Fintype B] [Fintype J] in
theorem active_bound (ht : 0 ≤ t) (ht' : t ≤ 1) (u v : D → I)
    (x : Bits I) (S T : Finset I) :
    (∏ k, factor t x (u k) (v k) S T) ≤ (1 + t) ^ (activeEdges u v x S T).card := by
  rw [← prod_const,activeEdges,prod_filter]
  apply prod_le_prod₀ (fun _ _ => factor_pos ht ht' _ _ _ _ _)
  intro k _
  by_cases h : divided S T (u k) (v k)
  · by_cases g : (x (u k) || x (v k)) = true
    · simp [factor,h,g]
    · simp [factor,h,g,sq_nonneg]
  · simp [factor,h]

theorem Slice.savings (h : Slice edge L R E p s w)
    (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (hp : Determines L p w) (hs : Determines R s w) (hd : Separate L R E)
    (ht : 0 ≤ t) (hd' : Pairs u v) (he : ∀ k, Isolated m (u k) (v k) t)
    (hf : ∀ x, w x ≠ 0 → FrozenOff m x (L.reads (p x) ∪ R.reads (s x)) univ u v)
    (ht' : t ≤ 1) (r : ℕ)
    (hc : ∀ x, w x ≠ 0 → (activeEdges u v x (L.reads (p x)) (R.reads (s x))).card ≤ r)
    (hmat : ∀ x, w x ≠ 0 → Matching edge L R (p x) (s x) (a₁ x) (b₁ x) ∧
      ∀ j, Link u v (a₁ x j) (b₁ x j)) :
    (∑ x, w x)^3 * (1 + t) ^ Fintype.card J ≤ (1 + t) ^ (2 * r) := by
  rw [Nat.mul_comm,pow_mul]
  apply h.edgeBound hm hw hp hs hd ht hd' he hf (by positivity) _ hmat
  intro x hx
  exact (active_bound ht ht' _ _ _ _ _).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + t) (hc _ hx))

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
