import MettapediaFourColor.StraightPoleHingeSeven

/-!
# A larger neighbour can absorb a transfer

A receipt from a seven needs a pentagon immediately beside it.
At an eight, consecutive sites therefore cost at most five between
them. From degree nine onwards one bound per site suffices.
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

def premium (G : SimpleGraph W) [G.LocallyFinite] (p h : W) :=
  if G.degree p = 5 ∧ 8 ≤ G.degree h then min 4 (G.degree h - 6) else 0

def income (G : SimpleGraph W) [G.LocallyFinite] (h p : W) :=
  slot G h p + (premium G p h : ℤ)

def budget (G : SimpleGraph W) [G.LocallyFinite] (h : W) :=
  ∑ p ∈ G.neighborFinset h, income G h p

def spare (n : ℕ) := if n = 9 then 3 else 6 * (n - 10)

theorem big (d : 8 ≤ G.degree h) :
    income G h p = if G.degree p = 5 then ((min 4 (G.degree h - 6) : ℕ) : ℤ)
      else (send G p h : ℤ) := by
  have n : G.degree h ≠ 7 := by omega
  by_cases e : G.degree p = 5
  · simp [income, slot, invoice, send, premium, d, e, n]
  have x : send G h p = 0 := by simp [send, n]
  simp [income, slot, invoice, premium, e, x]

theorem big_limit (d : 8 ≤ G.degree h) :
    income G h p ≤ (max 3 (min 4 (G.degree h - 6)) : ℕ) := by
  rw [big d]
  have := send_le (G := G) (h := p) (g := h)
  split <;> omega

theorem nine_plus (d : 9 ≤ G.degree h) :
    budget G h + spare (G.degree h) + 60 ≤ 10 * (G.degree h : ℤ) := by
  have c := Finset.sum_le_sum (s := G.neighborFinset h)
    fun p _ => big_limit (p := p) (by omega : 8 ≤ G.degree h)
  rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul] at c
  unfold budget spare
  by_cases e : G.degree h = 9
  · rw [e] at c ⊢
    norm_num at c ⊢
    omega
  rw [show max 3 (min 4 (G.degree h - 6)) = 4 by omega] at c
  rw [ite_eq_right e]
  omega

variable [Finite W]
include geo

theorem beside {n : ℕ} [NeZero n] {r : Fin n → W} (row : RimAt R h r) (i : Fin n)
    (e : send G (r i) h ≠ 0) : G.degree (r (i + 1)) = 5 := by
  let _ := Fintype.ofFinite W
  obtain ⟨_, _, ab, x, y, _, ax, bx, ay, by', ne, _, _, dx, dy, _⟩ :=
    send_push (row.spoke i).symm e
  rcases two_facets geo ab ax bx ay by' ne (row.edge geo.triangular i)
    (row.spoke (i + 1)) with t | t
  · exact t.symm ▸ dx
  exact t.symm ▸ dy

theorem across_eight (d : G.degree h = 8) {r : Fin 8 → W} (row : RimAt R h r) (i : Fin 8) :
    income G h (r i) + income G h (r (i + 1)) ≤ 5 := by
  have s := big_limit (p := r (i + 1)) d.ge
  by_cases e : G.degree (r i) = 5
  · rw [big d.ge, ite_eq_left e]
    omega
  rw [big d.ge, ite_eq_right e]
  by_cases n : send G (r i) h = 0
  · omega
  have x := send_le (G := G) (h := r i) (g := h)
  rw [big d.ge, ite_eq_left (Hinge.beside geo row i n)]
  omega

theorem eight (d : G.degree h = 8) : budget G h ≤ 20 := by
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo d hp
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ => across_eight geo d row i
  have turn : (∑ i, income G h (r (i + 1))) = ∑ i, income G h (r i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 8)) (fun i => income G h (r i))
  rw [Finset.sum_add_distrib, turn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at t
  have eq : budget G h = ∑ i, income G h (r i) := by
    symm
    apply Finset.sum_bij (fun i _ => r i)
    · exact fun i _ => (G.mem_neighborFinset _ _).mpr (row.spoke i)
    · exact fun _ _ _ _ e => row.dist e
    · intro y hy
      obtain ⟨i, e⟩ := row.covers ((G.mem_neighborFinset _ _).mp hy)
      exact ⟨i, Finset.mem_univ _, e⟩
    exact fun _ _ => rfl
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge
