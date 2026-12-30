import Mettapedia.Combinatorics.WitnessRigidity.PercentReleased

/-!
# A matching estimate with overlaps on the residual product
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass RereadGap
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}
variable {i j : I} {S T : Finset I}
variable {D : Type*} [Fintype D] {l d : D → I} [Fintype I] [Fintype J] {e : ℕ}

variable [Fintype A] [Fintype B]

/-- Every residual edge has three possible configurations. Repetitions
on empty edges and crossings on occupied edges are priced separately. -/
theorem savings_on {F : Bits I → I → I → Prop} (h : Slice edge L R E p s w)
    (hloc : ∀ x, w x ≠ 0 → Sound (F x) L R (around E (p x) (s x)))
    (hu : ∀ ⦃a b⦄, E a b → ∃ x, w x ≠ 0 ∧ p x = a ∧ s x = b)
    (hm : Distribution m) (hw : ∀ x, w x ≤ m x)
    (hp : Determines L p w) (hs : Determines R s w)
    (ht : 0 ≤ t) (hl : t < 1) (hd : Pairs l d) (he : ∀ k, Isolated m (l k) (d k) t)
    (hf : ∀ x, w x ≠ 0 → FrozenOff m x (L.reads (p x) ∪ R.reads (s x)) univ l d)
    (hb : ∀ x, w x ≠ 0 → Bounds l d (L.reads (p x)) (R.reads (s x)) x r e)
    (ha : ∀ x, w x ≠ 0 → ∃ u v : J → I, Matching (F x) L R (p x) (s x) u v ∧
      (∀ j, x (u j) = false ∧ x (v j) = false) ∧ ∀ j, Link l d (u j) (v j)) :
    (∑ x, w x)^3 * (1+t)^Fintype.card J * (1-t)^(4*r) ≤ (1+t)^(2*e) := by
  have hn := sub_pos.mpr hl
  have hc : Costed p s w ((1+t)^e / (1-t)^r) := by
    refine h.price hm hw hp hs (by positivity) ?_
    intro x hx
    have hg := ((h.pos x).lt_of_ne (Ne.symm hx)).trans_le (hw x)
    exact (hb x hx).ratio hm hg.ne' ht hl hd he (hf x hx)
  rw [show 4*r = 2*r+2*r by omega,pow_add,← mul_assoc,← le_div_iff₀
    (by positivity : 0 < (1-t)^(2*r)),Nat.mul_comm 2 e,Nat.mul_comm 2 r,
    pow_mul,pow_mul,← div_pow,← pow_mul (1-t),Nat.mul_comm r 2]
  apply density_on (J := J) h hloc hc hm hw hp hs ht hl
  intro x hx
  obtain ⟨u,v,hh,hq,hk⟩ := ha x hx
  refine ⟨u,v,hh,hq,guard_of_bounds (e := e) hh.separate hk ?_,?_,?_⟩
  · intro a b hab
    obtain ⟨y,hy,rfl,rfl⟩ := hu hab
    exact ⟨y,(h.follow y hy).1,(h.follow y hy).2,hb y hy⟩
  · intro j
    obtain ⟨k,hk⟩ := hk j
    have hz := zero_extension hm (he k) ht hl.le
    rcases hk with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [← h₁,← h₂]
    · exact hz
    · exact zero_symm hz
  · intro j
    obtain ⟨k,hk⟩ := hk j
    have hz := RereadGap.reversible hm (he k) (hd.2.2 k k)
    rcases hk with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [← h₁,← h₂]
    · exact hz.1
    · exact hz.2

theorem savings (h : Slice edge L R E p s w)
    (hu : ∀ ⦃a b⦄, E a b → ∃ x, w x ≠ 0 ∧ p x = a ∧ s x = b)
    (hm : Distribution m) (hw : ∀ x, w x ≤ m x)
    (hp : Determines L p w) (hs : Determines R s w)
    (ht : 0 ≤ t) (hl : t < 1) (hd : Pairs l d) (he : ∀ k, Isolated m (l k) (d k) t)
    (hf : ∀ x, w x ≠ 0 → FrozenOff m x (L.reads (p x) ∪ R.reads (s x)) univ l d)
    (hb : ∀ x, w x ≠ 0 → Bounds l d (L.reads (p x)) (R.reads (s x)) x r e)
    (ha : ∀ x, w x ≠ 0 → ∃ u v : J → I, Matching edge L R (p x) (s x) u v ∧
      (∀ j, x (u j) = false ∧ x (v j) = false) ∧ ∀ j, Link l d (u j) (v j)) :
    (∑ x, w x)^3 * (1+t)^Fintype.card J * (1-t)^(4*r) ≤ (1+t)^(2*e) :=
  savings_on (F := fun _ => edge) h (fun _ _ => around.sound h.toSound _ _) hu hm hw hp hs ht hl hd he hf hb ha

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
