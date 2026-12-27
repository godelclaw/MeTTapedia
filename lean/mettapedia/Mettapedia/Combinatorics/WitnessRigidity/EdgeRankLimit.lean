import Mettapedia.Combinatorics.WitnessRigidity.EdgeRankSign

/-!
# Edge expansions whose sums specialize after cancellation of poles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
open Matrix Finset EdgePacking
open scoped Classical

variable {K F R W X : Type*} [Field K] [Field F] [CommRing R]
  [Fintype W] [Fintype X]
variable {V T : Type*} [Fintype V] [Fintype T]

/-- Only the combined values have to descend to the common ring R.
Individual weights and coefficients can lie anywhere in the field F. -/
def Limit (g : R →+* F) (f : R →+* K) (target : Equiv.Perm V → K)
    (u : T → V → V → F) (c : T → F) :=
  ∃ a : Equiv.Perm V → R, (∀ p, f (a p) = target p) ∧ Expansion (g ∘ a) u c

variable {g : R →+* F} {f : R →+* K} {u : T → V → V → F} {c : T → F}

theorem Limit.rank (A : W → X → Equiv.Perm V) (inj : Function.Injective g)
    {target : Equiv.Perm V → K} (h : Limit g f target u c) :
    (test A target).rank ≤ Fintype.card T * (test A (product (indet F))).rank := by
  obtain ⟨a,ok,rep⟩ := h
  have eq : test A target = (test A a).map f := by
    ext w x
    exact (ok (A w x)).symm
  rw [eq]
  exact (specialize _ f g inj).trans (rep.rank A)

theorem exact_limit {u : T → V → V → K} {c : T → K} {target : Equiv.Perm V → K}
    (h : Expansion target u c) :
    Limit (RingHom.id K) (RingHom.id K) target u c :=
  ⟨target,fun _ => rfl,h⟩

theorem Limit.lower {k n : ℕ} {u : T → Fin n → Fin n → F}
    (inj : Function.Injective g) (odd : (2 : K) ≠ 0)
    (h : Limit g f (signValue K) u c) (room : Fits k n) :
    3^k ≤ Fintype.card T * 2^k := by
  obtain ⟨P,shape⟩ := room
  have le := h.rank P.board inj
  have eq : (test P.board (product (indet F))).rank = 4^k := by
    exact (P.edges_rank (indet F) shape indet_regular).trans (by rw [Fintype.card_fin])
  rw [eq,signed_rank P odd,Fintype.card_fin] at le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ k by positivity)
  rw [← mul_pow,mul_assoc,← mul_pow]
  exact le

theorem Expansion.lower {k n : ℕ} {u : T → Fin n → Fin n → K} {c : T → K}
    (odd : (2 : K) ≠ 0) (h : Expansion (signValue K) u c) (room : Fits k n) :
    3^k ≤ Fintype.card T * 2^k :=
  (exact_limit h).lower Function.injective_id odd room

end Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
