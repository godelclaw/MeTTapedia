import Mettapedia.Combinatorics.WitnessRigidity.ClashCount

/-!
# Giving a rank certificate also to unrestricted collisions

Unrestricted collisions may occur entirely among invalid inputs.
Requiring every realized direction to occur at a legal point suffices,
as does a rank bound directly on its polar.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette

variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  {P : Input I → Y} {d : Vec I}

def Large (q : Quadratic P) := ∀ p d, P p = P (p + rise d) → supportSize d ≤ rankAt q d

def Realized (P : Input I → Y) := ∀ p d, P p = P (p + rise d) →
  ∃ b, Valid b.1 b.2 ∧ P b = P (b + rise d)

omit [DecidableEq I] in
theorem large (q : Quadratic P) (s : Agrees P) (a : Realized P) : Large q := by
  intro p d g
  obtain ⟨b,v,k⟩ := a _ _ g
  exact certificate q s v k

omit [Fintype I] [DecidableEq I] in
theorem affine_second (q : Quadratic P)
    (a : ∀ d e, polar P (rise d) (rise e) = 0) : Realized P := by
  intro p d g
  have v := translate q g (rise (-p.2)) (a ..)
  exact ⟨_,by simp [rise,Valid],v⟩

omit [Fintype I] [DecidableEq I] in
theorem movable (q : Quadratic P)
    (a : ∀ d (b : Input I), ∃ t : Input I, Signs (b.1 + t.1) ∧ polar P (rise d) t = 0) : Realized P := by
  intro p d g
  obtain ⟨u,v,k⟩ := a d p
  exact ⟨p+u,signs_valid v (p.2+u.2),translate q g u k⟩

theorem ambient_count [DecidableEq Y] (q : Quadratic P) (a : Large q) (d : Vec I) :
    3^supportSize d * overlap P id d ≤ 3^Fintype.card I * 3^Fintype.card I := by
  classical
  let T : Finset (Input I) := {p | P p = P (p+rise d)}
  by_cases n : T.Nonempty
  · obtain ⟨b,g⟩ := n
    have e (x : T) : P x.val = P (x.val + rise d) := (mem_filter.mp x.property).2
    let H := q.lin (rise d)
    let f (x : T) : H.ker := ⟨x.val-b,LinearMap.mem_ker.mpr
      (by rw [map_sub]; exact sub_eq_zero.mpr (same q (e x) (e ⟨b,g⟩)))⟩
    have inj : Function.Injective f :=
      fun x y h => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))
    have cap := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe,Energy.pow_card] at cap
    have v := H.finrank_range_add_finrank_ker
    rw [finrank_prod,show finrank F (Vec I) = Fintype.card I from finrank_pi _] at v
    have r : supportSize d ≤ finrank F H.range := a _ _ (e ⟨b,g⟩)
    apply (Nat.mul_le_mul_left _ cap).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change _ * T.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp n]
  simp

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
