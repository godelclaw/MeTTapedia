import MettapediaFourColor.PairedSigns
import MettapediaFourColor.CylinderDegrees

/-!
# A limit on the number of opposite pairs

Every shared edge uses both signs at each end. At degree five the
minority sign occurs exactly once. On a capped antiprism, counting
the two rims and then the poles forces at least the width in unpaired
triangles, for every choice of pairing and every legal signing.
-/
namespace FourColor.PairedCapacity

open Mettapedia.GraphTheory.FourColor
open SphericalTurns EulerianSphere PairedSigns CylinderDarts
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (base : I → R.D) (solo : J → R.D)
  [Fintype I] [Fintype J] {s : R.D → K}

def mark (a x : K) : ℕ := if x = a then 1 else 0

def count (s : R.D → K) (a : K) (v : V) := ∑ d ∈ R.dartsAt v, mark a (s d)

private theorem counts (h : Signing R s) (v : V) :
    count R s 1 v + count R s (-1) v = degree R v ∧
    (count R s 1 v : K) = (count R s (-1) v : K) := by
  have polar : ∀ x : K, x ≠ 0 → mark 1 x + mark (-1) x = 1 ∧
      (mark 1 x : K) - mark (-1) x = x := by decide +kernel
  constructor
  · unfold count
    rw [← Finset.sum_add_distrib]
    simp only [fun d => (polar _ (h.nonzero d)).1, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  · unfold count
    rw [← sub_eq_zero, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simp_rw [fun d => (polar _ (h.nonzero d)).2]
    exact h.vertex v

def atBase (v : V) := ∑ i, ends R (base i) v

variable (partition : Function.Bijective (place R base solo)) (h : Signing R s)
  (opp : ∀ i, s (R.alpha (base i)) = -s (base i))

include partition h opp in
omit [Fintype J] in
theorem polarity [Finite J] (v : V) (a : K) (ha : a ≠ 0) : atBase R base v ≤ count R s a v := by
  let := Fintype.ofFinite J
  let cost (d : R.D) := if R.vertOf d = v then mark a (s d) else 0
  have pair (i : I) : mark a (s (base i)) + mark a (s (R.alpha (base i))) = 1 := by
    rw [opp]
    exact (by decide +kernel :
      ∀ a x : K, a ≠ 0 → x ≠ 0 → mark a x + mark a (-x) = 1) a _ ha (h.nonzero _)
  have corners (d : R.D) :
      ∑ l, cost (corner R d l) = hits R d v * mark a (s d) := by
    have e : R.vertOf (R.phi d) = R.vertOf (R.alpha d) := R.vert_rho _
    rw [Fin.sum_univ_three]
    change cost d + cost (R.phi d) + cost (R.phi (R.phi d)) = _
    simp only [cost,h.face,e,hits,ends,point,tip,add_mul,ite_mul,one_mul,zero_mul]
  have changeIndex : count R s a v = ∑ d, cost d := by
    rw [count,RotationSystem.dartsAt,Finset.sum_filter]
  rw [changeIndex, ← Equiv.sum_comp (Equiv.ofBijective _ partition), Fintype.sum_prod_type]
  simp only [Equiv.ofBijective_apply,place,corners,Fintype.sum_sum_type,start]
  rw [← add_assoc,← Finset.sum_add_distrib]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  have rev : ends R (R.alpha (base i)) v = ends R (base i) v := by
    simp [ends,R.alpha_involutive,add_comm]
  unfold hits
  rw [rev,add_mul,add_mul]
  have z := congrArg (fun t => ends R (base i) v * t) (pair i)
  rw [mul_add,mul_one] at z
  omega

include partition h opp in
omit [Fintype J] in
theorem bound [Finite J] (v : V) :
    2 * atBase R base v ≤ degree R v ∧ (degree R v = 5 → atBase R base v ≤ 1) := by
  have pos := polarity R base solo partition h opp v 1 (by decide +kernel)
  have neg := polarity R base solo partition h opp v (-1) (by decide +kernel)
  obtain ⟨eq,modEq⟩ := counts R h v
  constructor
  · omega
  intro five
  by_contra! contra
  have cases : count R s 1 v = 2 ∧ count R s (-1) v = 3 ∨
      count R s 1 v = 3 ∧ count R s (-1) v = 2 := by omega
  rcases cases with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at modEq <;> revert modEq <;> decide +kernel

theorem total : ∑ v, atBase R base v = 2 * Fintype.card I := by
  unfold atBase
  rw [Finset.sum_comm]
  simp [ends,Finset.sum_add_distrib,point,mul_comm]

variable {A : Type*} [Fintype A] [DecidableEq A] (c : Equiv.Perm A)
  (root : A) (noFixed : ∀ i, c i ≠ i)

local notation "C" => system 0 c root noFixed

omit [Fintype I] in
/-- On one band the width is a lower bound for all possible signed pairings. -/
theorem one_band [Finite I] (p : I → (C).D) (q : J → (C).D)
    (charts : Function.Bijective (place (C) p q))
    {t : (C).D → K} (good : Signing (C) t)
    (opposite : ∀ i, t ((C).alpha (p i)) = -t (p i)) :
    Fintype.card A ≤ Fintype.card J := by
  let := Fintype.ofFinite I
  have cap := bound (C) p q charts good opposite
  have rim (u : Row 0 × A) : atBase (C) p (.inl u) ≤ 1 := by
    apply (cap _).2
    rcases u with ⟨r,i⟩
    fin_cases r
    · exact degree_top 0 c root noFixed i
    · exact degree_bottom 0 c root noFixed i
  have rims : (∑ u : Row 0 × A, atBase (C) p (.inl u)) ≤ 2 * Fintype.card A := by
    have le := Finset.sum_le_sum (s := Finset.univ) fun u _ => rim u
    simpa [Row] using le
  have poles (b : Bool) : 2 * atBase (C) p (.inr b) ≤ Fintype.card A := by
    rw [← degree_pole 0 c root noFixed b]
    exact (cap _).1
  have pop := total (C) p
  rw [Fintype.sum_sum_type,Fintype.sum_bool] at pop
  have slots := Fintype.card_congr (Equiv.ofBijective _ charts)
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,
    dart_count 0 c root noFixed] at slots
  have := poles true
  have := poles false
  omega

end
end FourColor.PairedCapacity
