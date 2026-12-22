import Mettapedia.Combinatorics.WitnessRigidity.OrbitAverage

/-!
# A second inequality for the same two endpoint sums

Apply the ordered-pair packing to the restriction on each kernel.
The left hand side sees both endpoints of an orthogonality edge.
The right hand side pays twice for the image of just one kernel.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]

open Real
variable {S : Finset X} {f : X → Y} {H : X → X → Y} {β : ℝ}

omit [DecidableEq X] in
theorem Regular.local_bound (h : Regular f H) (s : GroupSet S) (p : Growth f S β)
    (b : 0 ≤ β) (x : X) :
    β * ((#(ker H S x) : ℝ) * log #(ker H S x) +
        (∑ y ∈ ker H S x, log #(ker H S y)) - #(ker H S x) * log #S) ≤
      2 * (#(ker H S x) * log #((ker H S x).image f)) -
        #(ker H S x) * log #(ker H S x) := by
  have t := h.space s x
  have a := average (ker H S x) (fun y => #((ker H (ker H S x) y).image f))
    #((ker H S x).image f) t.pos (fun y _ => (h.space t y).values f)
    (t.values f) (h.pack t)
  have q := (sum_le_sum (s := ker H S x) (fun y _ => h.overlap s p b x y)).trans a
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at q
  exact q.trans_eq (by ring)

omit [DecidableEq X] in
theorem Regular.second (h : Regular f H) (s : GroupSet S) (p : Growth f S β)
    (b : 0 ≤ β) :
    β * (2 * ends H S (fun x => log #(ker H S x)) - mass H S * log #S) ≤
      2 * ends H S (fun x => log #((ker H S x).image f)) -
        ends H S (fun x => log #(ker H S x)) := by
  have t := sum_le_sum (s := S) (fun x _ => h.local_bound s p b x)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,h.flip S (fun i => log #(ker H S i)),
    ← sum_mul,sum_sub_distrib,← mul_sum] at t
  unfold ends at *
  rw [two_mul,mass,Nat.cast_sum]
  exact t

/-- Eliminate both average logarithms without dividing by the mass. -/
theorem eliminate {T U E D N R β : ℝ} (pos : 0 < E) (lo : 1 ≤ 2*β) (hi : β ≤ 1)
    (a : T - U ≤ E * (2*N - R)) (c : β * U ≤ T)
    (d : β * (2*U - E*D) ≤ 2*T - U) :
    R ≤ 2*N + β*(1-β)*D := by
  have u := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr lo)
  have v := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hi)
  apply le_of_mul_le_mul_left _ pos
  linear_combination a + u + v

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
