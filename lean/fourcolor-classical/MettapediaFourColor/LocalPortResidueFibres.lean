import MettapediaFourColor.LocalPortResidueCount

/-!
# A hand bound for a single slice

If all three values occur at five or fewer positions, even the most
uneven distribution produces too few collisions. We count ordered
pairs and include a position paired with itself.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

def mass (T : Finset I) (f : I → K) := ∑ j ∈ T, ∑ k ∈ T, tie (f j) (f k)

def size (T : Finset I) (f : I → K) (l : K) := (T.filter fun j => f j = l).card

theorem distribute (T : Finset I) (f : I → K) :
    mass T f = ∑ l : K, size T f l * size T f l := by
  have count (j : I) : ∑ k ∈ T, tie (f j) (f k) = size T f (f j) := by
    simp only [size,tie,Finset.card_filter,eq_comm]
  unfold mass
  simp_rw [count]
  rw [← Finset.sum_fiberwise T f (fun j => size T f (f j))]
  refine Finset.sum_congr rfl fun l _ => ?_
  have step j (e : j ∈ T.filter fun j => f j = l) : size T f (f j) = size T f l := by
    rw [(Finset.mem_filter.mp e).2]
  rw [Finset.sum_congr rfl step,Finset.sum_const,smul_eq_mul]
  rfl

theorem sum3 (g : K → ℕ) : ∑ k : K, g k = g 0 + g 1 + g 2 := by
  change (∑ k : Fin 3, g k) = _
  rw [Fin.sum_univ_three]

theorem unequal {l r u : ℕ} (a : 0 < l) (b : 0 < r) (c : 0 < u) (d : l + r + u ≤ 5) :
    3 * (l*l + r*r + u*u) < (l+r+u) * (l+r+u+2) := by
  have hl : l ≤ 3 := by omega
  have hr : r ≤ 3 := by omega
  have hu : u ≤ 3 := by omega
  interval_cases l <;> interval_cases r <;> interval_cases u <;> omega

theorem too_few {f : I → K} (h : FullRange T f) (small : T.card ≤ 5) :
    3 * mass T f < T.card * (T.card + 2) := by
  have eq : T.card = ∑ k : K, size T f k :=
    Finset.card_eq_sum_card_fiberwise (s := T) (f := f) fun _ _ => Finset.mem_univ _
  have pos (k : K) : 0 < size T f k := by
    obtain ⟨j,m,e⟩ := h k
    exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨m,e⟩⟩
  rw [sum3] at eq
  rw [distribute,sum3,eq]
  exact unequal (pos _) (pos _) (pos _) (eq ▸ small)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
