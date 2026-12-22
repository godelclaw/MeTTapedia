import Mettapedia.Combinatorics.WitnessRigidity.SliceShift

/-!
# A degree tradeoff for ternary quadratic observers

The acceptance test has degree d in the outputs. Interpolation on the
legal colours alone costs k. Even with arbitrary mixed quadratic terms
we have d + k ≥ 3m.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Slice
open Finset Lift Palette Observation
variable {I Y : Type*} [Fintype I] [AddCommGroup Y] [Module F Y]
  {P : Input I → Y} {f : Y → F} {d k : ℕ}

theorem shift_price (q : Quadratic P) (a : accepts P f) (test : f ∈ power (linear Y) d)
    {A : Finset Y} (seen : ∀ p ∈ legal I, P p ∈ A) (fit : Fits (linear Y) A k) :
    3 * Fintype.card I ≤ d + k := by
  let R (w : I → F × F) := P (unpack w)
  let T (w : I → F × F) := P (step I + unpack w)
  have readP (u) (h : u ∈ linear Y) : (fun w => u (R w)) ∈ power (cells I) (1+1) := by
    obtain ⟨L,rfl⟩ := h
    simpa only [R,sub_zero] using trit_quad (quad_post q L 0)
  have readD (u) (h : u ∈ linear Y) :
      (fun w => u (T w) - u (R w)) ∈ power (cells I) 1 := by
    obtain ⟨L,rfl⟩ := h
    have e : (fun w => L (T w) - L (R w)) =
        (fun w => (L.comp (q.lin (step I))) (unpack w)) +
        (fun _ => L (P (step I) - P 0)) := by
      ext w
      simp only [T,R,Pi.add_apply,LinearMap.comp_apply,Quadratic.lin_apply,polar,map_sub]
      abel
    rw [e]
    exact (power _ _).add_mem (trit_read _) (constant _)
  have covered (g : Y → F) : ∃ h ∈ power (linear Y) k,
      ∀ w, mask w ≠ 0 → h (R w) = g (R w) := by
    obtain ⟨h,b,e⟩ := fit g
    exact ⟨h,b,fun w t => e _ (seen _ (support t))⟩
  have p := transfer (e := 1) (t := 1) readP readD (mask_power I) covered test
  have := translated a p
  omega

omit [Fintype I] in
theorem label_span (q : Quadratic P) {A : Finset Y} (seen : ∀ p ∈ legal I, P p ∈ A)
    (z : Input I) : InHull (P z) A := by
  intro L b h
  have a : ∀ p ∈ legal I, L (P p - P 0) = 0 := by
    intro p g
    rw [map_sub,h _ (seen _ g),h _ (seen 0 (fun _ _ => rfl)),sub_self]
  have e := unisolvent (quad_post q L (P 0)) a z
  rw [map_sub,sub_eq_zero] at e
  exact e.trans (h _ (seen 0 (fun _ _ => rfl)))

theorem tradeoff [Finite Y] (q : Quadratic P) (a : accepts P f)
    (test : f ∈ power (linear Y) d) (pos : d < 3 * Fintype.card I) :
    3 ^ (3 * Fintype.card I - d) < (P '' legal I).ncard ^ 2 := by
  classical
  by_contra! h
  let A := (P '' legal I).toFinset
  have seen (p) (g : p ∈ legal I) : P p ∈ A := Set.mem_toFinset.mpr ⟨p,g,rfl⟩
  have hit : A.Nonempty := ⟨P 0,seen _ (fun _ _ => rfl)⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  let z : Input I := (0,fun _ => 1)
  have out : P z ∉ A := by
    intro m
    obtain ⟨p,g,e⟩ := Set.mem_toFinset.mp m
    have bad : z ∉ legal I := fun t => one_ne_zero (t i rfl)
    have t := congrArg f e
    rw [a,a] at t
    simp [bad,g] at t
  let k := 3 * Fintype.card I - d - 1
  have size : #A ^ 2 ≤ 3 ^ (k+1) := by
    rw [show k+1 = 3 * Fintype.card I - d by omega]
    rwa [Set.ncard_eq_toFinset_card'] at h
  have t := shift_price q a test seen (exterior hit out (label_span q seen z) size)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Slice
