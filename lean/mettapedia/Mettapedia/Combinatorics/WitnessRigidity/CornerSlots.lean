import Mettapedia.Combinatorics.WitnessRigidity.CornerCheck

/-!
# Pulling certificates back to physical coordinates

Use the distinct active slots in the signed frame. Every other
physical sign is fixed at the value from the proposed hole.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin Spin.Packed

variable {n t k l m a b c e u v w i : ℕ} {p : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : Finset ι}
  {V : Frame ι} {r : ℕ → Finset ι} {f : Finset ι → F} {s : F}

structure Chart (V : Frame ι) (n : ℕ) (x : Finset ι) (r : ℕ → Finset ι) : Prop where
  read : ∀ k, Sees V n k (r k)
  free : ∀ i, (∀ j, j < n → V.col j ≠ i) → ∀ k, spin i (r k) = spin i x

theorem chart (d : Distinct V n) (x : Finset ι) : ∃ r, Chart V n x r := by
  classical
  let z (k : ℕ) (i : ι) :=
    if h : ∃ j, j < n ∧ V.col j = i then signAt k h.choose * V.sgn h.choose else spin i x
  have ok (k i) : z k i ≠ 0 := by
    unfold z
    split
    · exact mul_ne_zero (by unfold signAt; split <;> simp) (V.nz _)
    exact spin_ne _ _
  refine ⟨fun k => word (z k),?_,?_⟩
  · intro k j hj
    have e : ∃ u, u < n ∧ V.col u = V.col j := ⟨j,hj,rfl⟩
    have q := d _ e.choose_spec.1 j hj e.choose_spec.2
    rw [Frame.val,spin_word (ok k)]
    dsimp only [z]
    rw [dite_eq_left e,q,mul_assoc,sq (V.nz _),mul_one]
  intro i hi k
  have miss : ¬∃ j, j < n ∧ V.col j = i := fun ⟨j,hj,e⟩ => hi _ hj e
  rw [spin_word (ok k)]
  dsimp only [z]
  rw [dite_eq_right miss]

omit [Fintype ι] in
theorem Chart.spins (h : Chart V n x r) (i : ι) :
    (∀ k, spin i (r k) = spin i x) ∨ ∃ j, j < n ∧ ∀ k, spin i (r k) = signAt k j * V.sgn j := by
  by_cases e : ∃ j, j < n ∧ V.col j = i
  · obtain ⟨j,hj,rfl⟩ := e
    right
    refine ⟨j,hj,fun k => ?_⟩
    rw [h.read k j hj,Frame.val,mul_assoc,sq (V.nz _),mul_one]
  exact Or.inl (h.free i fun j hj u => e ⟨j,hj,u⟩)

omit [Fintype ι] in
theorem Chart.back (h : Chart V n x r) (hk : Sees V n k x) : r k = x := by
  apply spin_ext
  intro i
  by_cases e : ∃ j, j < n ∧ V.col j = i
  · obtain ⟨j,hj,rfl⟩ := e
    exact mul_right_cancel₀ (V.nz _) ((h.read k j hj).symm.trans (hk j hj))
  exact h.free i (fun j hj u => e ⟨j,hj,u⟩) _

omit [Fintype ι] in
theorem Chart.rect (h : Chart V n x r)
    (e : ∀ i, i < n → signAt l i = signAt a i + signAt b i - signAt c i) :
    Rectangle (r a) (r b) (r c) (r l) := by
  intro i
  rcases h.spins i with g|⟨j,hj,g⟩
  · rw [g,g,g,g,add_sub_cancel_right]
  rw [g,g,g,g,e j hj,sub_mul,add_mul]

omit [Fintype ι] in
theorem Chart.four (h : Chart V n x r)
    (e : ∀ i, i < n → signAt k i = signAt a i + signAt c i + signAt u i + signAt w i) :
    ∀ i, spin i (r k) = spin i (r a) + spin i (r c) + spin i (r u) + spin i (r w) := by
  intro i
  rcases h.spins i with g|⟨j,hj,g⟩
  · rw [g,g,g,g,g]
    exact (show ∀ z : F, z = z+z+z+z by decide) _
  rw [g,g,g,g,g,e j hj,add_mul,add_mul,add_mul]

omit [Fintype ι] in
theorem cut_linear (t : ℕ) (V : Frame ι) : LinearForm (fun x => cut t (V.val x)) := by
  have g (i) : LinearForm (fun x => V.val x i) := (spin_linear _).mul_right _
  unfold cut
  split_ifs
  · exact (g _).add (g _)
  · exact (((g _).sub (g _)).add (g _)).add (g _)
  · exact (g _).add (g _)
  exact LinearForm.const _

omit [Fintype ι] in
theorem cut_eq (le : 4 ≤ n) (sz : t = 0x889098e1e2e3 → 5 ≤ n) (h : Sees V n k x) :
    cut t (signAt k) = cut t (V.val x) := by
  unfold cut
  split_ifs with a b c
  · rw [h 0 (by omega),h 3 (by omega)]
  · rw [h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega)]
  · have := sz c
    rw [h 0 (by omega),h 4 (by omega)]
  rfl

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
