import MettapediaFourColor.LocalPortResidueFibres

/-!
# The six-demand bound

Fix a demand and use a solution missing exactly that demand to
normalize the others. If there are m other positions, their average
number of ordered equal pairs is m + m(m−1)/3. For m at most five,
the condition that all three values occur makes this impossible.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

theorem average {X : Type*} (B : Finset X) (T : Finset I) (f : X → I → K)
    (pairs : ∀ j ∈ T, ∀ k ∈ T, j ≠ k →
      3 * (∑ x ∈ B, tie (f x j) (f x k)) = B.card) :
    (∑ x ∈ B, 3 * mass T (f x)) = B.card * (T.card * (T.card + 2)) := by
  classical
  have line (j) (hj : j ∈ T) :
      ∑ x ∈ B, (3 * ∑ k ∈ T, tie (f x j) (f x k)) = B.card * (T.card + 2) := by
    rw [← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum]
    have entry (k) (hk : k ∈ T) :
        3 * (∑ x ∈ B, tie (f x j) (f x k)) =
        B.card + (if j = k then 2 * B.card else 0) := by
      by_cases e : j = k
      · subst k
        simp only [tie,ite_true,Finset.sum_const,smul_eq_mul,mul_one]
        omega
      rw [ite_eq_right e,add_zero,pairs _ hj _ hk e]
    rw [Finset.sum_congr rfl entry,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
      Finset.sum_ite_eq_of_mem T j (fun _ => 2 * B.card) hj]
    ring
  unfold mass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have entry (j) (hj : j ∈ T) :
      ∑ x ∈ B, ∑ k ∈ T, 3 * tie (f x j) (f x k) = B.card * (T.card + 2) := by
    simpa only [Finset.mul_sum] using line j hj
  rw [Finset.sum_congr rfl entry,Finset.sum_const,smul_eq_mul]
  ring

def Live (W : Submodule K (I → K)) (F : Finset I) :=
  ∀ i ∈ F, ∃ x ∈ W, x i ≠ 0

theorem Block.seven [Finite I] (t : Block W T) (s : Cap W T) (l : Live W T) :
    7 ≤ T.card := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨i,hi⟩ := t.here
  obtain ⟨p,hp,e,v⟩ := t.alone hi
  obtain ⟨x,hx,m⟩ := l i hi
  let B := slice W i (x i)
  let S := T.erase i
  have some : B.Nonempty := ⟨x,mem_slice.mpr ⟨hx,rfl⟩⟩
  have pairs (j) (hj : j ∈ S) (k) (hk : k ∈ S) (ne : j ≠ k) :
      3 * (∑ y ∈ B, tie (ratio p y j) (ratio p y k)) = B.card := by
    obtain ⟨nj,mj⟩ := Finset.mem_erase.mp hj
    obtain ⟨nk,mk⟩ := Finset.mem_erase.mp hk
    obtain ⟨u,q,z,h⟩ := s.perturb hi mj mk ne (v _ mj nj) (v _ mk nk) hx m
    exact ratio_count q z h _
  by_contra! h
  have few : S.card ≤ 5 := by rw [show S = T.erase i from rfl,Finset.card_erase_of_mem hi]; omega
  have low : (∑ y ∈ B, 3 * mass S (ratio p y)) < ∑ _ ∈ B, S.card * (S.card+2) := by
    apply Finset.sum_lt_sum_of_nonempty some
    intro y hy
    obtain ⟨hy,hit⟩ := mem_slice.mp hy
    exact too_few (t.range hp e v hy (hit.trans_ne m)) few
  rw [average B S (ratio p) pairs,Finset.sum_const,smul_eq_mul] at low
  exact lt_irrefl _ low

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
