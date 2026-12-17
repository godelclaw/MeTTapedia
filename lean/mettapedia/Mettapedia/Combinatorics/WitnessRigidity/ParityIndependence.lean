import Mettapedia.Combinatorics.WitnessRigidity.ParityOptimal

/-!
# An optimal label stays uniform given partial observations

Within each row leave at least two raw bits unobserved. Even if
the other bits are fixed arbitrarily, every optimal label still
has the same conditional mass. The omitted positions may depend
on the row and on the event being tested.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {B L H : Type*} [Fintype B] [Fintype L] [Fintype H] [DecidableEq B] [DecidableEq L]
  {S : Finset B} {A : B → L → B → F} {z : B → F}

theorem weighted_pair {b : B} {j : L} (hb : b ∈ S) (miss : cut S A b j = 0)
    (sg : IsSign (predict A z b))
    (f : (B → L → Bool) → ℝ) (inv : ∀ x, f (flip (b,j) x) = f x) :
    2 * (𝔼 x, f x * hit (agrees S (predict A z) x)) =
      𝔼 x, f x * hit (agrees (S.erase b) (predict A z) x) := by
  let e (x) := hit (agrees S (predict A z) x)
  have eq : (𝔼 x, f x * e x) = 𝔼 x, f x * e (flip (b,j) x) := by
    symm
    exact Fintype.expect_equiv (flip_twice (b,j)).toPerm _ _ fun x => by
      change _ = f (flip (b,j) x) * _
      rw [inv x]; rfl
  change 2 * (𝔼 x, f x * e x) = _
  rw [two_mul]
  conv_lhs => rhs; rw [eq]
  rw [← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  unfold e
  rw [← mul_add,pair_hit hb miss,and_iff_left (sg x)]

theorem literal_independent (simple : ∀ b ∈ S, IsLiteral (predict A z b))
    (f : (B → L → Bool) → ℝ) (T : B → Finset L) (size : ∀ b, 2 ≤ #(T b))
    (inv : ∀ b, ∀ j ∈ T b, ∀ x, f (flip (b,j) x) = f x) :
    (𝔼 x, f x * hit (agrees S (predict A z) x)) = (1/2 : ℝ)^#S * 𝔼 x, f x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|pos
    · simp [agrees,h]
    let free := S.biUnion fun b => (T b).image (fun j => (b,j))
    have large : #S < #free := by
      suffices #S * 2 ≤ #free by have := card_pos.mpr pos; omega
      unfold free
      rw [card_biUnion]
      · rw [← smul_eq_mul,← sum_const]
        exact sum_le_sum fun b _ =>
          (size b).trans_eq (card_image_of_injective _ (Prod.mk_right_injective b)).symm
      intro b _ c _ ne
      refine disjoint_left.mpr ?_
      rintro _ m n
      obtain ⟨j,_,rfl⟩ := mem_image.mp m
      obtain ⟨k,_,e⟩ := mem_image.mp n
      exact ne (congrArg Prod.fst e.symm)
    obtain ⟨p,h,miss⟩ := spare _ large simple
    obtain ⟨b,hb,m⟩ := mem_biUnion.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    have eq := weighted_pair hb miss (simple b hb).sign f (inv _ _ hj)
    rw [ih _ (erase_ssubset hb) (fun _ g => simple _ (mem_of_mem_erase g))] at eq
    rw [← card_erase_add_one hb,pow_succ]
    linarith

theorem advice_independent {A : H → B → L → B → F} {z : H → B → F}
    {h : (B → L → Bool) → H} (many : 8 ≤ Fintype.card L) (size : Fintype.card H = 2^Fintype.card B)
    (ok : ∀ x, (fun b => signedParity (x b)) = reader (A (h x)) (z (h x)) x)
    (a : H) (f : (B → L → Bool) → ℝ) (T : B → Finset L) (spare : ∀ b, 2 ≤ #(T b))
    (inv : ∀ b, ∀ j ∈ T b, ∀ x, f (flip (b,j) x) = f x) :
    (𝔼 x, f x * hit (h x = a)) = (1/2 : ℝ)^Fintype.card B * 𝔼 x, f x := by
  simp_rw [(optimal_mass many size ok a).2.2]
  simpa only [card_univ] using literal_independent (S := univ)
    (fun b _ => optimal_reader many size ok a b) f T spare inv

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
