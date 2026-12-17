import Mettapedia.Combinatorics.WitnessRigidity.QuadraticBalance
import Mettapedia.Combinatorics.WitnessRigidity.DecoderClosure

/-!
# A forbidden interval for the weight of ternary quadratic indicators

Split at a changing coordinate. Its difference costs one degree and
each kind of agreement costs two. If the two agreement sets are both
nonempty, they fill exactly a quarter of the slice each, forcing balance.
Otherwise the imbalance is at least a quarter of the slice.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

open LocalMoments Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : Finset ι → F} {S : Finset ι}

theorem split_bias (p : Cost f 2) (q : Cost g 2) (d : Cost (f-g) 1)
    (u : ∀ x ⊆ S, f x = 0 ∨ f x = 1) (v : ∀ x ⊆ S, g x = 0 ∨ g x = 1)
    {z : Finset ι} (hz : z ⊆ S) (diff : f z ≠ g z) :
    let w := tally S f + tally S g
    4*w ≤ 3*2^S.card ∨ w = 2^S.card ∨ 5*2^S.card ≤ 4*w := by
  have e (x) (hx : x ∈ S.powerset) := agree_charge (f x) (g x)
    (u x (mem_powerset.mp hx)) (v x (mem_powerset.mp hx))
  have a := sum_congr (s₁ := S.powerset) rfl (fun x hx => (e x hx).1)
  have b := sum_congr (s₁ := S.powerset) rfl (fun x hx => (e x hx).2)
  simp only [sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),card_powerset,mul_one] at a b
  have h := tally_min (agree_cost p q d).1 S
  have j := tally_min (agree_cost p q d).2 S
  have l := (tally_min d S).resolve_left (by
    rw [tally_eq]
    exact (card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_powerset.mpr hz,sub_ne_zero.mpr diff⟩⟩).ne')
  have r (k : ℕ) : 2^S.card ≤ 2^k * 2^(S.card-k) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have r₁ := r 1
  have r₂ := r 2
  unfold tally at *
  simp only [Pi.sub_apply] at l
  dsimp only at h j ⊢
  omega

/-- The gap around half weight holds in every dimension. -/
theorem Indicator.quadratic_bias (hf : Indicator f) (p : DegreeLE f 2) :
    8*weight f ≤ 3*2^Fintype.card ι ∨ 2*weight f = 2^Fintype.card ι ∨
    5*2^Fintype.card ι ≤ 8*weight f := by
  by_cases fixed : ∀ (i : ι) (x : Finset ι), i ∉ x → f x = f (insert i x)
  · have u (x : Finset ι) : f x = f ∅ := by
      induction x using Finset.induction_on with
      | empty => rfl
      | @insert i x h ih => exact (fixed i x h).symm.trans ih
    rcases hf ∅ with h|h
    · left
      simp [weight,u,h]
    · right; right
      simp [weight,u,h,Fintype.card_finset]
  push Not at fixed
  obtain ⟨i,z,hz,t⟩ := fixed
  let S := (univ : Finset ι).erase i
  have ni : i ∉ S := notMem_erase i _
  have ins : insert i S = univ := insert_erase (mem_univ i)
  have sz : Fintype.card ι = S.card + 1 := by rw [← card_insert_of_notMem ni,ins,card_univ]
  let b := projected (twist f) S
  have cb : Cost b 1 := ((degree_iff.mp p).projected_cost S).mono (by omega)
  have d : Cost (f - (f-b)) 1 := by rw [sub_sub_cancel]; exact cb
  have e (x) (hx : x ⊆ S) : (f-b) x = f (insert i x) := by
    have e' (y) : signed (twist f) univ y = f y := by
      simp only [signed,face_univ,twist,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow]
    simp only [Pi.sub_apply,b,projected,inter_eq_left.mpr hx]
    simpa only [e'] using (signed_insert (Y := univ) (twist f) (notMem_mono hx ni)).symm
  have s : z ⊆ S := by simpa [S,subset_erase] using hz
  have gap := split_bias (g := f-b) p.cost (p.cost.sub (cb.mono (by decide : 1 ≤ 2))) d
    (fun x _ => hf x) (fun x hx => by rw [e x hx];exact hf _) s (by rwa [e z s])
  have sum : weight f = tally S f + tally S (f-b) := by
    rw [← present_sum]
    have all : (univ : Finset (Finset ι)) = (insert i S).powerset := by
      rw [ins]
      ext
      simp
    rw [all,sum_powerset_insert ni]
    exact congrArg (_ + ·) (sum_congr rfl fun x hx => congrArg present (e x (mem_powerset.mp hx)).symm)
  rw [sz,pow_succ,sum]
  dsimp only at gap
  omega

end Mettapedia.Combinatorics.WitnessRigidity
