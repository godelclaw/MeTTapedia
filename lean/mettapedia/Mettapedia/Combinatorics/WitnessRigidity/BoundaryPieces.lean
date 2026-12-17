import Mettapedia.Combinatorics.WitnessRigidity.BoundaryTernary

/-!
# Splitting a large branch into two minimum events

Translation by a multiple of the branch indicator keeps the
multiplier zero on the other branch. It also makes the two values
on the large branch Boolean.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


def side (i : ι) (b : Bool) (x : Finset ι) : F := if onSide i b x then 1 else 0

def Piece (f : Finset ι → F) (n : ℕ) (g : Finset ι → F) :=
  LinearForm g ∧ (∀ x, f x ≠ 0 → g x = 0 ∨ g x = 1) ∧ weight (f*g) ≤ 2^n

omit [Fintype ι] in
theorem side_rule (f : Finset ι → F) (i : ι) (b : Bool) : f * side i b = cut F i b f := by
  ext x
  simp [side,mul_ite,cut_apply]

theorem piece_side (a : weight (cut F i b f) ≤ 2^n) : Piece f n (side i b) := by
  refine ⟨cut_form ..,fun x _ => ?_,by rwa [side_rule]⟩
  unfold side
  split <;> simp

omit [DecidableEq ι] in
theorem piece_zero (f : Finset ι → F) (n : ℕ) : Piece f n 0 :=
  ⟨LinearForm.const 0,fun _ _ => .inl rfl,by simp [weight]⟩

theorem nonconstant (p : Pivot f Y) (d : Centered f Y g) (live : f*g ≠ 0) (a : F) :
    ∃ x, f x ≠ 0 ∧ g x ≠ a := by
  by_contra! h
  have eq : f*g = a • f := by
    funext x
    by_cases v : f x = 0 <;> simp [v,h,mul_comm]
  have z : face (f*g) Y ∅ = 0 := d.zero ∅ (empty_subset _)
  rw [eq,face] at z
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum] at z
  have t := (mul_eq_zero.mp z).resolve_right p.detects
  exact live (by rw [eq,t,zero_smul])

theorem binary_weight (o : Vanishes f n) (w : weight f = 2*2^n)
    (z : ∀ a, ∃ x, f x ≠ 0 ∧ g x ≠ a) (deep : Vanishes (f*g) n)
    (bits : ∀ x, f x ≠ 0 → g x = 0 ∨ g x = 1) :
    weight (f*g) = 2^n ∧ weight (f-f*g) = 2^n := by
  obtain ⟨x,hx,a⟩ := z 0
  obtain ⟨y,hy,b⟩ := z 1
  have p := deep.minimum (weight_pos.mpr ⟨_,mul_ne_zero hx a⟩)
  have l := (o.sub deep).minimum (weight_pos.mpr ⟨y,by simp [(bits y hy).resolve_right b,hy]⟩)
  change 2^n ≤ weight (f-f*g) at l
  have e : weight (f*g) + weight (f-f*g) = weight f := by
    have r : weight (f*g) = ((univ.filter fun x => f x ≠ 0).filter fun x => g x ≠ 0).card := by
      simp [weight,filter_filter]
    rw [r,weight,weight,← card_filter_add_card_filter_not (s := univ.filter fun x => f x ≠ 0)
      (fun x => g x ≠ 0)]
    congr 1
    congr 1
    ext x
    by_cases t : f x = 0
    · simp [t]
    rcases bits x t with h|h <;> simp [t,h]
  omega

theorem split_binary (p : Pivot (cut F i b f) Y) (w : weight (cut F i b f) = 2*2^Y.card)
    (dim : 1+Y.card+4 ≤ finrank F (readings (cut F i b f)))
    (d : Centered (cut F i b f) Y g) (live : cut F i b f * g ≠ 0)
    (o : Vanishes (cut F i b f * g) Y.card) (z : cut F i (!b) f * g = 0) :
    ∃ u v, Piece f Y.card u ∧ Piece f Y.card v ∧ side i b = u+v := by
  obtain ⟨a,miss⟩ := two_values p.lower d.linear o dim w
  let c := 2-a
  let u := fun x => g x + side i b x * c
  have l : LinearForm u := d.linear.add ((cut_form (K := F) i b).mul_right c)
  have off (x) (hx : f x ≠ 0) (k : ¬onSide i b x) : u x = 0 := by
    have q := congrFun z x
    simp [cut_apply,other,k,hx] at q
    simp [u,q,side,k]
  have bits (x) (hx : f x ≠ 0) : u x = 0 ∨ u x = 1 := by
    by_cases h : onSide i b x
    · have h' := miss x (by simp [cut_apply,h,hx])
      simp only [u,c,side,ite_eq_left h,one_mul]
      exact (show ∀ x a : F, x ≠ a → x+(2-a) = 0 ∨ x+(2-a) = 1 by decide) _ _ h'
    exact .inl (off x hx h)
  have on (x) (hx : cut F i b f x ≠ 0) : u x = g x + c ∧ f x ≠ 0 := by
    by_cases h : onSide i b x <;> simp [cut_apply,h,u,side] at *
    exact hx
  have order' : Vanishes (cut F i b f * u) Y.card := by
    convert o.sub (p.lower.scale (-c)) using 1
    funext x
    by_cases v : cut F i b f x = 0
    · simp [v]
    simp only [Pi.mul_apply,(on x v).1]
    ring
  have varying (t) : ∃ x, cut F i b f x ≠ 0 ∧ u x ≠ t := by
    obtain ⟨x,hx,e⟩ := nonconstant p d live (t-c)
    exact ⟨x,hx,by rw [(on x hx).1]; exact mt eq_sub_of_add_eq e⟩
  obtain ⟨a₁,a₂⟩ := binary_weight p.lower w varying order' (fun x h => bits x (on x h).2)
  have eq : f*u = cut F i b f * u := by
    funext x
    by_cases k : f x = 0
    · simp [k,cut_apply]
    by_cases h : onSide i b x
    · simp [cut_apply,h]
    simp [off x k h]
  refine ⟨u,side i b-u,⟨l,bits,by rw [eq,a₁]⟩,⟨(cut_form ..).sub l,?_,?_⟩,by abel⟩
  · intro x hx
    by_cases h : onSide i b x
    · rcases bits x hx with k|k <;> simp [side,h,k]
    simp [side,h,off x hx h]
  rw [mul_sub,side_rule,eq,a₂]

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
