import Mettapedia.Combinatorics.WitnessRigidity.TriadPivot

/-!
# Independence in a quotient and avoidance of two directions
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {V : Type*} [AddCommGroup V] [Module F V] {x y z u v w : V}

theorem outside : Outside x y z ↔ ¬∃ a b : F, z = a • x + b • y := by
  constructor
  · rintro p ⟨a,b,rfl⟩
    exact neg_ne_zero.mpr one_ne_zero (p a b (-1) (by rw [neg_smul,one_smul,add_neg_cancel]))
  intro e a b c t
  by_contra n
  apply e
  refine ⟨-c⁻¹*a,-c⁻¹*b,?_⟩
  have r := congrArg (fun t : V => -c⁻¹ • t) t
  simp only [smul_add,smul_zero,← mul_smul,neg_mul,inv_mul_cancel₀ n,neg_smul,one_smul] at r ⊢
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using r)).symm

theorem duo (a : Outside x x y) (b : Outside x y z) : Duo x y z := by
  intro i j k t
  have e := b i j k t
  refine ⟨a i 0 j ?_,e⟩
  simpa [e] using t

theorem Duo.other (p : Duo x y z) (v : V) :
    Outside x v y ∨ Outside x v z := by
  rw [outside,outside]
  by_contra! h
  obtain ⟨⟨a,b,rfl⟩,⟨c,d,rfl⟩⟩ := h
  have e := p (b*c-d*a) d (-b) (by
    simp only [smul_add,sub_smul,← mul_smul,neg_mul,neg_smul,mul_comm d b]
    abel)
  have f := (neg_eq_zero.mp e.2)
  exact one_ne_zero (p (-a) 1 0 (by simp [f])).1

theorem Free.avoid (p : Free u v w) (x y : V) :
    Outside x y u ∨ Outside x y v ∨ Outside x y w := by
  simp only [outside]
  by_contra! h
  obtain ⟨⟨a,b,rfl⟩,⟨c,d,rfl⟩,⟨e,f,rfl⟩⟩ := h
  let L : (F × F × F) → F × F := fun t =>
    (t.1*a+t.2.1*c+t.2.2*e,t.1*b+t.2.1*d+t.2.2*f)
  have i : Function.Injective L := by
    rintro ⟨r,s,t⟩ ⟨l,m,n⟩ eq
    have g : (r-l)*a + (s-m)*c + (t-n)*e = 0 := by
      have q : r*a+s*c+t*e = l*a+m*c+n*e := congrArg Prod.fst eq
      linear_combination q
    have k : (r-l)*b + (s-m)*d + (t-n)*f = 0 := by
      have q : r*b+s*d+t*f = l*b+m*d+n*f := congrArg Prod.snd eq
      linear_combination q
    have q := p (r-l) (s-m) (t-n) (by
      simp only [smul_add,← mul_smul]
      have m1 := congrArg (fun u : F => u • x) g
      have m2 := congrArg (fun u : F => u • y) k
      simp only [add_smul,zero_smul] at m1 m2
      linear_combination (norm := abel) m1 + m2)
    exact Prod.ext (sub_eq_zero.mp q.1) (Prod.ext (sub_eq_zero.mp q.2.1) (sub_eq_zero.mp q.2.2))
  have card := Fintype.card_le_of_injective L i
  simp [ZMod.card] at card

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
