import Mettapedia.Combinatorics.WitnessRigidity.SevenQuarters

/-!
# Affine parameters and the dimension of observable readings

Bounds for a system of affine parameters allow arbitrary values in
the field. Reading a physical bit is one particular way to supply a
parameter. All statements concern exact reproduction on the support.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}
variable {J : Type*} [Fintype J] {T : Finset ι}

/-- Affine readings, identified on the support. -/
def readings (f : Finset ι → F) : Submodule F (Finset ι → F) where
  carrier := {u | ∃ g, LinearForm g ∧ f*g = u}
  zero_mem' := ⟨_,LinearForm.const 0,by ext x; simp⟩
  add_mem' := by
    rintro _ _ ⟨g,d,rfl⟩ ⟨h,e,rfl⟩
    exact ⟨_,d.add e,mul_add f g h⟩
  smul_mem' := by
    rintro a _ ⟨g,d,rfl⟩
    exact ⟨_,d.mul_right a,by ext x; simp [mul_comm,mul_left_comm]⟩

/-- Linear map from coefficients to readings of a tuple of parameters. -/
def evaluate (f : Finset ι → F) (z : J → Finset ι → F) :
    (F × (J → F)) →ₗ[F] (Finset ι → F) where
  toFun a x := f x * (a.1 + ∑ j, z j x * a.2 j)
  map_add' := by
    intro a b
    ext x
    simp [mul_add,sum_add_distrib]
    ring
  map_smul' := by
    intro c a
    ext x
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm _ c,← mul_sum,← mul_add]
    rw [mul_left_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem evaluate_apply (f : Finset ι → F) (z : J → Finset ι → F) (a : F × (J → F)) (x) :
    evaluate f z a x = f x * (a.1 + ∑ j, z j x * a.2 j) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem below {z : J → Finset ι → F} (hz : ∀ j, LinearForm (z j)) :
    LinearMap.range (evaluate f z) ≤ readings f := by
  rintro _ ⟨a,rfl⟩
  exact ⟨_,(LinearForm.const a.1).add
    (LinearForm.sum (u := fun j x => z j x * a.2 j) (U := univ)
      (fun j _ => (hz j).mul_right _)),rfl⟩

omit [DecidableEq ι] in
theorem readings_lower {z : J → Finset ι → F} (hz : ∀ j, LinearForm (z j))
    (ind : ∀ a : F × (J → F), (∀ x, f x ≠ 0 → a.1 + ∑ j, z j x * a.2 j = 0) → a = 0) :
    1 + Fintype.card J ≤ finrank F (readings f) := by
  have inj : Function.Injective (evaluate f z) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact ind a fun x hx => (mul_eq_zero.mp (congrFun ha x)).resolve_left hx
  have e := Submodule.finrank_mono (below (f := f) hz)
  rwa [LinearMap.finrank_range_of_inj inj,finrank_prod,finrank_self,finrank_pi] at e

theorem readings_upper (z : J → Finset ι → F)
    (param : ∀ i, ∃ c : F, ∃ b : J → F, ∀ x, f x ≠ 0 →
      bit F i x = c + ∑ j, z j x * b j) :
    finrank F (readings f) ≤ 1 + Fintype.card J := by
  choose c b he using param
  have sub : readings f ≤ LinearMap.range (evaluate f z) := by
    rintro _ ⟨g,⟨d,a,eq⟩,rfl⟩
    refine ⟨(d + ∑ i, c i * a i,fun j => ∑ i, b i j * a i),?_⟩
    ext x
    by_cases nz : f x = 0
    · simp [evaluate_apply,nz]
    rw [evaluate_apply,Pi.mul_apply,eq]
    congr 1
    have e : ∑ i ∈ x, a i = ∑ i, bit F i x * a i := by
      simp [bit,ite_mul,sum_ite_mem]
    rw [e]
    simp_rw [fun i => he i x nz,add_mul,sum_mul,sum_add_distrib,mul_sum,← mul_assoc]
    rw [sum_comm (s := (univ : Finset J))]
    ring
  have e := (Submodule.finrank_mono sub).trans (evaluate f z).finrank_range_le
  rwa [finrank_prod,finrank_self,finrank_pi] at e

theorem physical_upper (p : AffineProjection f T) :
    finrank F (readings f) ≤ 1 + T.card := by
  rw [← Fintype.card_coe T]
  apply readings_upper (fun j : T => bit F j.val)
  intro i
  obtain ⟨L,⟨c,b,e⟩,v⟩ := p i
  refine ⟨c,fun j => b j.val,?_⟩
  intro x hx
  rw [← v x hx,e]
  congr 1
  refine Eq.trans ?_ (sum_attach T (fun j => bit F j x * b j)).symm
  simp only [bit,ite_mul,one_mul,zero_mul,sum_ite_mem,inter_comm T x]

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
