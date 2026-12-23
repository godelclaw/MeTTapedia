import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceEdges

/-!
# Sharp error bound and equality for arbitrary sensitivity profiles
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}

def Many (f : (I → Bool) → Bool) (d : ℕ) := ∀ x, d ≤ (free f x).card
def Isolated (p f : (I → Bool) → Bool) := ∀ x, p x ≠ f x → ∀ i, Safe f x i

structure Extremal (p f : (I → Bool) → Bool) (d : ℕ) : Prop where
  regular : ∀ x, p x = f x → (free f x).card = d
  isolated : Isolated p f

theorem lower (h : Many f d) (p : (I → Bool) → Bool) :
    (hits p f).card * d ≤ ∑ x ∈ hits p f, (free f x).card := by
  calc
    _ = ∑ _x ∈ hits p f, d := by simp
    _ ≤ _ := sum_le_sum fun x _ => h x

theorem upper (p f : (I → Bool) → Bool) :
    ∑ x ∈ errors p f, (free f x).card ≤ (errors p f).card * Fintype.card I := by
  calc
    _ ≤ ∑ _x ∈ errors p f, Fintype.card I :=
      sum_le_sum fun x _ => card_le_univ _
    _ = _ := by simp

theorem density (hp : Alternates p) (h : Many f d) :
    2 ^ Fintype.card I * d ≤ (errors p f).card * (Fintype.card I + d) := by
  have he := (lower h p).trans ((edge_sum (f := f) hp).trans_le (upper _ _))
  rw [← total (p := p) (f := f),add_mul,mul_add]
  exact Nat.add_le_add_right he _

theorem equality (hp : Alternates p) (h : Many f d) :
    2 ^ Fintype.card I * d = (errors p f).card * (Fintype.card I + d) ↔
      Extremal p f d := by
  rw [← total (p := p) (f := f),add_mul,mul_add,Nat.add_right_cancel_iff]
  constructor
  · intro he
    have hh := lower h p
    have hu := upper p f
    rw [← edge_sum hp] at hu
    have ha := le_antisymm hh (hu.trans_eq he.symm)
    have hb := ha.symm.trans he
    rw [edge_sum hp] at hb
    have ha' : ∑ _x ∈ hits p f, d = ∑ x ∈ hits p f, (free f x).card := by simpa using ha
    have hb' : ∑ x ∈ errors p f, (free f x).card = ∑ _x ∈ errors p f, Fintype.card I := by
      simpa using hb
    refine ⟨fun x hx => ((sum_eq_sum_iff_of_le (fun z _ => h z)).mp ha'
      x ((mem_hit x).mpr hx)).symm,?_⟩
    intro x hx i
    have hc := (sum_eq_sum_iff_of_le (fun z _ => card_le_univ (free f z))).mp hb'
      x ((mem_error x).mpr hx)
    apply (mem_free x i).mp
    rw [eq_univ_of_card _ hc]
    exact mem_univ i
  intro he
  have hh (x : I → Bool) (hx : x ∈ errors p f) : free f x = univ :=
    eq_univ_of_forall (fun i => (mem_free x i).mpr (he.isolated x ((mem_error x).mp hx) i))
  have hs := edge_sum (f := f) hp
  rw [sum_congr rfl (fun x hx => he.regular x ((mem_hit x).mp hx)),
    sum_congr (s₁ := errors p f) rfl (fun x hx => congrArg card (hh x hx))] at hs
  simpa using hs

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
