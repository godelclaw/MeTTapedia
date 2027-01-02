import MettapediaFourColor.LocalPortMinoritySeeds

/-!
# Agreement on ten readings determines the whole distribution
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

def Restricted (N : Rim → ℤ) := ∀ w, N w ≠ 0 → Proper w ∧ Many w

theorem residual {N : Rim → ℤ} (name : Anonymous N) (live : Restricted N)
    (base : ∀ b k, N (seed b k) = 0) : Holds (r := 9) N rest := by
  intro x ne
  obtain ⟨proper,many⟩ := live _ ne
  have away (b : Bool) (k : Id) : ¬ Lit x (same (r := 9) (seed b k)) := by
    intro h
    obtain ⟨e,eq⟩ := same_perm (full b k) ((lit_same x _).mp h)
    apply ne
    rw [eq,name,base]
  rw [rest,lit_and,lit_and,lit_ring,lit_double,lit_drop,samples,lit_some]
  refine ⟨⟨proper,many⟩,?_⟩
  rintro ⟨k,h⟩
  exact ((lit_or _ _ _).mp h).elim (away false k) (away true k)

def centre (c : Ink) : Equiv.Perm Ink where
  toFun x := x + c
  invFun x := x + c
  left_inv := fun x => (show ∀ x c : Ink, x+c+c = x by decide +kernel) x c
  right_inv := fun x => (show ∀ x c : Ink, x+c+c = x by decide +kernel) x c

theorem zero {N : Rim → ℤ} (name : Anonymous N) (eq : Alternates N)
    (live : Restricted N) (base : ∀ b k, N (seed b k) = 0) (w : Rim) : N w = 0 := by
  let e := centre (w 0)
  have low : (e ∘ w) 0 = 0 :=
    (show ∀ c : Ink, c+c = 0 by decide +kernel) (w 0)
  obtain ⟨x,read⟩ := cover (r := 9) low
  rw [← name e w,← read]
  exact (residual name live base).exhaust eq solved x

theorem rigid {N M : Rim → ℤ} (a : Anonymous N) (b : Anonymous M)
    (c : Alternates N) (d : Alternates M) (l : Restricted N) (r : Restricted M)
    (h : ∀ t k, N (seed t k) = M (seed t k)) : N = M := by
  have an : Anonymous (N-M) := fun e w => by simp only [Pi.sub_apply,a e w,b e w]
  have alt : Alternates (N-M) := by
    intro x nz w i
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,c x nz,d x nz,sub_self]
  have live : Restricted (N-M) := by
    intro w ne
    by_cases v : N w = 0
    · exact r w (fun z => ne (by simp [v,z]))
    exact l w v
  funext w
  exact sub_eq_zero.mp (zero an alt live (fun t k => sub_eq_zero.mpr (h t k)) w)

end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
