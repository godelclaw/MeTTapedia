import Mettapedia.Combinatorics.WitnessRigidity.TurnBasis

/-!
# Derivative data retained under a change of centre
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Turn
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
variable {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {i j k : I}

abbrev A (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) :=
  radial (jacobian L B c) c

abbrev D (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) :=
  vertical (jacobian L B c)

structure Pattern (a v : I → Y) : Prop where
  match_of_both : ∀ i, v i ≠ 0 → a i ≠ 0 → ∃ j, Link v i j
  same : ∀ ⦃i j⦄, Link v i j → a i = a j
  unique : ∀ ⦃i j k⦄, Link v i j → Link v i k → j = k
  independent : ∀ ⦃i j⦄, j ≠ i → v i = 0 → ∀ t : F, a i ≠ t • v j
  active : ∀ ⦃i j⦄, Link v i j → a i ≠ 0

variable [Fintype I]

structure Test (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) : Prop where
  sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y
  cap : ∀ c, signs c → finrank F (jacobian L B c).range ≤ Fintype.card I

theorem exclude {a v : I → Y} (h : Sound F a v) (n : j ≠ i)
    (e : v i = 0) (t : F) : a i ≠ t • v j := by
  intro u
  let b := unit i + (-t) • (unit j : I → F)
  have w : ∑ l, ((unit i l : F) • a l + b l • v l) = 0 := by
    simp [b,unit,Pi.single_apply,add_smul,ite_smul,sum_add_distrib,e,u]
  obtain ⟨l,r,g,_⟩ := h (unit i) b w i (by simp [unit]) (by simp [b,unit,n.symm])
  simp [unit,r] at g

theorem Test.pattern (p : Test d L B) (s : signs c) :
    Pattern (A L B c) (D L B c) := by
  obtain ⟨u,T,ind,r,h⟩ := rigidity d L B p.sep c s (p.cap c s)
  let J := (jacobian L B c).rangeRestrict
  have lift {i j} (l : Link (D L B c) i j) : Link (vertical J) i j := by
    obtain ⟨n,a,t,b,q⟩ := l
    exact ⟨n,fun e => a (congrArg Subtype.val e),t,b,Subtype.ext q⟩
  have same {i j} (l : Link (D L B c) i j) : A L B c i = A L B c j := by
    have z := edge ind r h (lift l)
    cases e : u i
    · have a : u j = true := by simpa [e] using (h.colors z).symm
      exact congrArg Subtype.val (r.block h (h.swap z) a).1
    · exact congrArg Subtype.val (r.block h z e).1.symm
  refine ⟨?_,fun _ _ l => same l,?_,?_,?_⟩
  · intro i a b
    obtain ⟨j,n,_,t,v,w⟩ := partners r h
      (show radial J c i ≠ 0 from fun e => b (congrArg Subtype.val e))
      (show vertical J i ≠ 0 from fun e => a (congrArg Subtype.val e))
    exact ⟨j,n,a,t,v,congrArg Subtype.val w⟩
  · intro i j k l m
    exact h.unique (h.swap (edge ind r h (lift l))) (h.swap (edge ind r h (lift m)))
  · intro i j n e t a
    exact exclude (sound d L B p.sep c s) n (Subtype.ext e) t (Subtype.ext a)
  · intro i j l e
    have z := edge ind r h (lift l)
    cases w : u i
    · have a : u j = true := by simpa [w] using (h.colors z).symm
      apply ind.ne_zero j
      simp only [select,a,↓reduceIte]
      exact Subtype.ext ((same l).symm.trans e)
    · apply ind.ne_zero i
      simp only [select,w,↓reduceIte]
      exact Subtype.ext e

end Mettapedia.Combinatorics.WitnessRigidity.Turn
