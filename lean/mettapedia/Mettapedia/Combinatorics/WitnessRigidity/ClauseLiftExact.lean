import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftProtocol

/-!
# Sharp communication and partition bounds for every odd charge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

def Partition (h : U) (n : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (l : I → Label) (A : I → Finset E) (B : I → Finset Column),
    Fintype.card I = n ∧ (∀ i, Valid (Legal h) (l i) (A i) (B i)) ∧
    ∀ x y, ∃! i, x ∈ A i ∧ y ∈ B i

theorem tight (h : U) (p : Protocol) (ok : Correct h p) (e : p.depth ≤ 9) :
    p.leaves = 512 ∧ p.depth = 9 := by
  obtain ⟨a,b⟩ := lower h p ok
  have c := p.size.trans (Nat.pow_le_pow_right (by decide : 0 < 2) e)
  omega

theorem attained (h : U) :
    Correct h (protocol h) ∧ (protocol h).leaves = 512 ∧ (protocol h).depth = 9 :=
  ⟨correct h,tight h _ (correct h) (depth h).le⟩

theorem minimum (h : U) : IsLeast {n | Partition h n} 512 := by
  constructor
  · have e := tiles (protocol h) (Legal h) (correct h)
    rw [(attained h).2.1] at e
    exact e
  · intro n hn
    obtain ⟨I,_,l,A,B,rfl,ok,c⟩ := hn
    exact rectangles h l A B ok c

theorem protocol_minimum (h : U) :
    IsLeast {n | ∃ p : Protocol, Correct h p ∧ p.leaves = n} 512 ∧
    IsLeast {n | ∃ p : Protocol, Correct h p ∧ p.depth = n} 9 := by
  refine ⟨⟨⟨protocol h,correct h,(attained h).2.1⟩,?_⟩,⟨⟨protocol h,correct h,depth h⟩,?_⟩⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (lower h p hp).1
  · rintro _ ⟨p,hp,rfl⟩
    exact (lower h p hp).2

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
