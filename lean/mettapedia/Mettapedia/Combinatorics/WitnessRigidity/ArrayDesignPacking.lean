import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignBalance

/-!
# All large admissible prime orders support balanced copies of the given graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}
variable {E : Finset (I × I)}


theorem Simple.pack (hs : Simple S E) {g : F} (h : Wheel E.card l g)
    (hp : S.card*(4*E.card)^(2*S.card+2) < Fintype.card F) :
    ∃ P : F × Fin l → I → F, Copies S E l P := by
  obtain ⟨f,hi,hh⟩ := hs.differences h hp
  have he := pow_ne_zero E.card h.ne
  refine ⟨place f (g^E.card),fun t => place_inj hi he t,?_,?_⟩
  · intro U hu x
    exact place_roles (hi.mono (by exact_mod_cast hu)) he x l
  · intro x y hxy
    obtain ⟨i,j,hij,k,hk|hk⟩ := hh _ (sub_ne_zero.mpr hxy.symm)
    · obtain ⟨t,ht⟩ := translate k hk
      exact ⟨t,i,j,hij,Or.inl ht⟩
    · rw [neg_sub] at hk
      obtain ⟨t,ht⟩ := translate k hk
      exact ⟨t,i,j,hij,Or.inr ht⟩

theorem Simple.large (hs : Simple S E) (he : 0 < E.card) (n : ℕ) :
    ∃ (p l : ℕ) (_ : Fact p.Prime), n < p ∧ 0 < l ∧ p = E.card*(2*l)+1 ∧
      ∃ P : ZMod p × Fin l → I → ZMod p, Copies S E l P := by
  obtain ⟨p,l,hp,hq,hl,hr⟩ := primes he (max n (S.card*(4*E.card)^(2*S.card+2)))
  let fp : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := wheels (F := ZMod p) he hl (by rwa [ZMod.card])
  exact ⟨p,l,fp,(max_lt_iff.mp hq).1,hl,hr,hs.pack hg
    (by rw [ZMod.card]; exact (max_lt_iff.mp hq).2)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
