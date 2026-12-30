import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignPacking

/-!
# Each pair occurs exactly once at the design density
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}
variable {E : Finset (I × I)}
variable {G : Type} [Fintype J] [Fintype G]


variable {P : J → I → G}

def onPair (P : J → I → G) (t : J) (e : I × I) (rev : Bool) : G × G :=
  if rev then (P t e.2,P t e.1) else (P t e.1,P t e.2)

def Copies.arc (h : Copies S E l P) (hs : Simple S E) (u : J × E × Bool) :
    (univ : Finset G).offDiag := by
  refine ⟨onPair P u.1 u.2.1.val u.2.2,?_⟩
  rcases u with ⟨t,⟨⟨i,j⟩,he⟩,b⟩
  obtain ⟨hl,hr⟩ := hs.ends _ _ he
  have hn : P t i ≠ P t j := by
    intro hh
    have := h.inj t hl hr hh
    subst j
    exact hs.oriented _ _ he he
  cases b
  · exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hn⟩
  · exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hn.symm⟩

theorem Copies.exactly (h : Copies S E l P) (hs : Simple S E)
    (hj : Fintype.card J = Fintype.card G * l)
    (hg : Fintype.card G = E.card * (2*l) + 1) :
    Function.Bijective (h.arc hs) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · rintro ⟨⟨x,y⟩,hh⟩
    obtain ⟨t,i,j,he,⟨hx,hy⟩|⟨hy,hx⟩⟩ := h.covers x y (mem_offDiag.mp hh).2.2
    · exact ⟨(t,⟨(i,j),he⟩,false),Subtype.ext (Prod.ext hx hy)⟩
    · exact ⟨(t,⟨(i,j),he⟩,true),Subtype.ext (Prod.ext hx hy)⟩
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_coe,Fintype.card_coe,offDiag_card,card_univ,hj]
    rw [← Nat.mul_sub_one,hg,Nat.add_sub_cancel]
    ring

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
