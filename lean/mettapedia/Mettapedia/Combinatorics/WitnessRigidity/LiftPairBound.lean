import Mettapedia.Combinatorics.WitnessRigidity.LiftRectangle

/-!
# A bound for pair-dependent corrections

Over the ternary field, suppose all inputs with zero x and nonzero y
at some site are rejected. Give each nonzero single letter a fixed
witness. At a double allow their sum plus a multiple of one shared
vector. If this scalar depends only on the two sites, m ≤ k+1.
Only four of the six nonzero letters at each site are used.
-/

open Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

abbrev Point (I Z : Type*) := Vec I × Vec I × Z

def vertical (I Z : Type*) [AddCommGroup Z] [Module F Z] : Z →ₗ[F] Point I Z where
  toFun z := (0,0,z)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

namespace PairShift

variable {I Y Z : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {q : Point I Z → Y}

def atSite (L : I → F → F → Z) (i : I) (a b : F) : Point I Z :=
  (Pi.single i a,Pi.single i b,L i a b)

def block (L : I → F → F → Z) (i : I) : Four (Point I Z) :=
  ⟨atSite L i 1 0,atSite L i (-1) 0,atSite L i 1 1,atSite L i (-1) 1⟩

omit [AddCommGroup Z] [Module F Z] in
theorem member {L : I → F → F → Z} {i : I} {x} (h : (block L i).mem x) :
    ∃ a b, a ≠ 0 ∧ (b = 0 ∨ b = 1) ∧ x = atSite L i a b := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨1,0,one_ne_zero,.inl rfl,rfl⟩
  · exact ⟨-1,0,neg_ne_zero.mpr one_ne_zero,.inl rfl,rfl⟩
  · exact ⟨1,1,one_ne_zero,.inr rfl,rfl⟩
  · exact ⟨-1,1,neg_ne_zero.mpr one_ne_zero,.inr rfl,rfl⟩

omit [Module F Z] in
theorem forbidden (L : I → F → F → Z) (i : I) :
    (block L i).v.1 i = 0 ∧ (block L i).v.2.1 i = 1 := by
  simp [Four.v,Four.p,Four.t,block,atSite]
  exact (show (-1:F) + -1 = 1 by decide)

theorem vert (L : I → F → F → Z) (i : I) :
    ∃ a b, vertical I Z a = (block L i).s ∧ vertical I Z b = (block L i).r := by
  refine ⟨(block L i).s.2.2,(block L i).r.2.2,?_,?_⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ext j <;>
      simp [vertical,Four.s,Four.r,Four.p,Four.t,block,atSite,Pi.single_apply]
  split <;> simp

theorem bound [Fintype I] [Module.Finite F Z]
    (quad : Quadratic q) (zero : q 0 = 0)
    (sound : ∀ p, q p = 0 → Valid p.1 p.2.1)
    (L : I → F → F → Z) (E : Z) (c : I → I → F)
    (sym : ∀ i j, c i j = c j i)
    (ok : ∀ i a b, a ≠ 0 → (b = 0 ∨ b = 1) → q (atSite L i a b) = 0)
    (two : ∀ i j, i ≠ j → ∀ a b u v : F, a ≠ 0 → (b = 0 ∨ b = 1) →
      u ≠ 0 → (v = 0 ∨ v = 1) →
      q (atSite L i a b + atSite L j u v + c i j • vertical I Z E) = 0) :
    Fintype.card I ≤ finrank F Z + 1 := by
  have bad (i : I) (p : Point I Z) (x : p.1 i = 0) (y : p.2.1 i = 1) : q p ≠ 0 :=
    fun h => one_ne_zero (y.symm.trans (sound p h i x))
  refine Rectangle.bound (q := q) (I := I) ⟨quad,zero,vertical I Z,E,block L,c,sym,vert L,
    ?_,?_,?_,?_,?_⟩
  · intro i x h
    obtain ⟨a,b,t,u,rfl⟩ := member h
    exact ok _ _ _ t u
  · intro i j ne x hx y hy
    obtain ⟨a,b,t,u,rfl⟩ := member hx
    obtain ⟨l,m,v,w,rfl⟩ := member hy
    exact two _ _ ne _ _ _ _ t u v w
  · exact fun i => bad i _ (forbidden L i).1 (forbidden L i).2
  · intro i j ne
    apply bad i <;> simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,
      (forbidden L i).1,(forbidden L i).2] <;> simp [block,atSite,ne]
  intro i j k ij ik _
  apply bad i <;> simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,
    (forbidden L i).1,(forbidden L i).2] <;> simp [block,atSite,ij,ik,vertical]

theorem trits [Fintype I] {J : Type*} [Fintype J] {q : Point I (Vec J) → Y}
    (quad : Quadratic q) (zero : q 0 = 0) (exactly : Exact q)
    (L : I → F → F → Vec J) (E : Vec J) (c : I → I → F)
    (sym : ∀ i j, c i j = c j i)
    (ok : ∀ i a b, a ≠ 0 → q (atSite L i a b) = 0)
    (two : ∀ i j, i ≠ j → ∀ a b u v : F, a ≠ 0 → u ≠ 0 →
      q (atSite L i a b + atSite L j u v + c i j • vertical I (Vec J) E) = 0) :
    Fintype.card I ≤ Fintype.card J + 1 := by
  classical
  simpa only [finrank_pi] using bound quad zero
    (fun p h => (exactly ..).mp ⟨p.2.2,h⟩) L E c sym
    (fun i a b h _ => ok i a b h)
    (fun i j n a b u v h _ g _ => two i j n a b u v h g)

end PairShift
end Mettapedia.Combinatorics.WitnessRigidity.Lift
