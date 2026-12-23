import Mettapedia.Combinatorics.WitnessRigidity.ReversibleFrontier
import Mettapedia.Combinatorics.WitnessRigidity.ReversibleDecode

/-!
# Exact populations admitted by carrying a subset

Each memory state of the least-member implementation admits all
k-element worlds extending its carried subset. A permutation realizing
the world can be followed by one rearranging the elements inside it.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset MulAction

variable {I A : Type*} [DecidableEq I] {s t : Finset I} {letter : A → Perm I}

def worlds (k : ℕ) (u : Finset I) := {z : Finset I | z.card = k ∧ u ⊆ z}

theorem worlds_move (k : ℕ) (t : Finset I) (g : Perm I) :
    worlds k (g • t) = g • worlds k t := by
  ext z
  constructor
  · rintro ⟨eq,sub⟩
    refine ⟨g⁻¹ • z,⟨(size _ _).trans eq,?_⟩,smul_inv_smul _ _⟩
    intro i hi
    have mem : g i ∈ z := sub (smul_mem_smul_finset hi)
    exact mem_smul_finset.mpr ⟨g i,mem,g.symm_apply_apply _⟩
  rintro ⟨v,⟨eq,sub⟩,rfl⟩
  exact ⟨(size _ _).trans eq,image_mono g sub⟩

theorem reach_both (sub : t ⊆ s) (u : orbit (Perm I) t) {z : Finset I}
    (mem : z ∈ worlds s.card u.val) :
    ∃ g : Perm I, g • s = z ∧ g • t = u.val := by
  obtain ⟨h,e⟩ := move mem.1.symm
  have sub' : h • t ⊆ z := e ▸ (show h • t ⊆ h • s from image_mono h sub)
  have sizeU : u.val.card = t.card := by
    obtain ⟨_,g,rfl⟩ := u
    exact size ..
  obtain ⟨p,hp,qs⟩ := inside sub' mem.2 ((size h t).trans sizeU.symm)
  exact ⟨p*h,by rw [mul_smul,e,hp],by rw [mul_smul,qs]⟩

section Ordered
variable {J : Type*} [LinearOrder J] {z a : Finset J} {read : A → Perm J}

theorem full_support (gen : generates read) (ne : a.Nonempty) (sub : a ⊆ z)
    (u : orbit (Perm J) a) :
    support read z (minimum read ne) u = worlds z.card u.val := by
  ext v
  constructor
  · rintro ⟨l,rfl,rfl⟩
    exact ⟨size ..,(content ne sub l).1⟩
  intro mem
  obtain ⟨g,gs,gt⟩ := reach_both sub u mem
  obtain ⟨l,rfl⟩ := gen g
  refine ⟨l,Subtype.ext ?_,gs⟩
  rw [minimum_walk]
  exact gt

end Ordered

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
