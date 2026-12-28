import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetPack

/-!
# Monotone ternary compositions with independently priced branches
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

structure Full (X : Type*) extends Block X where
  size : raw.card ≤ width
  lo : X
  hi : X
  bottom : ∀ x, Seen raw lo x
  top : ∀ x, Seen raw x hi
  zero : out lo = false
  one : out hi = true
  mono : ∀ ⦃x y⦄, Seen raw x y → out x ≤ out y

/-- Kardeş's two restriction identities (Remark 2.2). -/
structure Rule where
  op : Bool → Bool → Bool → Bool
  left : ∀ a, op a false true = a
  right : ∀ b, op true b false = b
  mono : ∀ a b c x y z, a ≤ x → b ≤ y → c ≤ z → op a b c ≤ op x y z

def majority : Rule where
  op a b c := (a && b) || (a && c) || (b && c)
  left := by decide
  right := by decide
  mono := by decide

def asymmetric : Rule where
  op a b c := a && (b || c)
  left := by decide
  right := by decide
  mono := by decide

theorem Rule.guard (t : Rule) (c : Bool) : t.op true false c = c := by
  cases c
  · exact t.right _
  · exact t.left _

theorem Rule.diagonal (t : Rule) (b : Bool) : t.op b b b = b := by
  cases b
  · exact le_antisymm ((t.mono _ _ _ true false false (by decide) le_rfl le_rfl).trans_eq
      (t.right _)) (Bool.false_le _)
  · exact le_antisymm (Bool.le_true _) ((t.left true).symm.trans_le
      (t.mono _ _ _ _ _ _ le_rfl (by decide) le_rfl))

variable (t : Rule) (A : Full X) (B : Full Y) (C : Full Z)

def combine (x : X × Y × Z) := t.op (A.out x.1) (B.out x.2.1) (C.out x.2.2)

theorem sliceX (z : Z) (hz : C.out z = true) :
    combine t A B C ∘ (fun u => (u,B.lo,z)) = A.out := by
  funext u
  simp only [Function.comp_apply,combine,B.zero,hz,t.left]

theorem sliceY (z : Z) (hz : C.out z = false) :
    combine t A B C ∘ (fun u => (A.hi,u,z)) = B.out := by
  funext u
  simp only [Function.comp_apply,combine,A.one,hz,t.right]

theorem sliceZ : combine t A B C ∘ (fun u => (A.hi,B.lo,u)) = C.out := by
  funext u
  simp only [Function.comp_apply,combine,A.one,B.zero,t.guard]

theorem low : combine t A B C (A.lo,B.lo,C.lo) = false := by
  simp only [combine,A.zero,B.zero,C.zero,t.diagonal]

theorem high : combine t A B C (A.hi,B.hi,C.hi) = true := by
  simp only [combine,A.one,B.one,C.one,t.diagonal]

def fork : Full (X × Y × Z) where
  raw := pack A.raw B.raw C.raw
  out := combine t A B C
  width := A.width + B.width + C.width
  needed := essential_pack A.toBlock B.toBlock C.toBlock (sliceX t A B C _ C.one)
    (sliceY t A B C _ C.zero) (sliceZ t A B C)
  varies := ⟨_,_,fun h => Bool.false_ne_true
    ((low t A B C).symm.trans (h.trans (high t A B C)))⟩
  size := (pack_card _ _ _).trans (Nat.add_le_add (Nat.add_le_add A.size B.size) C.size)
  lo := (A.lo,B.lo,C.lo)
  hi := (A.hi,B.hi,C.hi)
  bottom x := seen_pack (A.bottom _) (B.bottom _) (C.bottom _)
  top x := seen_pack (A.top _) (B.top _) (C.top _)
  zero := low _ _ _ _
  one := high _ _ _ _
  mono := by
    intro x y he
    apply t.mono
    · exact A.mono fun p hp => he _ (mem_union_left _
        (mem_union_left _ (mem_image.mpr ⟨p,hp,rfl⟩)))
    · exact B.mono fun p hp => he _ (mem_union_left _
        (mem_union_right _ (mem_image.mpr ⟨p,hp,rfl⟩)))
    · exact C.mono fun p hp => he _ (mem_union_right _ (mem_image.mpr ⟨p,hp,rfl⟩))

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
