import MettapediaFourColor.MicroPersistent

/-!
# The nine-instruction join for the five junction laws

Use the indices read from the challenge and its Dedukti consumer.
The first five instructions establish the true conjunction once.
Each further substitution joins two published results using the
appropriate definition from the snapshot.
-/

namespace FourColor.MicroLink

open Mettapedia.Languages.Micromath
open InstructionSemantics PersistentReplay ModelExtension
open Mettapedia.GSLT.Compilation.Correctness.SetHistory

set_option autoImplicit false

def junctionLayout : Layout := ⟨186,0,190,327,by decide,by decide⟩

def both : Claim := ⟨8,3,8,8⟩

theorem pair {r : Table} {a b k i j d m : Nat}
    (defn : r d = some ⟨k,3,a,b⟩) (left : r i = some (conclusion a))
    (right : r j = some (conclusion b)) (common : r m = some both) :
    evaluate r (.subst2 d i j m) = some (conclusion k) := by
  simp [evaluate,defn,left,right,common,substitute2?,Substitute2Guard,conclusion,both]

def joinFive : List Instruction :=
  [.infer (.proj2 8 1) 198, .infer (.proj1 8 1) 199,
   .infer (.subst2 6 198 198 6) 200, .infer (.subst2 7 200 200 7) 201,
   .infer (.subst1 13 199 201 199) 202, .infer (.subst2 186 193 194 202) 203,
   .infer (.subst2 187 203 195 202) 204, .infer (.subst2 188 196 197 202) 205,
   .infer (.subst2 189 204 205 202) 206]

structure Inputs (r : Table) : Prop where
  ax6 : r 6 = some ⟨7,7,1,1⟩
  ax7 : r 7 = some ⟨8,2,7,7⟩
  ax13 : r 13 = some ⟨0,3,0,8⟩
  d1 : r 186 = some ⟨183,3,70,115⟩
  d2 : r 187 = some ⟨184,3,183,141⟩
  d3 : r 188 = some ⟨185,3,168,182⟩
  d4 : r 189 = some ⟨186,3,184,185⟩
  carry : r 193 = some (conclusion 70)
  request : r 194 = some (conclusion 115)
  reverse : r 195 = some (conclusion 141)
  chain : r 196 = some (conclusion 168)
  flow : r 197 = some (conclusion 182)

theorem write {r : Table} {a : Inference} {c : Claim} {d : Nat} {tail : List Instruction}
    (h : evaluate r a = some c) :
    suffix r (.infer a d :: tail) = suffix (Function.update r d (some c)) tail := by
  rw [suffix, h]
  rfl

theorem junction {r : Table} (h : Inputs r) :
    ∃ q, suffix r joinFive = some q ∧ q 206 = some (conclusion 186) := by
  let r1 := Function.update r 198 (some (projectionSecond 8 1))
  let r2 := Function.update r1 199 (some (projectionFirst 8 1))
  let r3 := Function.update r2 200 (some (⟨7,7,8,1⟩ : Claim))
  let r4 := Function.update r3 201 (some (⟨8,8,8,1⟩ : Claim))
  let r5 := Function.update r4 202 (some both)
  let r6 := Function.update r5 203 (some (conclusion 183))
  let r7 := Function.update r6 204 (some (conclusion 184))
  let r8 := Function.update r7 205 (some (conclusion 185))
  have p : evaluate r2 (.subst2 6 198 198 6) = some ⟨7,7,8,1⟩ := by
    simp [evaluate,r2,r1,h.ax6,substitute2?,Substitute2Guard,projectionSecond]
  have q : evaluate r3 (.subst2 7 200 200 7) = some ⟨8,8,8,1⟩ := by
    simp [evaluate,r3,r2,r1,h.ax7,substitute2?,Substitute2Guard]
  have b : evaluate r4 (.subst1 13 199 201 199) = some both := by
    simp [evaluate,r4,r3,r2,r1,h.ax13,substitute1?,Substitute1Guard,projectionFirst,both]
  have l : evaluate r5 (.subst2 186 193 194 202) = some (conclusion 183) := by
    apply pair (a := 70) (b := 115) <;> simp [r5,r4,r3,r2,r1,h.d1,h.carry,h.request]
  have m : evaluate r6 (.subst2 187 203 195 202) = some (conclusion 184) := by
    apply pair (a := 183) (b := 141) <;> simp [r6,r5,r4,r3,r2,r1,h.d2,h.reverse]
  have n : evaluate r7 (.subst2 188 196 197 202) = some (conclusion 185) := by
    apply pair (a := 168) (b := 182) <;> simp [r7,r6,r5,r4,r3,r2,r1,h.d3,h.chain,h.flow]
  have f : evaluate r8 (.subst2 189 204 205 202) = some (conclusion 186) := by
    apply pair (a := 184) (b := 185) <;> simp [r8,r7,r6,r5,r4,r3,r2,r1,h.d4]
  refine ⟨Function.update r8 206 (some (conclusion 186)),?_,Function.update_self _ _ _⟩
  change suffix r2 (joinFive.drop 2) = _
  simp only [joinFive,List.drop_succ_cons,List.drop_zero]
  rw [write p,write q,write b,write l,write m,write n,write f]
  rfl

end FourColor.MicroLink
