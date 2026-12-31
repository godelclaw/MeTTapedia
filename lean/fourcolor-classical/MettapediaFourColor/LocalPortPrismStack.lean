import MettapediaFourColor.LocalPortPrismMarks

/-!
# A hand test on the marked colours

Push a letter unless it equals the top, in which case pop the top.
The operation is an involution on reduced stacks. The empty result
witnesses cancellation by adjacent equal pairs. Conversely every
such cancellation works with arbitrary involutions.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}

abbrev Stack := {l : List Ink // l.IsChain (· ≠ ·)}

def pushPop (x : Ink) : List Ink → List Ink
  | [] => [x]
  | y :: l => if y = x then l else x :: y :: l

theorem reduced (x : Ink) (l : List Ink) (good : l.IsChain (· ≠ ·)) :
    (pushPop x l).IsChain (· ≠ ·) := by
  cases l with
  | nil => simp [pushPop]
  | cons y l =>
    by_cases same : y = x
    · simp only [pushPop,ite_eq_left same]
      exact good.tail
    simp [pushPop,same,Ne.symm same,good]

theorem twice (x : Ink) (l : List Ink) (good : l.IsChain (· ≠ ·)) :
    pushPop x (pushPop x l) = l := by
  cases l with
  | nil => simp [pushPop]
  | cons y l =>
    by_cases same : y = x
    · subst y
      cases l with
      | nil => simp [pushPop]
      | cons z l =>
        have ne : x ≠ z := (List.isChain_cons_cons.mp good).1
        simp [pushPop,ne.symm]
    simp [pushPop,same]

def stackOp (x : Ink) : Equiv.Perm Stack where
  toFun l := ⟨pushPop x l.val,reduced x l.val l.property⟩
  invFun l := ⟨pushPop x l.val,reduced x l.val l.property⟩
  left_inv l := Subtype.ext (twice _ _ l.property)
  right_inv l := Subtype.ext (twice _ _ l.property)

def clear : Stack := ⟨[],by simp⟩

def stack (l : List Ink) := l.foldr pushPop []

theorem read_stack (l : List Ink) : ((l.map stackOp).prod clear).val = stack l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply]
    change pushPop x ((l.map stackOp).prod clear).val = pushPop x (stack l)
    rw [ih]

/-- Delete equal neighbours. A pop first reduces the suffix, then
deletes its exposed letter together with the preceding one. -/
inductive Delete : List Ink → List Ink → Prop
  | empty : Delete [] []
  | keep (x : Ink) {l r : List Ink} : Delete l r → Delete (x::l) (x::r)
  | pop {x : Ink} {l r : List Ink} : Delete l (x::r) → Delete (x::l) r

theorem trace (l : List Ink) : Delete l (stack l) := by
  induction l with
  | nil => exact .empty
  | cons x l ih =>
    change Delete _ (pushPop x (stack l))
    cases h : stack l with
    | nil => rw [h] at ih; exact .keep x ih
    | cons y ys =>
      rw [h] at ih
      rw [pushPop]
      split
      · rename_i eq; subst y; exact .pop ih
      exact .keep _ ih

theorem Delete.sound {l r : List Ink} (h : Delete l r)
    {G : Type*} [Group G] (F : Ink → G) (invol : ∀ a, (F a)⁻¹ = F a) :
    (l.map F).prod = (r.map F).prod := by
  induction h with
  | empty => rfl
  | keep x h ih => rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih]
  | @pop x l r h ih =>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons]
    simpa only [invol x] using inv_mul_cancel_left (F x) (r.map F).prod

theorem stack_iff (l : List Ink) : stack l = [] ↔ Delete l [] := by
  constructor
  · intro h; exact h ▸ trace l
  intro h
  rw [← read_stack,h.sound stackOp (fun _ => rfl)]
  rfl

end
end FourColor.Augment.Local.Port.Dual.Prism
