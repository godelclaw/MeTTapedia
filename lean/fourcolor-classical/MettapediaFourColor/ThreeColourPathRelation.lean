import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Forall2
import Mathlib.Tactic

/-!
# Exact joint endpoint relations for paths with two-colour lists

All internal lists omit one of three colours. Eliminating a vertex keeps
the relation between both endpoints, rather than two marginal possibilities.
After a nonempty path the missing endpoint pairs are either one pair,
two diagonal pairs, two opposite pairs, or none. This structural invariant
is independent of the path length and of the order of its omitted colours.

The elementary transition and triangle facts below concern three colours
and four forms of relation. There is no per-length colouring certificate.
-/

namespace FourColor.ThreeColourPathRelation

abbrev Palette := Fin 3

inductive Shape
  | edge
  | full
  | single (left right : Palette)
  | pair (left right : Palette) (diagonal : Bool)
  deriving DecidableEq, Fintype

def Valid : Shape → Prop
  | .pair a b _ => a ≠ b
  | _ => True

instance : DecidablePred Valid := fun s => by cases s <;> unfold Valid <;> infer_instance

def Allows : Shape → Palette → Palette → Prop
  | .edge,s,t => s ≠ t
  | .full,_,_ => True
  | .single a b,s,t => ¬ (s = a ∧ t = b)
  | (.pair a b true),s,t => ¬ ((s = a ∧ t = a) ∨ (s = b ∧ t = b))
  | (.pair a b false),s,t => ¬ ((s = a ∧ t = b) ∨ (s = b ∧ t = a))

instance (r : Shape) : DecidableRel (Allows r) := by
  cases r with
  | edge => unfold Allows; infer_instance
  | full => unfold Allows; infer_instance
  | single a b => unfold Allows; infer_instance
  | pair a b d => cases d <;> unfold Allows <;> infer_instance

def third (a b : Palette) : Palette := -(a + b)

def transpose : Shape → Shape
  | .single a b => .single b a
  | s => s

def append (b : Palette) : Shape → Shape
  | .edge => .pair (b + 1) (b + 2) false
  | .full => .full
  | .single u v => if v = b then .full else .single u (third b v)
  | .pair u v d =>
    if b = u then
      if d then .single v (third b v) else .single u (third b v)
    else if b = v then
      if d then .single u (third b u) else .single v (third b u)
    else .pair u v (!d)

def prepend (b : Palette) (s : Shape) : Shape := transpose (append b (transpose s))

theorem transpose_valid : ∀ r : Shape, Valid r → Valid (transpose r) := by decide +kernel

theorem transpose_allows : ∀ r : Shape, ∀ s t : Palette,
    Allows (transpose r) s t ↔ Allows r t s := by decide +kernel

theorem append_valid : ∀ r : Shape, Valid r → ∀ b : Palette, Valid (append b r) := by
  decide +kernel

theorem append_allows : ∀ r : Shape, Valid r → ∀ b s t : Palette,
    Allows (append b r) s t ↔ ∃ c : Palette, Allows r s c ∧ c ≠ b ∧ c ≠ t := by
  decide +kernel

theorem prepend_valid (r : Shape) (valid : Valid r) (b : Palette) :
    Valid (prepend b r) := transpose_valid _ (append_valid _ (transpose_valid _ valid) b)

theorem prepend_allows (r : Shape) (valid : Valid r) (b s t : Palette) :
    Allows (prepend b r) s t ↔ ∃ c : Palette, c ≠ s ∧ c ≠ b ∧ Allows r c t := by
  rw [prepend,transpose_allows,append_allows _ (transpose_valid _ valid)]
  simp_rw [transpose_allows]
  tauto

theorem prepend_nonedge : ∀ r : Shape, ∀ b : Palette, prepend b r ≠ .edge := by
  decide +kernel

def summary : List Palette → Shape
  | [] => .edge
  | b :: bs => prepend b (summary bs)

theorem summary_valid (bs : List Palette) : Valid (summary bs) := by
  induction bs with
  | nil => trivial
  | cons b bs ih => exact prepend_valid _ ih _

theorem summary_nonedge (b : Palette) (bs : List Palette) : summary (b :: bs) ≠ .edge :=
  prepend_nonedge _ _

def Feasible : List Palette → Palette → Palette → Prop
  | [],s,t => s ≠ t
  | b :: bs,s,t => ∃ c : Palette, c ≠ s ∧ c ≠ b ∧ Feasible bs c t

theorem summary_exact (bs : List Palette) (s t : Palette) :
    Allows (summary bs) s t ↔ Feasible bs s t := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [summary,prepend_allows _ (summary_valid bs)]
    simp_rw [ih]
    rfl

/-- This keeps all three vertices of the closing triangle in one choice.
The two path relations are tested jointly. -/
theorem triangle : ∀ up down : Shape, Valid up → Valid down → up ≠ .edge →
    ∀ blocked : Palette, ∃ a b c : Palette,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ blocked ∧ Allows up a b ∧ Allows down c b := by
  decide +kernel

/-- A chord beside a shared junction can be closed uniformly. The upper
path is nonempty; the remaining lower path may have arbitrary length. -/
theorem triangle_paths (first : Palette) (upper lower : List Palette) (start : Palette) :
    ∃ a b c : Palette, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ start ∧
      Feasible (first :: upper) a b ∧ Feasible lower c b := by
  obtain ⟨a,b,c,hab,hac,hbc,hc,hu,hl⟩ :=
    triangle (summary (first :: upper)) (summary lower)
      (summary_valid _) (summary_valid _) (summary_nonedge _ _) start
  exact ⟨a,b,c,hab,hac,hbc,hc,(summary_exact _ _ _).mp hu,(summary_exact _ _ _).mp hl⟩

theorem feasible_list {bs : List Palette} {s t : Palette} (h : Feasible bs s t) :
    ∃ cs : List Palette, List.Forall₂ (· ≠ ·) cs bs ∧
      List.IsChain (· ≠ ·) (s :: cs ++ [t]) := by
  induction bs generalizing s with
  | nil => exact ⟨[],.nil,by simpa [Feasible] using h⟩
  | cons b bs ih =>
    obtain ⟨c,hcs,hcb,tail⟩ := h
    obtain ⟨cs,avoid,chain⟩ := ih tail
    exact ⟨c :: cs,.cons hcb avoid,by simpa using And.intro hcs.symm chain⟩

/-- Interpret the joint relation as an actual ordered path colouring.
The first vertex is the prescribed start; every later vertex has its
own omitted colour. The final edge reaches the prescribed end. -/
theorem realize {n : ℕ} (blocked : Fin n → Palette) (s t : Palette)
    (h : Feasible (List.ofFn blocked) s t) :
    ∃ c : Fin (n + 1) → Palette,
      c 0 = s ∧ (∀ i, c i.succ ≠ blocked i) ∧ c (Fin.last n) ≠ t ∧
      ∀ i j, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → c i ≠ c j := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun _ => s,rfl,fun i => Fin.elim0 i,?_,?_⟩
    · exact h
    · intro i j edge
      have hi := i.isLt
      have hj := j.isLt
      omega
  | succ n ih =>
    rw [List.ofFn_succ] at h
    obtain ⟨a,has,hab,tail⟩ := h
    obtain ⟨path,first,avoid,last,edges⟩ := ih (fun i => blocked i.succ) a tail
    refine ⟨Fin.cases s path,by simp,?_,?_,?_⟩
    · intro i
      simp only [Fin.cases_succ]
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [first] using hab
      · exact avoid j
    · rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl]
      simpa only [Fin.cases_succ] using last
    · intro i j
      refine Fin.cases ?_ (fun u => ?_) i
      · refine Fin.cases ?_ (fun v => ?_) j
        · intro edge; omega
        · intro edge
          have vz : v = 0 := Fin.ext (by simp only [Fin.val_zero,Fin.val_succ] at edge ⊢; omega)
          subst v
          simpa only [Fin.cases_zero,Fin.cases_succ,first] using has.symm
      · refine Fin.cases ?_ (fun v => ?_) j
        · intro edge
          have uz : u = 0 := Fin.ext (by simp only [Fin.val_zero,Fin.val_succ] at edge ⊢; omega)
          subst u
          simpa only [Fin.cases_zero,Fin.cases_succ,first] using has
        · intro edge
          simp only [Fin.cases_succ]
          exact edges u v (by simp only [Fin.val_succ] at edge; omega)

end FourColor.ThreeColourPathRelation
