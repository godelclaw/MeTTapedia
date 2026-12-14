import MettapediaFourColor.SixteenContact
import Mettapedia.GSLT.Core.NonFactorization

/-! Two copies of one six-vertex arm meet along two actual edges. -/

namespace FourColor.SixteenContact
abbrev C := Fin 4

/-- Two opposed triangles and two outer tips. The outputs e,f meet the next arm. -/
def Arm (a b c d x y u v e f : C) : Prop :=
  x ≠ a ∧ x ≠ b ∧ y ≠ c ∧ y ≠ d ∧ u ≠ a ∧ v ≠ c ∧ u ≠ v ∧
  x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧
  e ≠ b ∧ e ≠ c ∧ e ≠ x ∧ e ≠ v ∧ f ≠ a ∧ f ≠ d ∧ f ≠ y ∧ f ≠ u

def Allowed (a b c d : C) : Prop :=
  (c = b ∧ d = a) ∨ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)

/-- A partial report of the ordered colours exposed by an arm.
Only the entries needed for obstructing a gluing are retained. -/
def Report (a b c d e f : C) : Prop :=
  (a = c → b ≠ d ∧ e = d ∧ f = b) ∧ (b = d → e = a ∨ f = c) ∧
  (b = c → a ≠ d → (e = a ∧ f ≠ b) ∨ (e = d ∧ f = b)) ∧
  (a = d → b ≠ c → (e = a ∧ f = b) ∨ (e ≠ a ∧ f = c)) ∧
  e ≠ b ∧ e ≠ c ∧ f ≠ a ∧ f ≠ d

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 180000 in
-- Synthesis builds a nested finite decision procedure for the guarded arm.
private theorem check : ∀ a b c d : C, a ≠ b ∧ c ≠ d →
    ∀ u v : C, u ≠ a ∧ v ≠ c ∧ u ≠ v →
    ∀ x : C, x ≠ a ∧ x ≠ b ∧ x ≠ u ∧ x ≠ v →
    ∀ y : C, y ≠ c ∧ y ≠ d ∧ y ≠ u ∧ y ≠ v →
    ∀ e : C, e ≠ b ∧ e ≠ c ∧ e ≠ x ∧ e ≠ v →
    ∀ f : C, f ≠ a ∧ f ≠ d ∧ f ≠ y ∧ f ≠ u → Report a b c d e f := by
  unfold Report
  decide +kernel

variable {a b c d x y u v e f r s t w k l : C}

theorem report (ab : a ≠ b) (cd : c ≠ d) (arm : Arm a b c d x y u v e f) :
    Report a b c d e f := by
  obtain ⟨xa,xb,yc,yd,ua,vc,uv,xu,xv,yu,yv,eb,ec,ex,ev,fa,fd,fy,fu⟩ := arm
  exact check a b c d ⟨ab,cd⟩ u v ⟨ua,vc,uv⟩ x ⟨xa,xb,xu,xv⟩ y ⟨yc,yd,yu,yv⟩
    e ⟨eb,ec,ex,ev⟩ f ⟨fa,fd,fy,fu⟩

private theorem fourth : ∀ a b c i j : C, a ≠ b → a ≠ c → b ≠ c →
    i ≠ a → i ≠ b → i ≠ c → j ≠ a → j ≠ b → j ≠ c → i = j := by decide +kernel

private theorem cross (ab : a ≠ b) (cd : c ≠ d) (left : Report a b c d e f)
    (right : Report b a d c l k) (p : e ≠ k) (q : f ≠ l) (bc : b = c) : a = d := by
  subst c
  by_contra ad
  obtain ⟨_,_,L,_,_,_,fa,fd⟩ := left
  obtain ⟨_,_,_,R,la,ld,_,_⟩ := right
  rcases L rfl ad with ⟨ea,fb⟩ | ⟨ed,fb⟩
  · rcases R rfl ad with ⟨_,ka⟩ | ⟨lb,_⟩
    · exact p (ea.trans ka.symm)
    · exact q (fourth a b d f l ab ad cd fa fb fd la lb ld)
  · rcases R rfl ad with ⟨lb,_⟩ | ⟨_,kd⟩
    · exact q (fb.trans lb.symm)
    · exact p (ed.trans kd.symm)

theorem join (ab : a ≠ b) (cd : c ≠ d) (left : Report a b c d e f)
    (right : Report b a d c l k) (p : e ≠ k) (q : f ≠ l) :
    Allowed a b c d := by
  by_cases bc : b = c
  · exact Or.inl ⟨bc.symm,(cross ab cd left right p q bc).symm⟩
  have ad : a ≠ d := fun eq => bc (cross ab.symm cd.symm right left q.symm p.symm eq)
  refine Or.inr ⟨?_,ad,bc,?_⟩
  · intro ac
    have ⟨_,ed,fb⟩ := left.1 ac
    exact (right.2.1 ac).elim (fun lb => q (fb.trans lb.symm))
      (fun kd => p (ed.trans kd.symm))
  · intro bd
    have ⟨_,lc,ka⟩ := right.1 bd
    exact (left.2.1 bd).elim (fun ea => p (ea.trans ka.symm))
      (fun fc => q (fc.trans lc.symm))

theorem necessary (z : graph.Coloring C) :
    Allowed (z 1) (z 5) (z 10) (z 14) := by
  have left : Arm (z 1) (z 5) (z 10) (z 14) (z 0) (z 9) (z 2) (z 3) (z 4) (z 8) := by
    unfold Arm
    repeat' first | constructor | exact z.valid (by decide)
  have right : Arm (z 5) (z 1) (z 14) (z 10) (z 6) (z 15) (z 12) (z 13) (z 7) (z 11) := by
    unfold Arm
    repeat' first | constructor | exact z.valid (by decide)
  exact join (z.valid (by decide)) (z.valid (by decide))
    (report (z.valid (by decide)) (z.valid (by decide)) left)
    (report (z.valid (by decide)) (z.valid (by decide)) right)
    (z.valid (by decide)) (z.valid (by decide))

def Extends (a b c d : C) : Prop :=
  ∃ z : graph.Coloring C, z 1 = a ∧ z 5 = b ∧ z 10 = c ∧ z 14 = d

/-- Two templates. The false branch uses disjoint pairs, the true branch
uses opposite readings of the same pair. -/
def word (rev : Bool) : V → C :=
  if rev then ![2,0,3,0,3,1,3,2,1,2,1,2,0,1,0,3]
  else ![2,0,3,0,3,1,2,1,2,1,2,0,3,0,3,1]

private theorem valid : ∀ rev i j, graph.Adj i j → word rev i ≠ word rev j := by
  decide +kernel

private theorem rename (ab : a ≠ b) (cd : c ≠ d)
    (other : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Function.Injective (![a,b,c,d] : C → C) := by
  intro i j
  obtain ⟨ac,ad,bc,bd⟩ := other
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ab, Ne.symm cd] <;> grind

private def field (rev : Bool) (p : C → C) (inj : Function.Injective p) :
    graph.Coloring C := .mk (fun i => p (word rev i)) fun {i j} e => inj.ne (valid rev i j e)

theorem exact_relation (ab : a ≠ b) (cd : c ≠ d) : Extends a b c d ↔ Allowed a b c d := by
  constructor
  · rintro ⟨z,rfl,rfl,rfl,rfl⟩
    exact necessary z
  · rintro (⟨rfl,rfl⟩ | diff)
    · have unused : ∀ i j : C, i ≠ j → ∃ m n : C,
          m ≠ n ∧ i ≠ m ∧ i ≠ n ∧ j ≠ m ∧ j ≠ n := by decide +kernel
      obtain ⟨m,n,ne,disjoint⟩ := unused _ _ ab
      exact ⟨field true _ (rename ab ne disjoint),rfl,rfl,rfl,rfl⟩
    · exact ⟨field false _ (rename ab cd diff),rfl,rfl,rfl,rfl⟩

open Mettapedia.GSLT.Core.NonFactorization

/-- The palette as an unordered set loses the orientation at the second edge. -/
theorem forget_order_fails :
    ¬ Factors (fun p : C × C => ({p.1,p.2} : Finset C))
      (fun p => Extends 0 1 p.1 p.2) := by
  intro factors
  have same := factors.constantOnFibers (0,1) (1,0) (by decide)
  have no : ¬ Extends 0 1 0 1 := by
    rw [exact_relation (by decide) (by decide)]
    simp [Allowed]
  have yes : Extends 0 1 1 0 :=
    (exact_relation (by decide) (by decide)).mpr (Or.inl ⟨rfl,rfl⟩)
  exact no (same.mpr yes)

end FourColor.SixteenContact
