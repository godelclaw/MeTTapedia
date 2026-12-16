import Mettapedia.Combinatorics.WitnessRigidity.Thresholds
import Mettapedia.Combinatorics.WitnessRigidity.SharpBand

/-!
# Simulating restriction codes with separate cost bounds

The two costs may have different realizers. Simulating each
independently lets us add as many fresh leaves as desired to a
mixed-sign outside gate without raising either cost.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

variable {c n P Q d m U V : ℕ} {D E : Diagram}

namespace Diagram

/-- Turn over the two prices when s is true. -/
def Sim (D E : Diagram) (s : Bool) : Prop :=
  ∃ f : D.Live → E.Live, Function.Surjective f ∧
    ∀ p x, ∃ y, E.cut y = Sum.map id f (D.cut x) ∧ E.bits p y ≤ D.bits (p ^^ s) x

theorem Sim.refl (D : Diagram) : D.Sim D false :=
  ⟨id,Function.surjective_id,fun p x => ⟨x,by simp,by simp⟩⟩

def branchMap {L R X Y : Type} (f : L → X) (g : R → Y) : Branch L R → Branch X Y :=
  Sum.map f (Sum.map g (Prod.map f g))

theorem map_step {L R X Y : Type} (f : L → X) (g : R → Y) (a : Bool)
    (x : Code L) (y : Code R) :
    step a (Sum.map id f x) (Sum.map id g y) = Sum.map id (branchMap f g) (step a x y) := by
  cases x <;> cases y <;> simp [step,branchMap] <;> split <;> rfl

variable {F G : Diagram} {s : Bool}

theorem Sim.join (h : D.Sim E s) (k : F.Sim G s) (a : Bool) :
    (node a D F).Sim (node a E G) s := by
  obtain ⟨f,hf,x⟩ := h
  obtain ⟨g,hg,y⟩ := k
  refine ⟨branchMap f g,?_,?_⟩
  · rintro (i|j|⟨i,j⟩)
    · obtain ⟨u,rfl⟩ := hf i
      exact ⟨.inl u,rfl⟩
    · obtain ⟨v,rfl⟩ := hg j
      exact ⟨.inr (.inl v),rfl⟩
    obtain ⟨u,rfl⟩ := hf i
    obtain ⟨v,rfl⟩ := hg j
    exact ⟨.inr (.inr (u,v)),rfl⟩
  rintro p ⟨u,v⟩
  obtain ⟨i,e,r⟩ := x p u
  obtain ⟨j,d,q⟩ := y p v
  exact ⟨(i,j),(congrArg₂ (step a) e d).trans (map_step f g a _ _),Nat.add_le_add r q⟩

theorem Sim.transfer (h : D.Sim E s) (g : D.Supplies P Q) :
    E.Supplies (if s then Q else P) (if s then P else Q) := by
  obtain ⟨f,hf,k⟩ := h
  intro r
  have pre : ∃ t, Sum.map id f t = r := by
    rcases r with b|j
    · exact ⟨.inl b,rfl⟩
    obtain ⟨i,rfl⟩ := hf j
    exact ⟨.inr i,rfl⟩
  obtain ⟨t,rfl⟩ := pre
  obtain ⟨⟨x,hx,cx⟩,⟨y,hy,cy⟩⟩ := g t
  cases s
  · obtain ⟨u,eu,cu⟩ := k true x
    obtain ⟨v,ev,cv⟩ := k false y
    rw [hx] at eu
    rw [hy] at ev
    exact ⟨⟨_,eu,cu.trans cx⟩,⟨_,ev,cv.trans cy⟩⟩
  obtain ⟨u,eu,cu⟩ := k true y
  obtain ⟨v,ev,cv⟩ := k false x
  rw [hy] at eu
  rw [hx] at ev
  exact ⟨⟨_,eu,cu.trans cy⟩,⟨_,ev,cv.trans cx⟩⟩

theorem flip (t : Formula D) :
    ∃ E, Formula E ∧ E.c = D.c ∧ E.n = D.n ∧ D.Sim E true := by
  induction t with
  | inner s => exact ⟨_,.inner s,rfl,rfl,id,Function.surjective_id,fun _ x => ⟨x,rfl,le_rfl⟩⟩
  | outer s =>
    refine ⟨_,.outer (!s),rfl,rfl,id,Function.surjective_id,?_⟩
    intro p x
    change Bool at x
    exact ⟨!x,by cases s <;> cases x <;> rfl,by cases s <;> cases p <;> cases x <;> exact le_rfl⟩
  | node a _ _ ih ik =>
    obtain ⟨_,t,h,i,x⟩ := ih
    obtain ⟨_,u,k,j,y⟩ := ik
    exact ⟨_,.node a t u,congrArg₂ Nat.add h k,congrArg₂ Nat.add i j,x.join y a⟩

def Grows (D : Diagram) : Prop :=
  ∀ m, ∃ E, Formula E ∧ E.c = D.c ∧ E.n = D.n + m ∧ D.Sim E false

theorem Grows.left (h : D.Grows) (a : Bool) (t : Formula E) : (node a D E).Grows := by
  intro m
  obtain ⟨F,u,k,j,x⟩ := h m
  refine ⟨_,.node a u t,congrArg₂ Nat.add k rfl,?_,x.join (.refl E) a⟩
  change F.n + E.n = D.n + E.n + m
  omega

theorem Grows.right (h : E.Grows) (a : Bool) (t : Formula D) : (node a D E).Grows := by
  intro m
  obtain ⟨F,u,k,j,x⟩ := h m
  exact ⟨_,.node a t u,congrArg₂ Nat.add rfl k,by simp only [node,j,Nat.add_assoc],
    (Sim.refl D).join x a⟩

theorem negative_inputs (m : ℕ) :
    ∃ D, Formula D ∧ D.c = 0 ∧ D.n = m+1 ∧
      ∀ p, ∃ w, D.cut w = .inl p ∧ D.bits p w = 0 := by
  induction m with
  | zero =>
    exact ⟨_,.outer true,rfl,rfl,fun p => ⟨!p,by cases p <;> rfl,by cases p <;> rfl⟩⟩
  | succ m ih =>
    obtain ⟨D,t,d,e,h⟩ := ih
    refine ⟨_,.node false t (.outer true),congrArg (· + 0) d,congrArg (· + 1) e,?_⟩
    intro p
    obtain ⟨w,x,y⟩ := h p
    exact ⟨(w,!p),by cases p <;> simp [node,outer,x,y,step,gate]⟩

/-- Add negative literals behind the second input with the opposite
gate. If a cost-minimizing absorber would be lost, force it at the
first input instead. -/
theorem Grows.mixed (a : Bool) : (node a (outer false) (outer true)).Grows := by
  rintro (_|m)
  · exact ⟨_,.node a (.outer false) (.outer true),rfl,rfl,.refl _⟩
  obtain ⟨D,t,d,e,h⟩ := negative_inputs m
  have u := Formula.node a (.outer false) (.node (!a) (.outer true) t)
  refine ⟨_,u,?_,?_,?_⟩
  · simp [node,outer,d]
  · simp [node,outer,e]
    omega
  have i : ¬Nonempty (node a (outer false) (node (!a) (outer true) D)).Live := by
    rw [u.positive]
    simp [node,outer,d]
  have z : ¬Nonempty (node a (outer false) (outer true)).Live := by
    rw [(Formula.node a (.outer false) (.outer true)).positive]
    simp [node,outer]
  refine ⟨fun x => (z ⟨x⟩).elim,fun y => (i ⟨y⟩).elim,?_⟩
  rintro p ⟨x,y⟩
  change Bool at x y
  obtain ⟨w,f,g⟩ := h p
  let l := if x = !a ∧ y = !a ∧ p = !a then a else x
  refine ⟨(l,y,w),?_,?_⟩
  · simp only [node,outer,f,step,Sum.map_inl,id_eq]
    cases p <;> cases a <;> cases x <;> cases y <;> rfl
  · simp only [node,outer,g]
    unfold l
    cases p <;> cases a <;> cases x <;> cases y <;> simp

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
