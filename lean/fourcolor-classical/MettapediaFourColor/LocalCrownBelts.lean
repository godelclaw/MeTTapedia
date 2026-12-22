import Mathlib.GroupTheory.Perm.Fin
import MettapediaFourColor.LocalCrownFrame
import MettapediaFourColor.LocalCoverCut

/-!
# Three disjoint winding cycles

The internal paths have lengths 5, 13 and 5. The edge from the end of
each path to the beginning advances the sheet. Thus each belt forms one
cycle whenever the sheet permutation acts transitively. A nonconstant
labelling on a belt incurs an exit in each direction.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

def first (b : Fin 3) : X := ![0,8,15] b
def route (b : Fin 3) : List X :=
  ![[1,5,12,6,2],[3,9,4,10,18,11,19,20,28,21,13,14,7],[16,24,31,30,23]] b

def lastSite (x : X) : List X → X
  | [] => x
  | h::t => lastSite h t

def steps (x : X) : List X → List (X × X)
  | [] => []
  | h::t => (x,h) :: steps h t

def belt (b : Fin 3) := first b :: route b
def lastOf (b : Fin 3) := lastSite (first b) (route b)
def along (b : Fin 3) := (lastOf b,first b) :: steps (first b) (route b)

theorem sizes : ∀ b, 6 ≤ (belt b).toFinset.card := by decide +kernel
theorem within : ∀ b, ∀ e ∈ steps (first b) (route b), localEdge e.1 e.2 := by decide +kernel
theorem crosses : ∀ b, across (lastOf b) (first b) ∧ near (lastOf b) (first b) :=
  by decide +kernel

theorem separate : ∀ b d, ∀ e ∈ along b, (e ∈ along d → b = d) ∧ e.swap ∉ along d :=
  by decide +kernel

private theorem propagate (P : X → Prop) (x : X) (L : List X)
    (t : ∀ e ∈ steps x L, P e.1 → P e.2) :
    (P x → ∀ u ∈ x::L, P u) ∧ (∀ u ∈ x::L, P u → P (lastSite x L)) := by
  induction L generalizing x with
  | nil => simp [lastSite]
  | cons y l ih =>
    obtain ⟨a,b⟩ := ih y (fun e h => t e (List.mem_cons_of_mem _ h))
    have s := t (x,y) (by simp [steps])
    constructor
    · intro h u m
      rcases List.mem_cons.mp m with rfl|m
      · exact h
      exact a (s h) _ m
    intro u m h
    rcases List.mem_cons.mp m with rfl|m
    · exact b y (by simp) (s h)
    exact b _ m h

variable {I : Type} {σ : Equiv.Perm I}
def Cyclic (σ : Equiv.Perm I) := ∀ i j, σ.SameCycle i j

theorem rotate (k : ℕ) : Cyclic (finRotate (k+1)) := by
  cases k with
  | zero => intro i j; rw [show i = j by omega]
  | succ k =>
    intro i j
    apply isCycle_finRotate.sameCycle <;> simp [finRotate_apply]

theorem Cyclic.every [Finite I] (cy : Cyclic σ) {P : I → Prop}
    (h : ∀ i, P i → P (σ i)) {a : I} (s : P a) (j : I) : P j := by
  obtain ⟨n,w,rfl⟩ := (cy a j).exists_pow_eq'
  rw [Equiv.Perm.coe_pow]
  clear w
  induction n with
  | zero => exact s
  | succ n ih => rw [Function.iterate_succ_apply']; exact h _ ih

theorem constant [Finite I] (cy : Cyclic σ) (P : I × X → Prop) (b : Fin 3)
    (h : ∀ x y, (graph σ).Adj x y → (x.2, y.2) ∈ along b → P x → P y)
    (i : I) (x : X) (t : x ∈ belt b) (s : P (i, x)) :
    ∀ j, ∀ y ∈ belt b, P (j,y) := by
  have withinSheet (j : I) := propagate (fun u => P (j,u)) (first b) (route b)
    (fun e k => h _ _ (local_adj σ j (within _ _ k)) (List.mem_cons_of_mem _ k))
  have link (j : I) : P (j,lastOf b) → P (σ j,first b) := by
    refine h _ _ ⟨(crosses b).2,?_⟩ (List.mem_cons_self ..)
    change jump σ (lastOf b) (first b) j = σ j
    simp [jump,(crosses b).1]
  have extend (j : I) (m : P (j,first b)) : P (σ j,first b) :=
    link _ ((withinSheet j).2 _ (List.mem_cons_self ..) m)
  intro j
  exact (withinSheet j).1 (cy.every (P := fun k => P (k,first b)) extend
    (link i ((withinSheet i).2 x t s)) j)

end FourColor.Augment.Local.Crown
