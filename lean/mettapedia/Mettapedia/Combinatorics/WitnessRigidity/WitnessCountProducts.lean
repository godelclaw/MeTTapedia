import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountPrice

/-!
# Independent counter products have additive prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {S : Pool X} {f g : X → ZMod p}

def left (z : X × (Y × W)) := (z.1,z.2.1)
def right (z : X × (Y × W)) := (z.1,z.2.2)

variable [Fintype Y] [Fintype W]

theorem left_input (S : Pool X) (C : Bank Y) (D : Bank W) :
    Projects (ports S C) (ports S (C.prod D)) left := by
  intro u hu
  apply mem_union_left
  rcases mem_union.mp hu with h|h
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ports_left _ hv
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact ports_right S (g := v ∘ Prod.fst) (C := C.prod D)
    (List.mem_append_left _ (List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩))

theorem right_input (S : Pool X) (C : Bank Y) (D : Bank W) :
    Projects (ports S D) (ports S (C.prod D)) right := by
  intro u hu
  apply mem_union_left
  rcases mem_union.mp hu with h|h
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ports_left _ hv
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact ports_right S (g := v ∘ Prod.snd) (C := C.prod D)
    (List.mem_append_right _ (List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩))

theorem weight_mul (p : ℕ) (a b c d : Bool) :
    weight p (a && c) (b ^^ d) = weight p a b * weight p c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [weight,polarity]

theorem score_mul (p : ℕ) (A B : X × Y → Bool) (C D : X × W → Bool) :
    score p (fun z => A (left z) && C (right z)) (fun z => B (left z) ^^ D (right z)) =
      fun x => score p A B x * score p C D x := by
  funext x
  simp only [score,tally,Fintype.sum_prod_type,weight_mul,left,right,sum_mul_sum]

theorem Counter.mul (h : Counter S p f m) (h' : Counter S p g n) :
    Counter S p (fun x => f x * g x) (m+n) := by
  obtain ⟨U,hu,C,A,B,a,b,hc,ha,hb,rfl⟩ := h
  obtain ⟨V,hv,D,H,J,i,j,hd,hi,hj,rfl⟩ := h'
  have hl := left_input S C D
  have hr := right_input S C D
  refine ⟨U × V,inferInstance,C.prod D,_,_,_,_,?_,(ha.map hl).conj (hi.map hr),
    (hb.map hl).xor (hj.map hr),(score_mul p A B H J).symm⟩
  rw [Bank.width_prod]
  omega

def emptyBank : Bank Unit where
  read := []
  sep := fun _ _ _ => Subsingleton.elim _ _
  full := by decide

theorem Counter.one (S : Pool X) (p : ℕ) : Counter S p (fun _ => 1) 5 := by
  refine ⟨Unit,inferInstance,emptyBank,_,_,0,0,le_rfl,Size.const _ true,Size.const _ false,?_⟩
  funext x
  simp [score,tally,weight,polarity]

theorem combine {I : Type*} (s : Finset I) (f : I → X → ZMod p) (b : I → ℕ)
    (h : ∀ i ∈ s, Counter S p (f i) (b i)) :
    Counter S p (fun x => ∏ i ∈ s, f i x) (5 + ∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Counter.one S p
  | @insert i s hi ih =>
    have hh := (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [prod_insert hi,sum_insert hi]
    exact hh.more (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
