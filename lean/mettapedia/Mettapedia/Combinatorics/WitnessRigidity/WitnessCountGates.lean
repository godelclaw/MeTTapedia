import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountSum

/-!
# Counting all binary gates and all unary negations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {S T : Pool X} {f g h : X → Bool}

def Size (S : Pool X) (f : X → Bool) (n : ℕ) :=
  ∃ i j, i+j ≤ n ∧ Cost S f i j

theorem Size.more (hf : Size S f n) (hn : n ≤ m) : Size S f m := by
  obtain ⟨i,j,hc,h⟩ := hf
  exact ⟨i,j,hc.trans hn,h⟩

theorem Size.raw (h : f ∈ S) : Size S f 0 :=
  ⟨0,0,le_rfl,_,.stop _,mem_union_left _ h⟩

theorem Size.const (S : Pool X) (b : Bool) : Size S (fun _ => b) 0 :=
  ⟨0,0,le_rfl,_,.stop _,mem_union_right _ (by cases b <;> simp [constants])⟩

theorem Size.map (hf : Size S f n) {P : Pool Y} {e : Y → X} (hp : Projects S P e) :
    Size P (f ∘ e) n := by
  obtain ⟨i,j,hc,h⟩ := hf
  obtain ⟨a,b,ha,hb,h'⟩ := hp.cost (g := f ∘ e) rfl h
  exact ⟨a,b,by omega,h'⟩

theorem Size.inv (hf : Size S f n) : Size S (fun x => !f x) (n+1) := by
  obtain ⟨i,j,hc,T,ht,h⟩ := hf
  have he : Builds T (insert (GateBudget.flip f) T) 1 0 := .inv h (.stop _)
  exact ⟨i+1,j,by omega,_,ht.chain he,mem_insert_self _ _⟩

theorem Size.pair (hf : Size S f n) (hg : Size S g m) :
    ∃ i j U, i+j ≤ n+m ∧ Builds (start S) U i j ∧ f ∈ U ∧ g ∈ U := by
  obtain ⟨i,j,hc,T,ht,h⟩ := hf
  obtain ⟨a,b,hd,U,hu,h'⟩ := hg
  obtain ⟨V,hv,he⟩ := hu.enlarge ht.sub
  exact ⟨i+a,j+b,V,by omega,ht.chain hv,hv.sub h,he h'⟩

theorem Size.binary (hf : Size S f n) (hg : Size S g m) (op : Bool) :
    Size S (GateBudget.binary op f g) (n+m+1) := by
  obtain ⟨i,j,U,hh,hb,h₁,h₂⟩ := hf.pair hg
  have he : Builds U (insert (GateBudget.binary op f g) U) 0 1 := .bin op h₁ h₂ (.stop _)
  exact ⟨i,j+1,by omega,_,hb.chain he,mem_insert_self _ _⟩

theorem Size.conj (hf : Size S f n) (hg : Size S g m) :
    Size S (fun x => f x && g x) (n+m+1) := hf.binary hg true

theorem Size.disj (hf : Size S f n) (hg : Size S g m) :
    Size S (fun x => f x || g x) (n+m+1) := hf.binary hg false

theorem Size.xor (hf : Size S f n) (hg : Size S g m) :
    Size S (fun x => f x ^^ g x) (n+m+4) := by
  obtain ⟨i,j,U,hh,hb,h₁,h₂⟩ := hf.pair hg
  let l := GateBudget.binary true f g
  let r := GateBudget.binary false f g
  let d := GateBudget.flip l
  let e := GateBudget.binary true d r
  have he : Builds U (insert e (insert d (insert r (insert l U)))) 1 3 :=
    .bin true h₁ h₂ (.bin false (mem_insert_of_mem h₁) (mem_insert_of_mem h₂)
      (.inv (mem_insert_of_mem (mem_insert_self _ _))
        (.bin true (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) (.stop _))))
  have eq : (fun x => f x ^^ g x) = e := by
    funext x
    simp only [e,d,l,r,GateBudget.binary,GateBudget.flip]
    cases f x <;> cases g x <;> decide
  rw [eq]
  exact ⟨i+1,j+3,by omega,_,hb.chain he,mem_insert_self _ _⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
