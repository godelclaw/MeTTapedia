import Mettapedia.Combinatorics.WitnessRigidity.SortedPriceChain

/-!
# Unary prices and lists of elementary exchanges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
open Finset Quantile
open scoped Classical

variable {I K : Type*} {A : I → Type*} [∀ i, LinearOrder (A i)]
variable {R : (∀ i, A i) → Prop} {t : Finset (∀ i, A i)}

noncomputable section

variable [AddCommGroup K]

/-- A constant and a separate price table for each request. -/
def Unary [Fintype I] (R : (∀ i, A i) → Prop) (p : (∀ i, A i) → K) :=
  ∃ (c : K) (q : ∀ i, A i → K), ∀ z, R z → p z = c + ∑ i, q i (z i)

variable {p q : (∀ i, A i) → K}

section Unary

variable [Fintype I]

omit [∀ i, LinearOrder (A i)] in
theorem Unary.const (R : (∀ i, A i) → Prop) (c : K) : Unary R (fun _ => c) :=
  ⟨c,fun _ _ => 0,fun _ _ => by simp⟩

omit [∀ i, LinearOrder (A i)] in
theorem Unary.add (hp : Unary R p) (hq : Unary R q) : Unary R (fun z => p z + q z) := by
  obtain ⟨a,f,hf⟩ := hp
  obtain ⟨b,g,hg⟩ := hq
  refine ⟨a+b,fun i x => f i x + g i x,fun z hz => ?_⟩
  dsimp only
  rw [hf z hz,hg z hz,sum_add_distrib,add_add_add_comm]

omit [∀ i, LinearOrder (A i)] in
theorem Unary.congr (hp : Unary R p) (h : ∀ z, R z → p z = q z) : Unary R q := by
  obtain ⟨a,f,hf⟩ := hp
  exact ⟨a,f,fun z hz => (h z hz).symm.trans (hf z hz)⟩

omit [∀ i, LinearOrder (A i)] in
theorem Unary.single (R : (∀ i, A i) → Prop) (i : I) (f : A i → K) :
    Unary R (fun z => f (z i)) := by
  let q (j : I) : A j → K := if h : i = j then h ▸ f else fun _ => 0
  refine ⟨0,q,fun z _ => ?_⟩
  rw [zero_add,sum_eq_single_of_mem i (mem_univ _)]
  · simp [q]
  · intro j _ hj
    simp [q,hj.symm]

end Unary

variable {X : Type*} [Lattice X]

def gap (p : X → K) (x y : X) := p x + p y - (p (x ⊓ y) + p (x ⊔ y))

def total (p : X → K) (l : List (X × X)) :=
  (l.map (fun d => gap p d.1 d.2)).sum

def Legal (R : X → Prop) (l : List (X × X)) :=
  ∀ d ∈ l, R d.1 ∧ R d.2 ∧ ¬ d.1 ≤ d.2 ∧ ¬ d.2 ≤ d.1

theorem total_append (p : X → K) (l r : List (X × X)) :
    total p (l ++ r) = total p l + total p r := by
  simp [total]

theorem Legal.append {R : X → Prop} {l r : List (X × X)}
    (hl : Legal R l) (hr : Legal R r) : Legal R (l ++ r) :=
  fun d hd => (List.mem_append.mp hd).elim (hl d) (hr d)

def SubmodularOn [LE K] (R : X → Prop) (p : X → K) :=
  ∀ x, R x → ∀ y, R y → p (x ⊓ y) + p (x ⊔ y) ≤ p x + p y

def ModularOn (R : X → Prop) (p : X → K) :=
  ∀ x, R x → ∀ y, R y → p (x ⊓ y) + p (x ⊔ y) = p x + p y

theorem total_nonneg [LinearOrder K] [IsOrderedAddMonoid K]
    {R : X → Prop} {p : X → K} (hp : SubmodularOn R p)
    {l : List (X × X)} (h : Legal R l) : 0 ≤ total p l := by
  induction l with
  | nil => exact le_rfl
  | cons d l ih =>
    obtain ⟨hx,hy,_⟩ := h d (by simp)
    rw [total,List.map_cons,List.sum_cons]
    exact add_nonneg (sub_nonneg.mpr (hp _ hx _ hy)) (ih fun u hu => h u (by simp [hu]))

theorem total_zero {R : X → Prop} {p : X → K} (hp : ModularOn R p)
    {l : List (X × X)} (h : Legal R l) : total p l = 0 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨hx,hy,_⟩ := h d (by simp)
    rw [total,List.map_cons,List.sum_cons,gap,hp _ hx _ hy,sub_self,zero_add]
    exact ih fun u hu => h u (by simp [hu])

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
