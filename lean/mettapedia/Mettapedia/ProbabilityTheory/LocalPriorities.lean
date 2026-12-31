import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Real.Basic
import Mathlib.Order.WellFounded

/-!
# Local orders and labels in a finite random ranking

A global order is shared across all sites. A patch sees only its
relative order and the labels on that patch. Replacing these data by
an independent sample leaves the joint law outside unchanged, even if
the exterior observable uses the absolute ranks there.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical BigOperators

namespace Mettapedia.ProbabilityTheory.LocalPriorities

abbrev Ranking (X : Type*) [Fintype X] := X ≃ Fin (Fintype.card X)
abbrev Sample (X E : Type*) [Fintype X] := Ranking X × (X → E)

variable {X Y Z E : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (i : Y ↪ X)

def relative (r : Ranking X) : Ranking Y :=
  let e := Equiv.ofInjective (r ∘ i) (r.injective.comp i.injective)
  e.trans (monoEquivOfFin _ (Fintype.card_congr e.symm)).symm.toEquiv

theorem relative_lt (r : Ranking X) (x y : Y) :
    relative i r x < relative i r y ↔ r (i x) < r (i y) := by
  let e := Equiv.ofInjective (r ∘ i) (r.injective.comp i.injective)
  exact (monoEquivOfFin _ (Fintype.card_congr e.symm)).symm.lt_iff_lt

theorem relative_unique (r : Ranking X) (a : Ranking Y)
    (h : ∀ x y, a x < a y ↔ r (i x) < r (i y)) : relative i r = a := by
  have hm (p q : Ranking Y) (hpq : ∀ x y, p x < p y → q x < q y) (x : Y) : p x ≤ q x := by
    have hh : StrictMono (q ∘ p.symm) := by
      intro u v huv
      apply hpq
      simpa using huv
    simpa using hh.id_le (p x)
  exact Equiv.ext fun x => le_antisymm
    (hm _ _ (fun u v hu => (h u v).mpr ((relative_lt i r u v).mp hu)) x)
    (hm _ _ (fun u v hu => (relative_lt i r u v).mpr ((h u v).mp hu)) x)

def read (r : Sample X E) : Sample Y E := (relative i r.1,r.2 ∘ i)

def place (r : Sample X E) (u : Sample Y E) : Sample X E :=
  let p : Equiv.Perm Y := u.1.trans (relative i r.1).symm
  ((p.viaEmbedding i).trans r.1, fun x =>
    if h : x ∈ Set.range i then u.2 h.choose else r.2 x)

theorem inside (r : Sample X E) (u : Sample Y E) (x : Y) :
    (place i r u).1 (i x) = r.1 (i ((relative i r.1).symm (u.1 x))) := by
  simp only [place,Equiv.trans_apply,Equiv.Perm.viaEmbedding_apply]

theorem label (r : Sample X E) (u : Sample Y E) (x : Y) :
    (place i r u).2 (i x) = u.2 x := by
  have h : i x ∈ Set.range i := ⟨x,rfl⟩
  simp only [place,dite_eq_left h,i.injective h.choose_spec]

theorem outside (r : Sample X E) (u : Sample Y E) (x : X) (hx : x ∉ Set.range i) :
    (place i r u).1 x = r.1 x ∧ (place i r u).2 x = r.2 x := by
  simp only [place,Equiv.trans_apply,Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx,
    dite_eq_right hx,and_self]

theorem read_place (r : Sample X E) (u : Sample Y E) : read i (place i r u) = u := by
  refine Prod.ext (relative_unique i _ _ ?_) (funext (label i r u))
  intro x y
  rw [inside,inside,← relative_lt i r.1]
  simp


theorem replace_back (r : Sample X E) (u : Sample Y E) :
    place i (place i r u) (read i r) = r := by
  have he : relative i (place i r u).1 = u.1 := congrArg Prod.fst (read_place i r u)
  apply Prod.ext
  · apply Equiv.ext
    intro x
    by_cases h : x ∈ Set.range i
    · obtain ⟨y,rfl⟩ := h
      rw [inside,he,inside]
      simp only [read,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
    · exact (outside i _ _ x h).1.trans (outside i r u x h).1
  · funext x
    by_cases h : x ∈ Set.range i
    · obtain ⟨y,rfl⟩ := h
      exact label i _ _ _
    · exact (outside i _ _ x h).2.trans (outside i r u x h).2

def exchange : Sample X E × Sample Y E ≃ Sample X E × Sample Y E :=
  let f := fun z : Sample X E × Sample Y E => (place i z.1 z.2,read i z.1)
  have h : Function.Involutive f := by
    rintro ⟨r,u⟩
    exact Prod.ext (replace_back i r u) (read_place i r u)
  ⟨f,f,h,h⟩

theorem read_outside (j : Z ↪ X) (h : Disjoint (Set.range i) (Set.range j))
    (r : Sample X E) (u : Sample Y E) : read j (place i r u) = read j r := by
  have he (z : Z) := outside i r u (j z)
    (fun hx => Set.disjoint_left.mp h hx (Set.mem_range_self z))
  refine Prod.ext (relative_unique j _ _ ?_) (funext fun z => (he z).2)
  intro x y
  rw [(he x).1,(he y).1]
  exact relative_lt j _ _ _

variable [Fintype E] [Nonempty E]

instance sample_nonempty : Nonempty (Sample X E) :=
  ⟨Fintype.equivFin _,fun _ => Classical.arbitrary _⟩

variable [DecidableEq X]

theorem split (F : Sample Y E → ℝ) (G : Sample X E → ℝ)
    (h : ∀ r u, G (place i r u) = G r) :
    (𝔼 r, F (read i r) * G r) = (𝔼 u, F u) * 𝔼 r, G r := by
  have he := Fintype.expect_equiv (exchange (E := E) i)
    (fun z => F (read i z.1) * G z.1) (fun z => F z.2 * G z.1) (by
      rintro ⟨r,u⟩
      change F (read i r) * G r = F (read i r) * G (place i r u)
      rw [h])
  rw [← univ_product_univ,expect_product,expect_product] at he
  simp only [expect_const univ_nonempty] at he
  rw [he,expect_comm,expect_mul_expect]

theorem independent (j : Z ↪ X) (h : Disjoint (Set.range i) (Set.range j))
    (F : Sample Y E → ℝ) (G : Sample Z E → ℝ) :
    (𝔼 r, F (read i r) * G (read j r)) = (𝔼 u, F u) * 𝔼 v, G v := by
  have hm := split j G (fun _ => 1) (by simp)
  simp only [mul_one,expect_const univ_nonempty] at hm
  refine (split i F (G ∘ read j) ?_).trans (congrArg _ hm)
  intro r u
  simp only [Function.comp_apply,read_outside i j h]


theorem product {J : Type*} (s : Finset J) {A : J → Type*} [∀ j, Fintype (A j)]
    (e : ∀ j, A j ↪ X) (F : ∀ j, Sample (A j) E → ℝ)
    (h : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (Set.range (e j)) (Set.range (e k))) :
    (𝔼 r, ∏ j ∈ s, F j (read (e j) r)) = ∏ j ∈ s, 𝔼 u, F j u := by
  induction s using Finset.induction_on with
  | empty => simp [expect_const univ_nonempty]
  | @insert j s hj ih =>
    simp_rw [prod_insert hj]
    have hi := ih fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    rw [← hi]
    refine split (e j) (F j) (fun r => ∏ k ∈ s, F k (read (e k) r)) ?_
    intro r u
    refine prod_congr rfl fun k hk => ?_
    have hd := h j (mem_insert_self ..) k (mem_insert_of_mem hk) (by rintro rfl; contradiction)
    rw [read_outside _ _ hd]

theorem restricted_product {J : Type*} (s : Finset J) {A : J → Type*} [∀ j, Fintype (A j)]
    (e : ∀ j, A j ↪ X) (F : J → Sample X E → ℝ)
    (h : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (Set.range (e j)) (Set.range (e k)))
    (hl : ∀ j ∈ s, ∀ r r', read (e j) r = read (e j) r' → F j r = F j r')
    (r₀ : Sample X E) :
    (𝔼 r, ∏ j ∈ s, F j r) = ∏ j ∈ s, 𝔼 u, F j (place (e j) r₀ u) := by
  refine Eq.trans ?_ (product s e (fun j u => F j (place (e j) r₀ u)) h)
  exact expect_congr rfl fun r _ => prod_congr rfl fun j hj =>
    hl j hj _ _ (read_place _ _ _).symm

section Marks

variable {B J : Type*} [Fintype B] (p : X → B → ℝ)

def mass (a : X → B) : ℝ := ∏ x, p x (a x)

theorem mass_one (hp : ∀ x, ∑ b, p x b = 1) : ∑ a, mass p a = 1 := by
  unfold mass
  rw [← Fintype.prod_sum p]
  simp [hp]

def swapMarks (S : Set X) : (X → B) × (X → B) ≃ (X → B) × (X → B) :=
  let f := fun z : (X → B) × (X → B) =>
    (fun x => if x ∈ S then z.2 x else z.1 x, fun x => if x ∈ S then z.1 x else z.2 x)
  have he : Function.Involutive f := by
    rintro ⟨a,b⟩
    apply Prod.ext <;> funext x <;> by_cases h : x ∈ S <;> simp [f,h]
  ⟨f,f,he,he⟩

omit [Fintype B] [DecidableEq X] in
theorem swap_mass (S : Set X) (z : (X → B) × (X → B)) :
    mass p (swapMarks S z).1 * mass p (swapMarks S z).2 = mass p z.1 * mass p z.2 := by
  unfold mass
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  by_cases h : x ∈ S <;> simp [swapMarks,h,mul_comm]

/-- Factorization also works when some local probabilities vanish. -/
theorem mark_product (hp : ∀ x, ∑ b, p x b = 1)
    (s : Finset J) (S : J → Set X) (F : J → (X → B) → ℝ)
    (h : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (S j) (S k))
    (hl : ∀ j ∈ s, ∀ a b, Set.EqOn a b (S j) → F j a = F j b) :
    (∑ a, mass p a * ∏ j ∈ s, F j a) = ∏ j ∈ s, ∑ a, mass p a * F j a := by
  induction s using Finset.induction_on with
  | empty => simp [mass_one p hp]
  | @insert j s hj ih =>
    simp_rw [prod_insert hj]
    have hi := ih (fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
      (fun a ha => hl a (mem_insert_of_mem ha))
    rw [← hi]
    let G := fun a => ∏ k ∈ s, F k a
    have eq := Fintype.sum_equiv (swapMarks (B := B) (S j))
      (fun z => mass p z.1 * (F j z.1 * G z.1) * mass p z.2)
      (fun z => mass p z.1 * G z.1 * (mass p z.2 * F j z.2)) (fun z => by
        have h₁ : F j (swapMarks (S j) z).2 = F j z.1 :=
          hl _ (mem_insert_self ..) _ _ fun _ hx => ite_eq_left hx
        have h₂ : G (swapMarks (S j) z).1 = G z.1 := by
          refine prod_congr rfl fun k hk => hl _ (mem_insert_of_mem hk) _ _ fun x hx => ?_
          have hd := h j (mem_insert_self ..) k (mem_insert_of_mem hk) (by rintro rfl; contradiction)
          exact ite_eq_right fun hx' => Set.disjoint_left.mp hd hx' hx
        rw [h₁,h₂]
        calc
          _ = (mass p z.1 * mass p z.2) * (G z.1 * F j z.1) := by ac_rfl
          _ = _ := by rw [← swap_mass p (S j) z]; ac_rfl)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
    simp only [← mul_sum,← sum_mul,mass_one p hp,mul_one] at eq
    exact eq.trans (mul_comm _ _)

end Marks

/-- Local orders, independent labels and product-distributed marks
at the same sites. All factors may use the same fixed environment. -/
theorem factor {B J : Type*} [Fintype B] (p : X → B → ℝ)
    (hp : ∀ x, ∑ b, p x b = 1) (s : Finset J)
    {A : J → Type*} [∀ j, Fintype (A j)]
    (e : ∀ j, A j ↪ X) (F : J → (X → B) → Sample X E → ℝ)
    (h : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (Set.range (e j)) (Set.range (e k)))
    (hl : ∀ j ∈ s, ∀ a b, Set.EqOn a b (Set.range (e j)) →
      ∀ r r', read (e j) r = read (e j) r' → F j a r = F j b r') :
    (∑ a, mass p a * 𝔼 r, ∏ j ∈ s, F j a r) = ∏ j ∈ s, ∑ a, mass p a * 𝔼 r, F j a r := by
  let G := fun j a => 𝔼 r, F j a r
  have he (j) (hj : j ∈ s) (a b) (hab : Set.EqOn a b (Set.range (e j))) : G j a = G j b :=
    expect_congr rfl fun r _ => hl _ hj _ _ hab _ _ rfl
  refine Eq.trans ?_ (mark_product p hp s (fun j => Set.range (e j)) G h he)
  refine sum_congr rfl fun a _ => congrArg (mass p a * ·) ?_
  let r₀ : Sample X E := Classical.arbitrary _
  refine (restricted_product s e (fun j => F j a) h
    (fun j hj => hl j hj _ _ (fun _ _ => rfl)) r₀).trans ?_
  refine prod_congr rfl fun j hj => ?_
  have hi := restricted_product {j} e (fun k => F k a)
    (by simp) (fun k hk =>
      hl k (by simpa only [mem_singleton.mp hk] using hj) _ _ (fun _ _ => rfl)) r₀
  simpa only [prod_singleton,G] using hi.symm

end Mettapedia.ProbabilityTheory.LocalPriorities
