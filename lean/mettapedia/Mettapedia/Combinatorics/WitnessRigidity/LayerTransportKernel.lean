import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportLink

/-!
# The three reading distributions have a one-dimensional common kernel
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {n : ℕ}

def Alphabet (n : ℕ) : Fin 3 → Type
  | 0 => Level n × Fin 3
  | 1 => Level n × Fin 3
  | 2 => Label n

def read (n : ℕ) : ∀ i, World n → Alphabet n i
  | 0 => shift 1
  | 1 => shift 2
  | 2 => link

def tariff (n : ℕ) := errors (read n) (read n)

variable {p q : World n → ℝ}

theorem readings :
    (∀ i, Equal p q (read n i) (read n i)) ↔ Flat p q ∧ Equal p q link link := by
  rw [← two_shifts]
  constructor
  · intro h
    exact ⟨⟨h 0,h 1⟩,h 2⟩
  rintro ⟨⟨ha,hb⟩,hc⟩ i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert i; decide) with rfl|rfl|rfl
  · exact ha
  · exact hb
  exact hc

def Doubles (p q : World n → ℝ) :=
  ∀ i : Fin n, change p q i.succ false 0 = 2 * change p q i.castSucc false 0

theorem Flat.links (h : Flat p q) : Equal p q link link ↔ Doubles p q := by
  have ht (l : Level n) (x) : p (l,true,x) - q (l,true,x) = -change p q l false 0 :=
    h l true x
  have hf (l : Level n) (x) : p (l,false,x) - q (l,false,x) = change p q l false 0 :=
    h l false x
  have hh (i : Fin n) (b : Bool) :
      mass p link (.inl (i,b)) = mass q link (.inl (i,b)) ↔
        change p q i.succ false 0 = 2 * change p q i.castSucc false 0 := by
    rw [link_mass,link_mass]
    cases b
    · simp only [Bool.not_false]
      constructor <;> intro he <;> linarith [hf i.castSucc 0,hf i.castSucc 1,ht i.succ 2]
    simp only [Bool.not_true]
    constructor <;> intro he <;> linarith [ht i.castSucc 0,ht i.castSucc 1,hf i.succ 2]
  constructor
  · exact fun he i => (hh i false).mp (he _)
  rintro he (⟨i,b⟩ | ⟨l,t⟩)
  · exact (hh i b).mpr (he i)
  rw [end_mass,end_mass]
  split <;> split_ifs <;> linarith [ht l t,hf l t]

theorem powers (h : Doubles p q) (l : Level n) :
    change p q l false 0 = 2^l.val * change p q 0 false 0 := by
  induction l using Fin.induction with
  | zero => simp
  | succ i ih => rw [h i,ih,Fin.val_castSucc,Fin.val_succ,pow_succ]; ring

theorem kernel :
    (∀ i, Equal p q (read n i) (read n i)) ↔
      ∃ a : ℝ, ∀ l b x, change p q l b x =
        if b then -(2^l.val * a) else 2^l.val * a := by
  rw [readings]
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨change p q 0 false 0,fun l b x => ?_⟩
    rw [h l b x,powers (h.links.mp hh)]
  rintro ⟨a,ha⟩
  have h : Flat p q := by
    intro l b x
    rw [ha l b x,ha l false 0]
    simp
  refine ⟨h,h.links.mpr ?_⟩
  intro i
  rw [ha,ha]
  simp [pow_succ]
  ring

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
