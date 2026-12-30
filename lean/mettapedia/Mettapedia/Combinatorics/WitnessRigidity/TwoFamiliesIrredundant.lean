import Mettapedia.Combinatorics.WitnessRigidity.PairGroundGallai
import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSharp

/-!
# Deletion witnesses and the two different transversal-number parameters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

def Irredundant (G : Finset (Finset I)) (b : ℕ) :=
  ∀ A ∈ G, ¬Agrees G (G.erase A) b

theorem Irredundant.witness (h : Irredundant G b) (ha : A ∈ G) :
    ∃ B : Finset I, B.card ≤ b ∧ Disjoint A B ∧ Cover (G.erase A) B := by
  have hn := h _ ha
  unfold Agrees at hn
  push Not at hn
  obtain ⟨B,hb,he⟩ := hn
  have hg : DNF (G.erase A) B → DNF G B := by
    rintro ⟨E,he,hd⟩
    exact ⟨E,(mem_erase.mp he).2,hd⟩
  obtain ⟨hp,hh⟩ := he.resolve_right fun h' => h'.1 (hg h'.2)
  have hc : Cover (G.erase A) B := of_not_not fun h' => hh (dnf_iff.mpr h')
  obtain ⟨E,hi,hd⟩ := hp
  have hu : E = A := by_contra fun hx => hh ⟨_,mem_erase.mpr ⟨hx,hi⟩,hd⟩
  exact ⟨B,hb,hu ▸ hd,hc⟩

theorem Irredundant.pairs (h : Irredundant G b) :
    ∃ C : Finset I → Finset I, Pairs G id C ∧ ∀ A ∈ G, (C A).card ≤ b := by
  choose! C hc hd hh using (fun A ha => h.witness (A := A) ha)
  refine ⟨C,⟨hd,?_⟩,hc⟩
  intro A ha E he hn
  obtain ⟨i,hi,hi'⟩ := hh _ he A (mem_erase.mpr ⟨hn,ha⟩)
  exact ⟨i,hi',hi⟩

theorem Irredundant.count (h : Irredundant G b) (ha : ∀ A ∈ G, A.card ≤ a) :
    G.card ≤ (a+b).choose a := by
  obtain ⟨_,hp,hc⟩ := h.pairs
  exact (symmetric hp ha hc).2

theorem critical_irredundant (h : Critical H b a) : Irredundant H b := by
  intro E he heq
  obtain ⟨X,hc,hx⟩ := h.deletion E he
  exact h.noSmall _ hc (((same_transversals.mp heq) X hc).mpr hx)

theorem critical_bound (h : Critical H b a) : H.card ≤ (a+b).choose a :=
  (critical_irredundant h).count h.rank

theorem critical_count (ha : 0 < a) (hb : 0 < b) :
    IsGreatest {m | ∃ (I : Type) (H : Finset (Finset I)),
      Critical H b a ∧ H.card = m} ((a+b).choose a) := by
  constructor
  · obtain ⟨I,G,C,_,h,_,hc,_⟩ := critical_construct hb
      (show b < b+a by omega) (le_refl (b+a))
    refine ⟨I,G.image C,h,hc.trans ?_⟩
    rw [Nat.choose_symm_add,add_comm]
  rintro _ ⟨_,_,h,rfl⟩
  exact critical_bound h

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
