import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionVolume

/-!
# Decoders may output arbitrary integers at every object
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} [Fintype I] {V A B : Finset (Finset I)}
variable {i x y : I} {d : ℕ} {u : Bool}
variable {C : Family I I} {t : ℕ}
variable {M : Type} [Fintype M]
variable [Nonempty M] {s : ℝ} {a b : I → Bool}


def within (h : ℕ) (u v : I → ℕ) := (univ.filter fun i => u i ≠ v i).card ≤ h
def reports (t : ℕ) (V : Finset (Finset I)) (i : I) := visible V i t

omit [Nonempty M] [Fintype M] in
theorem recode {X Y Y' Z Z' P Ω : Type} [Fintype Ω] {ok : X → Prop}
    {view : X → Y} {view' : X → Y'} {side : X → P} {R : Y → Z → Prop} {R' : Y' → Z' → Prop}
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (g : Z → Z')
    (hg : ∀ x, ok x → ∀ z, R (view x) z → R' (view' x) (g z))
    (h : Protocol ok view side M (Reliable R p s)) :
    Protocol ok view' side M (Reliable R' p s) := by
  obtain ⟨f,r,hr⟩ := h
  refine ⟨f,fun u m w => g (r u m w),fun x hx => (hr x hx).trans ?_⟩
  apply sum_le_sum
  intro w _
  dsimp only
  split
  · rename_i he
    rw [ite_eq_left (hg _ hx _ he)]
  split
  · exact hp w
  exact le_rfl

omit [Nonempty M] [Fintype M] in
theorem reports_iff {Ω : Type} [Fintype Ω] (C : Family I I) (ht : 2 ≤ t)
    (hu : t+2 ≤ C.weight) (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (h : ℕ) :
    Protocol Minimum (reports (I := I) t) joint M (Reliable (within h) p s) ↔
    Protocol Minimum (bit C.weight) joint M (Reliable (closeWord (I := I) h) p s) := by
  let f := tailValue C.weight t
  have he (V : Finset (Finset I)) (hv : Minimum V) (i : I) :
      reports t V i = f (bit C.weight V i) := (hv.tight C).tail i ht
  constructor
  · apply recode p hp (fun v i => Function.invFun f (v i))
    intro V hv v hg
    refine le_trans (card_le_card ?_) hg
    intro i hi
    obtain ⟨hm,hh⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hm,fun h' => hh ?_⟩
    rw [he V hv] at h'
    exact (Function.leftInverse_invFun (show Function.Injective f from tail_injective hu)
      (bit C.weight V i)).symm.trans (congrArg (Function.invFun f) h')
  apply recode p hp (fun v i => f (v i))
  intro V hv v hg
  refine le_trans (card_le_card ?_) hg
  intro i hi
  obtain ⟨hm,hh⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hm,fun h' => hh ?_⟩
  exact (he V hv i).trans (congrArg f h')

theorem vectors_iff (C : Family I I) (hl : C.label = id) (ht : 2 ≤ t)
    (hu : t+2 ≤ C.weight) (h : ℕ) :
    Protocol Minimum (reports (I := I) t) joint M
      (Reliable (within h) (uniformMass (I → Bool)) s) ↔
      Attain M (closeWord (I := I) h) s :=
  (reports_iff C ht hu _ (fun _ => by unfold uniformMass; positivity) h).trans (coverage_iff C hl h)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
