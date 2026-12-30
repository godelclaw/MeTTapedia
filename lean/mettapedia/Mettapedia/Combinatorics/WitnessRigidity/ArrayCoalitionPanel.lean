import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionVectors

/-!
# Selecting questions after seeing the public observation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {X Y Y' P M Z Z' Ω : Type}
variable {ok : X → Prop} {view : X → Y} {view' : X → Y'} {side : X → P}

/-- A query chosen from the public observation preserves a section if
it can realize all answers on each possible public value. -/
theorem FixedSection.ask (h : FixedSection ok view side) (q : P → Y → Y')
    (hq : ∀ p, Function.Surjective (q p)) :
    FixedSection ok (fun x => q (side x) (view x)) side := by
  obtain ⟨f,p,hf⟩ := h
  choose g hg using hq p
  refine ⟨f ∘ g,p,fun y => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hf (g y)
  exact ⟨ha,by simp only [Function.comp_apply,hc,hb,hg],hc⟩

theorem recodeWith [Fintype Ω] {R : Y → Z → Prop} {R' : Y' → Z' → Prop} {s : ℝ}
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (g : P → Z → Z')
    (hg : ∀ x, ok x → ∀ z, R (view x) z → R' (view' x) (g (side x) z))
    (h : Protocol ok view side M (Reliable R p s)) :
    Protocol ok view' side M (Reliable R' p s) := by
  obtain ⟨f,r,hr⟩ := h
  refine ⟨f,fun u m w => g u (r u m w),fun x hx => (hr x hx).trans ?_⟩
  apply sum_le_sum
  intro w _
  dsimp only
  split
  · rename_i he
    rw [ite_eq_left (hg _ hx _ he)]
  split
  · exact hp w
  exact le_rfl

variable {I U : Type} [Fintype I] {d : ℕ}

/-- The public pair table determines an ordered list of distinct
objects and one informative masking budget per object. -/
structure PublicRequest (I U : Type) (d : ℕ) where
  sites : (I → I → ℕ) → U ↪ I
  level : (I → I → ℕ) → U → ℕ
  low : ∀ p i, 2 ≤ level p i
  high : ∀ p i, level p i + 2 ≤ d

variable (q : PublicRequest I U d)

def PublicRequest.responses (V : Finset (Finset I)) (i : U) :=
  reports (q.level (joint V) i) V (q.sites (joint V) i)

def PublicRequest.switches (V : Finset (Finset I)) (i : U) :=
  bit d V (q.sites (joint V) i)

theorem PublicRequest.section_map (C : Family I I) (hl : C.label = id) (hd : C.weight = d) :
    FixedSection Minimum q.switches joint := by
  subst d
  apply (C.section_of_grid hl).ask (fun p y i => y (q.sites p i))
  intro p v
  refine ⟨Function.extend (q.sites p) v (fun _ => false),?_⟩
  funext i
  exact (q.sites p).injective.extend_apply _ _ _

theorem PublicRequest.values (C : Family I I) (hd : C.weight = d) {V : Finset (Finset I)}
    (h : Minimum V) (i : U) :
    q.responses V i = tailValue d (q.level (joint V) i) (q.switches V i) := by
  subst d
  exact (h.tight C).tail _ (q.low _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
