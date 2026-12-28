import Mettapedia.Combinatorics.WitnessRigidity.IsolationAnchor
import Mettapedia.Combinatorics.WitnessRigidity.GapPromise

/-!
# Isolating a point in one of many partitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass
open scoped Classical

noncomputable section

variable {X Y V K : Type*} {Z : X → Type*}
variable {f : ∀ x, Y → Z x} {e : Y → V} {F : K → Finset V}
variable {x : X} {d : Y} {k : K}

/-- Models are encodings of points in the same class as a designated point. -/
def fiber (f : ∀ x, Y → Z x) (e : Y → V) (d : Y) (x : X) (w : V) :=
  ∃ y, f x y = f x d ∧ e y = w

def exposed (f : ∀ x, Y → Z x) (e : Y → V) (F : K → Finset V) (x : X) (k : K) (d : Y) :=
  e d ∈ F k ∧ ∀ y, e y ∈ F k → f x y = f x d → y = d

theorem center (f : ∀ x, Y → Z x) (e : Y → V) (d : Y) (x : X) :
    fiber f e d x (e d) := ⟨d,rfl,rfl⟩

theorem exposed_iff (he : Function.Injective e) :
    exposed f e F x k d ↔ e d ∈ F k ∧ Isolation.Success (fiber f e d x) F k := by
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨hd,e d,⟨center f e d x,hd⟩,?_⟩
    rintro _ ⟨⟨y,hy,rfl⟩,hm⟩
    exact congrArg e (h y hm hy)
  · rintro ⟨hd,z,_,hz⟩
    exact ⟨hd,fun y hm hy => he ((hz _ ⟨⟨y,hy,rfl⟩,hm⟩).trans
      (hz _ ⟨center f e d x,hd⟩).symm)⟩

theorem fiber_alone (hf : Function.Injective (f x)) (e : Y → V) (d : Y) :
    Isolation.Alone (fiber f e d x) (e d) := by
  intro w
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact congrArg e (hf hy)
  · rintro rfl
    exact center f e d x

variable {I : Type*} {W : Bits I → Type*} {p : ∀ x, Y → W x}
variable {P U : Bits I → Prop}

/-- Exact obstruction for an arbitrary answer decoder. Inputs in the gap
are allowed to have successful columns of both colors. -/
theorem separates_fibers (hp : ∃ x, P x)
    (hf : ∀ x, P x → Function.Injective (p x)) (he : Function.Injective e) :
    (∃ yes, Separates (fun x => Isolation.Success (fiber p e d x) F) yes P U) ↔
      ∀ x, ¬ U x → ∀ k, ¬ exposed p e F x k d := by
  constructor
  · rintro ⟨yes,h⟩ x hn k hk
    obtain ⟨h₁,h₂⟩ := (exposed_iff he).mp hk
    obtain ⟨z,hz⟩ := hp
    have hu := (Isolation.alone_success (fiber_alone (hf z hz) e d) F k).mpr h₁
    exact hn ((h x k h₂).2 ((h z k hu).1 hz))
  · intro hn
    refine ⟨fun k => e d ∈ F k,?_⟩
    intro x k h
    exact ⟨fun hx => (Isolation.alone_success (fiber_alone (hf x hx) e d) F k).mp h,
      fun hk => by_contra fun hx => hn x hx k ((exposed_iff he).mpr ⟨hk,h⟩)⟩

variable [Fintype Y]

theorem exposed_card [Fintype (Z x)] (k : K) :
    (univ.filter (exposed f e F x k)).card ≤ Fintype.card (Z x) := by
  rw [← card_univ]
  refine card_le_card_of_injOn (f x) (fun _ _ => mem_univ _) ?_
  intro y hy z hz h
  exact (mem_filter.mp hz).2.2 y (mem_filter.mp hy).2.1 h

theorem avoid [Fintype X] [Fintype K] [∀ x, Fintype (Z x)]
    (f : ∀ x, Y → Z x) (e : Y → V) (F : K → Finset V) (U : X → Prop)
    (h : (∑ x ∈ univ.filter (fun x => ¬ U x), Fintype.card K * Fintype.card (Z x)) <
      Fintype.card Y) :
    ∃ d, ∀ x, ¬ U x → ∀ k, ¬ exposed f e F x k d := by
  let S := univ.filter (fun x => ¬ U x)
  let A x k := univ.filter (exposed f e F x k)
  let B x := univ.biUnion (A x)
  have he (x) : (B x).card ≤ Fintype.card K * Fintype.card (Z x) := by
    refine (card_biUnion_le).trans ?_
    simpa using sum_le_sum (s := univ) (fun k _ => exposed_card (x := x)
      (f := f) (e := e) (F := F) k)
  have hl : (S.biUnion B).card < (univ : Finset Y).card := by
    rw [card_univ]
    exact lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum (fun x _ => he x))) h
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card hl
  refine ⟨d,fun x hx k hk => hd ?_⟩
  exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,
    mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,hk⟩⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
