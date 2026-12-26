import Mettapedia.Combinatorics.WitnessRigidity.EdgeLayerBound
import Mathlib.Logic.Equiv.Sum

/-!
# Multiplying the width of a permutation array

Suppose the images of a fixed set of inputs distinguish every cell.
If all other inputs have images that depend only on the column,
we can permute those inputs to replicate each column factorially
many times. Each mixed observation is either unchanged or zero.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
open Equiv Equiv.Perm Finset

variable {A I J : Type*} [DecidableEq A]

structure Seed (P : I → J → Perm A) (s : Finset A) : Prop where
  distinguishes : ∀ i j k l, (∀ a ∈ s, P i j a = P k l a) → i = k ∧ j = l
  outside : ∀ i k j a, a ∉ s → P i j a = P k j a
  cheap : OneLayer (layers P)

variable {P : I → J → Perm A} {s : Finset A}

def enlarge (P : I → J → Perm A) (T : Type*) (i : I) (j : J) : Perm (A ⊕ T) :=
  Equiv.sumCongr (P i j) (Equiv.refl T)

theorem Seed.enlarge (h : Seed P s) (T : Type*) [DecidableEq T] :
    Seed (EdgeLayer.enlarge P T) (s.image Sum.inl) := by
  constructor
  · intro i j k l eq
    apply h.distinguishes
    intro a ha
    exact Sum.inl.inj (eq (.inl a) (mem_image_of_mem _ ha))
  · intro i k j a ha
    cases a with
    | inl a =>
      have out : a ∉ s := fun hs => ha (mem_image_of_mem _ hs)
      exact congrArg Sum.inl (h.outside i k j a out)
    | inr _ => rfl
  · obtain ⟨a,b,t,d,eq⟩ := h.cheap
    let lift (f : A × A → ℚ) (x : (A ⊕ T) × (A ⊕ T)) : ℚ :=
      match x with
      | (.inl u, .inl v) => f (u,v)
      | _ => 0
    refine ⟨fun i => lift (a i), fun j x => lift (b j) x +
      (match x with
       | (.inr u,.inr v) => if u = v then 1 else 0
       | _ => 0), t, lift d, ?_⟩
    rintro i j ⟨u | u, v | v⟩
    · simpa [layers, EdgeLayer.enlarge, edge, lift] using eq i j (u,v)
    all_goals simp [layers, EdgeLayer.enlarge, edge, lift]

variable [Fintype A]

abbrev Copies (s : Finset A) := ↥(permsOfFinset sᶜ)

def pad (P : I → J → Perm A) (s : Finset A) (i : I) (j : J × Copies s) : Perm A :=
  P i j.1 * j.2.val

theorem copies_card (s : Finset A) :
    Fintype.card (Copies s) = (Fintype.card A - #s).factorial := by
  unfold Copies
  rw [Fintype.card_coe, card_perms_of_finset, card_compl]

theorem copy_fixes (r : Copies s) {a : A} (ha : a ∈ s) : r.val a = a := by
  by_contra ne
  exact mem_compl.mp (mem_perms_of_finset_iff.mp r.property ne) ha

theorem Seed.unique (h : Seed P s) : Function.Injective (Function.uncurry (pad P s)) := by
  rintro ⟨i,j,r⟩ ⟨k,l,w⟩ e
  change P i j * r.val = P k l * w.val at e
  obtain ⟨rfl,rfl⟩ := h.distinguishes i j k l fun a ha => by
    have eq := congrArg (fun p : Perm A => p a) e
    simpa only [mul_apply, copy_fixes r ha, copy_fixes w ha] using eq
  have eq : r = w := Subtype.ext (mul_left_cancel e)
  rw [eq]

theorem Seed.padded (h : Seed P s) (r : I) : OneLayer (layers (pad P s)) := by
  obtain ⟨a,b,t,d,eq⟩ := h.cheap
  let restrict (f : A × A → ℚ) (x : A × A) := if x.1 ∈ s then f x else 0
  refine ⟨fun i => restrict (a i),
    fun j x => if x.1 ∈ s then b j.1 x else layers (pad P s) r j x,
    fun i j => t i j.1, restrict d, ?_⟩
  intro i j x
  by_cases hx : x.1 ∈ s
  · simpa only [layers, edge, pad, mul_apply, copy_fixes j.2 hx, restrict, ite_eq_left hx]
      using eq i j.1 x
  have out : j.2.val x.1 ∉ s := by
    intro hr
    exact hx ((j.2.val.injective (copy_fixes j.2 hr)).symm ▸ hr)
  simp [restrict, hx, layers, edge, pad, h.outside i r j.1 _ out]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
