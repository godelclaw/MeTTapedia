import Mettapedia.Combinatorics.WitnessRigidity.ResamplingTranslate

/-!
# Encoding a collision by an orthogonal pair

The difference w of two states with a common reading fixes a coset of
its polar kernel. Subtracting a representative identifies the second
coordinate. Either endpoint of the resulting orthogonal pair can be
sent first.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

def shift (a : X × X) := a.1 - a.2

def edges (H : X → X → Y) (S : Finset X) :=
  (S ×ˢ S).filter fun a => H a.1 a.2 = 0

def base (S : Finset X) (f : X → Y) (d : X) : X :=
  if e : ∃ t ∈ same S f, shift t = d then e.choose.1 else 0

def partner (S : Finset X) (f : X → Y) (a : X × X) := a.1 - base S f (shift a)

omit [DecidableEq X] in
theorem coset (h : Regular f H) (s : GroupSet S) {a b : X × X}
    (i : a ∈ same S f) (j : b ∈ same S f) (e : shift a = shift b) :
    a.1 - b.1 ∈ ker H S (shift a) := by
  obtain ⟨m,r⟩ := mem_filter.mp i
  obtain ⟨n,t⟩ := mem_filter.mp j
  have eq : a.1-b.1 = a.2-b.2 := by
    unfold shift at e
    linear_combination (norm := abel) e
  apply mem_filter.mpr
  refine ⟨s.sub (mem_product.mp m).1 (mem_product.mp n).1,?_⟩
  rw [eq]
  exact h.cancel (by simpa [shift]) (by rw [e]; simpa [shift])

theorem paired (h : Regular f H) (s : GroupSet S) {l : X × X → ℝ}
    (c : Code (edges H S) l) :
    Code (same S f) (fun a => l (shift a,partner S f a)) := by
  apply c.pull (fun a => (shift a,partner S f a))
  · intro a ha
    have e : ∃ t ∈ same S f, shift t = shift a := ⟨a,ha,rfl⟩
    have k : partner S f a ∈ ker H S (shift a) := by
      unfold partner base
      rw [dite_eq_left e]
      exact coset h s ha e.choose_spec.1 e.choose_spec.2.symm
    obtain ⟨v,u⟩ := mem_product.mp (mem_filter.mp ha).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨s.sub v u,(mem_filter.mp k).1⟩,(mem_filter.mp k).2⟩
  · intro a _ b _ eq
    obtain ⟨e,j⟩ := Prod.mk.inj eq
    unfold partner at j
    rw [e] at j
    have t : a.1 = b.1 := sub_left_inj.mp j
    unfold shift at e
    rw [t] at e
    exact Prod.ext t (sub_right_inj.mp e)

omit [DecidableEq X] in
theorem exchange (h : Regular f H) {l : X × X → ℝ} (c : Code (edges H S) l) :
    Code (edges H S) (fun a => l (a.2,a.1)) := by
  apply c.pull Prod.swap _ Prod.swap_injective.injOn
  intro a ha
  obtain ⟨i,e⟩ := mem_filter.mp ha
  obtain ⟨j,k⟩ := mem_product.mp i
  exact mem_filter.mpr ⟨mem_product.mpr ⟨k,j⟩,(h.symm _ _).trans e⟩

omit [DecidableEq X] in
theorem packing (h : Regular f H) (s : GroupSet S) :
    Code S (fun x => 2 * log #(S.image f) - log #((ker H S x).image f)) := by
  have p := s.values f
  simpa only [Nat.cast_pow,log_pow,Nat.cast_ofNat] using
    (Code.ratio (w := fun x => #((ker H S x).image f))
      (pow_pos p 2) (fun x _ => (h.space s x).values f) (h.pack s))

theorem direct (h : Regular f H) (s : GroupSet S) :
    Code (edges H S) (fun a =>
        2 * log #(S.image f) - log #((ker H S a.1).image f) + log #(ker H S a.1)) := by
  have c := Code.sections (R := edges H S) (K := ker H S) (m := fun x _ => log #(ker H S x)) (packing h s)
    (fun t ht => by
      obtain ⟨i,e⟩ := mem_filter.mp ht
      exact ⟨(mem_product.mp i).1,mem_filter.mpr ⟨(mem_product.mp i).2,e⟩⟩)
    (fun _ _ => Code.size le_rfl)
  exact c

theorem nested (h : Regular f H) (s : GroupSet S) {β : ℝ} (p : Growth f S β) (b : 0 ≤ β) :
    Code (edges H S) (fun a =>
        2 * log #(S.image f) + log #((ker H S a.1).image f) -
          β * (log #(ker H S a.1) + log #(ker H S a.2) - log #S)) := by
  have c := Code.sections (R := edges H S) (K := ker H S)
    (m := fun x y => 2 * log #((ker H S x).image f) - log #((ker H (ker H S x) y).image f))
    (packing h s)
    (fun t ht => by
      obtain ⟨i,e⟩ := mem_filter.mp ht
      exact ⟨(mem_product.mp i).1,mem_filter.mpr ⟨(mem_product.mp i).2,e⟩⟩)
    (fun x _ => packing h (h.space s x))
  exact c.mono (by intro a _; linarith [h.overlap s p b a.1 a.2])

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
