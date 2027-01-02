import Mettapedia.Combinatorics.WitnessRigidity.ResamplingLabels

/-!
# Reconstructing a context from two compatible states

To report the pair, use the degree distribution for the first state
and condition it on the common reading for the second state. It then
suffices to name the context in the intersection of the two kernels.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

theorem state_code (h : Regular f H) (s : GroupSet S) :
    Code (same S f) (fun a =>
      log (mass H S) - log #(ker H S a.1) +
        (log (load H S f a.1) - log #(ker H S a.2))) := by
  let m := fun x z => log (load H S f x) - log #(ker H S z)
  have cond (x : X) (hx : x ∈ S) : Code (cell S f (f x)) (m x) := by
    have a : 0 < load H S f x :=
      volume_pos (w := degree H S) (fun i _ => (h.space s i).pos) f (mem_image_of_mem f hx)
    exact Code.ratio (w := degree H S) (S := cell S f (f x)) a (fun z _ => (h.space s z).pos) le_rfl
  exact Code.sections (R := same S f) (K := fun x => cell S f (f x))
    (S := S) (l := fun x => log (mass H S) - log #(ker H S x)) (m := m)
    (Code.ratio (w := degree H S) (h.mass_pos s) (fun i _ => (h.space s i).pos) le_rfl)
    (fun p hp => by
      obtain ⟨i,e⟩ := mem_filter.mp hp
      exact ⟨(mem_product.mp i).1,mem_filter.mpr ⟨(mem_product.mp i).2,e.symm⟩⟩) cond

theorem triple_code (h : Regular f H) (s : GroupSet S) :
    Code (trials S (ker H S) f) (fun a =>
      log (mass H S) - log #(ker H S a.2.1) +
        (log (load H S f a.2.1) - log #(ker H S a.2.2)) +
        log #(ker H (ker H S a.2.1) a.2.2)) := by
  apply (state_code h s).branch (m := fun t => log #(ker H (ker H S t.2.1) t.2.2)) Prod.snd
  · intro t ht
    obtain ⟨_,i,j,e⟩ := triple.mp ht
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp j).1⟩,e⟩
  intro a _
  have sub (t : X × X × X) (ht : t ∈ (trials S (ker H S) f).filter fun t => t.2 = a) :
      t.1 ∈ ker H (ker H S a.1) a.2 := by
    obtain ⟨q,rfl⟩ := mem_filter.mp ht
    obtain ⟨u,i,j,_⟩ := triple.mp q
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨u,(h.symm _ _).trans (mem_filter.mp i).2⟩,
      (h.symm _ _).trans (mem_filter.mp j).2⟩
  apply Code.mono ((Code.size (S := ker H (ker H S a.1) a.2) le_rfl).pull Prod.fst sub
    (by intro i hi j hj e; exact Prod.ext e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)))
  intro t ht
  rw [(mem_filter.mp ht).2]

theorem shared_lower (h : Regular f H) (s : GroupSet S) :
    5 * U h s - log (mass H S) - 2 * T h s ≤ 2 * commonSize h s := by
  have a := joint h s (triple_code h s)
  simp only [Law.add,Law.sub,Law.const] at a
  rw [state_mean h s (fun x => log #(ker H S x)),
    state_mean h s (fun x => log (load H S f x)),twin_mean h s (fun x => log #(ker H S x))] at a
  unfold U commonSize
  have r := read_cost h s
  have l := lower h s
  unfold U at r l
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
