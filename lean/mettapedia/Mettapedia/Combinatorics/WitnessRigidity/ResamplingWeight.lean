import Mettapedia.Combinatorics.WitnessRigidity.ResamplingEdge

/-!
# Charging for the global kernel of a local collision

Measure a collision y,z inside T. Its difference w has a kernel in
both T and S. The population encoded by the second stage lies in a
coset of the smaller kernel. The weight records how many external
contexts still admit both y and z.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

omit [DecidableEq X] [AddCommGroup Y] in
theorem lessen {U : Finset X} {β : ℝ} (p : Growth f S β) (u : U ⊆ S) :
    Growth f U β := fun V vu => p V (Subset.trans vu u)

omit [DecidableEq X] in
theorem common (h : Regular f H) (S : Finset X) (p : X × X) :
    ker H (ker H S (shift p)) p.1 = ker H (ker H S p.1) p.2 := by
  ext a
  simp only [ker,mem_filter]
  unfold shift
  rw [h.symm (p.1-p.2),h.sub,h.symm a p.1,h.symm a p.2]
  constructor
  · rintro ⟨⟨b,e⟩,k⟩
    exact ⟨⟨b,k⟩,(sub_eq_zero.mp e).symm.trans k⟩
  · rintro ⟨⟨b,e⟩,k⟩
    exact ⟨⟨b,by rw [e,k,sub_self]⟩,e⟩

theorem weighted_pair (h : Regular f H) (s : GroupSet S) {T : Finset X}
    (t : GroupSet T) (sub : T ⊆ S) {β : ℝ} (p : Growth f S β)
    (lo : 1 ≤ 2*β) (hi : β ≤ 1) :
    Code (same T f) (fun a =>
      2 * log #(T.image f) + log #((ker H T (shift a)).image f)
      + log #(ker H S (shift a)) - log #(ker H (ker H S a.1) a.2)
      - (1-β*(1-β)) * log #(ker H T (shift a))) := by
  let L (a : X × X) := log (mass H (ker H T (shift a))) + log #(ker H S (shift a))
    - log #(ker H T (shift a)) - log #(ker H (ker H S a.1) a.2)
  have cond (w : X) (_ : w ∈ T) : Code ((same T f).filter fun a => shift a = w) L := by
    have i : ker H T w ⊆ ker H S w := filter_subset_filter _ sub
    apply Code.mono (translate_code h (h.space t w) (h.space s w) i Prod.fst ?_ ?_)
    · intro a ha
      have e := (mem_filter.mp ha).2
      unfold L
      rw [← e,common h]
    · intro a ha b hb k
      have eq := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      change a.1 = b.1 at k
      unfold shift at eq
      rw [k] at eq
      exact Prod.ext k (sub_right_inj.mp eq)
    · intro a ha b hb
      obtain ⟨i,e⟩ := mem_filter.mp ha
      obtain ⟨j,d⟩ := mem_filter.mp hb
      rw [← e]
      exact coset h t i j (e.trans d.symm)
  have c := (packing h t).branch shift (fun a ha => by
    obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp ha).1
    exact t.sub i j) cond
  apply c.mono
  intro a _
  have g := h.log_mass (h.space t (shift a))
    (lessen (lessen p sub) (filter_subset _ _)) lo hi
  unfold L
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
