import MettapediaFourColor.LocalPortTripleFrame
import MettapediaFourColor.LocalPortTripleWeigh

/-!
# The same exterior class before and after refilling

Use all four values of each erased coordinate. In both sums
the same factor of 64 accounts for the forgotten labels.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}

namespace Frame
variable (f : Frame G x y u z)
include f

theorem once [DecidableEq W] (p : W → Ink) (a b c : Ink) :
    let q := write p x y u a b c
    (Vertex.Proper (off G x y u) q ↔ Vertex.Proper (off G x y u) p) ∧
      q ∘ z = p ∘ z ∧ q x = a ∧ q y = b ∧ q u = c := by
  let q := write p x y u a b c
  have same {i} (h : ¬Triangle.inside x y u i) : q i = p i := by
    simp only [Triangle.inside,not_or] at h
    simp [q,write,h.1,h.2.1,h.2.2]
  refine ⟨⟨fun ok i j e => ?_,fun ok i j e => ?_⟩,
    funext fun i => same (f.far i),?_⟩
  · rw [← same e.1,← same e.2.1]
    exact ok e
  · exact (same e.1).trans_ne ((ok e).trans_eq (same e.2.1).symm)
  simp [write,f.ends,f.xy.ne,f.yu.ne]

variable [Fintype W] [DecidableEq W]

theorem total (st : Stable (off G x y u) P) (k : Rim → Ink → Ink → Ink → ℤ) :
    (∑ p ∈ slice (off G x y u) P, sumPath (p ∘ z) (k (p ∘ z))) =
      64 * ∑ p : W → Ink, if Vertex.Proper (off G x y u) p ∧ P p ∧
        path (p ∘ z) (p x) (p y) (p u) then k (p ∘ z) (p x) (p y) (p u) else 0 := by
  rw [← writes x y u]
  unfold slice
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  have eq (a b c : Ink) :
      let q := write p x y u a b c
      (if Vertex.Proper (off G x y u) q ∧ P q ∧ path (q ∘ z) (q x) (q y) (q u)
       then k (q ∘ z) (q x) (q y) (q u) else 0) =
      if Vertex.Proper (off G x y u) p ∧ P p ∧ path (p ∘ z) a b c
      then k (p ∘ z) a b c else 0 := by
    obtain ⟨ok,same,l,m,r⟩ := f.once p a b c
    dsimp only
    simp only [ok,same,l,m,r]
    by_cases good : Vertex.Proper (off G x y u) p
    · simp only [st good (restore x y u p a b c)]
    simp [good]
  simp only [eq]
  split_ifs with hp
  · rw [sumPath_eq]
    simp only [hp.1,hp.2,true_and]
  by_cases a : Vertex.Proper (off G x y u) p
  · have b : ¬P p := fun h => hp ⟨a,h⟩
    simp [b]
  simp [a]

abbrev ticket (P : (W → Ink) → Prop) (G : SimpleGraph W) (x y u : W)
    (z : Fin 7 → W) (p : W → Ink) (h : Ink) :=
  Vertex.Proper (off G x y u) p ∧ P p ∧ path (p ∘ z) (p x) (p y) (p u) ∧
    free (p ∘ z) (p x) (p y) (p u) h

omit f [Fintype W] [DecidableEq W] in
private theorem unpack (a b c d : Prop) [Decidable c] [Decidable d] :
    (if a ∧ b ∧ c then (if d then (1:ℤ) else 0) else 0) =
      if (a ∧ c ∧ d) ∧ b then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha,hb,hc]

theorem budget (disk : PlanarCuts (off G x y u) z) (dist : Function.Injective z)
    (st : Stable (off G x y u) P) (no : ∀ p, P p → ¬Vertex.Proper G p) :
    3 * count P G y (z 0) ≤
      ∑ p : W → Ink, ∑ h : Ink, if ticket P G x y u z p h then (1:ℤ) else 0 := by
  have avoid (p) (hp : p ∈ slice (off G x y u) P) : ¬ fill (p ∘ z) := by
    rintro ⟨a,b,c,pa,fr⟩
    obtain ⟨ok,yes⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨same,e,l,m,r⟩ := f.once p a b c
    apply no _ ((st ok (restore x y u p a b c)).mpr yes)
    apply f.closes (same.mpr ok)
    · rw [e,l,m,r]
      exact pa
    rw [e,l,m,r,show write p x y u a b c (z 0) = p (z 0) from congrFun e 0]
    exact fr
  have val := triple disk st.closed avoid
  unfold offers demand at val
  have lo := f.total st (fun w a b c => if opening w a b c then 1 else 0)
  have hi := f.total st (fun w a b c =>
    Triangle.four fun h => if free w a b c h then 1 else 0)
  rw [lo,hi] at val
  have req :
      (∑ p : W → Ink, if Vertex.Proper (off G x y u) p ∧ P p ∧
          path (p ∘ z) (p x) (p y) (p u) then
          (if opening (p ∘ z) (p x) (p y) (p u) then (1:ℤ) else 0) else 0) =
        count P G y (z 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [f.defect dist]
    exact unpack _ _ _ _
  rw [req] at val
  have get :
      (∑ p : W → Ink, if Vertex.Proper (off G x y u) p ∧ P p ∧
          path (p ∘ z) (p x) (p y) (p u) then
          Triangle.four (fun h => if free (p ∘ z) (p x) (p y) (p u) h then 1 else 0)
        else 0) =
      ∑ p : W → Ink, ∑ h : Ink, if ticket P G x y u z p h then (1:ℤ) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Triangle.four_eq]
    split_ifs with h
    · refine Finset.sum_congr rfl fun a _ => ?_
      have k : ticket P G x y u z p a ↔ free (p ∘ z) (p x) (p y) (p u) a :=
        ⟨fun g => g.2.2.2,fun e => ⟨h.1,h.2.1,h.2.2,e⟩⟩
      simp only [k]
    exact (Finset.sum_eq_zero fun a _ => ite_eq_right (fun k => h ⟨k.1,k.2.1,k.2.2.1⟩)).symm
  rw [get] at val
  omega

end Frame
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
