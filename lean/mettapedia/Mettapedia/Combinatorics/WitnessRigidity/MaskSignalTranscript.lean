import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalSpectrum

/-!
# Adaptive observations up to the exact projection threshold
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {v : (I → Bool) → ℤ} {l : ℤ} {s : Finset I} {x : I → Bool}

variable {O : Type*} {k : ℕ}

def transcript (t : QueryTree I Bool O k) (x : I → Bool) :=
  (t.trace x,fun i => if i ∈ t.trace x then x i else false)

theorem fiber (t : QueryTree I Bool O k) (x : I → Bool) :
    univ.filter (fun y => transcript t y = transcript t x) = cylinder (t.trace x) x := by
  ext y
  rw [mem_filter,mem, and_iff_right (mem_univ _)]
  constructor
  · intro he i hi
    have hh : t.trace y = t.trace x := congrArg Prod.fst he
    have ha := congrFun (congrArg Prod.snd he) i
    simpa [transcript,hh,hi] using ha.symm
  intro he
  have hh := LocalCertificate.trace_eq t he
  unfold transcript
  simp only [← hh,Prod.mk.injEq,true_and]
  funext i
  by_cases hi : i ∈ t.trace x
  · simp [hi,he i hi]
  simp [hi]

theorem orthogonal (hv : Eigen l v) (t : QueryTree I Bool O k)
    (ht : ∀ x, l + 2 * (t.trace x).card < Fintype.card I) (w : O → ℤ) :
    ∑ y, v y * w (t.run y) = 0 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image (transcript t))
    (g := transcript t) (fun _ hx => mem_image_of_mem _ hx)]
  apply sum_eq_zero
  intro a ha
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  rw [fiber]
  have he (y) (hy : y ∈ cylinder (t.trace x) x) :
      v y * w (t.run y) = v y * w (t.run x) := by
    rw [t.indistinguishable ((mem _).mp hy)]
  rw [sum_congr rfl he,← sum_mul]
  exact (congrArg (· * w (t.run x)) (invisible hv (ht x) x)).trans (zero_mul _)

theorem depth (hv : Eigen l v) (t : QueryTree I Bool O k)
    (hk : l + 2 * k < Fintype.card I) (w : O → ℤ) :
    ∑ y, v y * w (t.run y) = 0 :=
  orthogonal hv t (fun x => by have := t.trace_bound x; omega) w

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
