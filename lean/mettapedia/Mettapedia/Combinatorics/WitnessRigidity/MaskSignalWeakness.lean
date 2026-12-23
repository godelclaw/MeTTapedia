import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalThreshold

/-!
# The precise number of adaptive reads needed with the Bennett count
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {v : (I → Bool) → ℤ} {l : ℤ} {s : Finset I} {x : I → Bool}
variable {p f g : (I → Bool) → Bool} {d : ℕ}
variable {A : Type*} {k : ℕ}

theorem decode (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hd : 0 < d) :
    multiplicity f d = (fun b => if b then Fintype.card I / d else 1) ∘ off p f := by
  funext y
  by_cases hy : p y = f y
  · simp [hit_count h hc hy,off,hy]
  have he := (arithmetic hp h hc hd hy).1
  simp only [Function.comp_apply,off,decide_eq_true_eq,ite_eq_left hy]
  exact (Nat.div_eq_of_eq_mul_left hd he.symm).symm

theorem recover (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hd : d < Fintype.card I) :
    off p f = (fun n => decide (n ≠ 1)) ∘ multiplicity f d := by
  funext y
  by_cases hy : p y = f y
  · simp [hit_count h hc hy,off,hy]
  have hn : multiplicity f d y ≠ 1 := by
    intro he
    have hh := error_count hp h hc hy
    change multiplicity f d y * d = _ at hh
    rw [he,one_mul] at hh
    exact hd.ne hh
  simp [off,hy,hn]

theorem thresholds (hp : Alternates p) (hf : Extremal p f d) (hg : Extremal p g d)
    (hcf : Faced f d) (hcg : Faced g d) (hd : 0 < d) (hn : d < Fintype.card I)
    (hne : f ≠ g) :
    ∃ k : ℕ, 2*k + d = Fintype.card I ∧
      FirstAt f g k ∧ FirstAt (multiplicity f d) (multiplicity g d) (k+d) := by
  obtain ⟨j,hj,hv,ha,hb⟩ := both hp hf hg hne
  refine ⟨j,hj,hv,fun i hi => ?_,fun h => hb ?_⟩
  · rw [decode hp hf hcf hd,decode hp hg hcg hd]
    exact (ha i hi).map _
  rw [recover hp hf hcf hn,recover hp hg hcg hn]
  exact h.map _

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
