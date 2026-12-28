import Mettapedia.Combinatorics.WitnessRigidity.SkipLawExterior

/-!
# A transcript is a partial assignment fixing both the reads and the exit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
open Finset CrossMass CrossRead SkipLaw
open scoped Classical

variable {I B : Type*}

noncomputable section

structure Block (I : Type*) where
  reads : Bits I → Finset I
  accepts : Bits I → Prop
  fixed : Stable reads
  pass : ∀ x y, Agrees x y (reads x) → accepts x → accepts y

abbrev Transcript (I : Type*) := Finset I × Bits I

def view (I : Type*) : Reader I (Transcript I) := ⟨Prod.fst,Prod.snd⟩

def restore (U : Finset I) (z y : Bits I) (i : I) := if i ∈ U then z i else y i

def recordOf (b : Block I) (U : Finset I) (z x : Bits I) : Transcript I :=
  let S := b.reads (restore U z x) \ U
  (S,fun i => if i ∈ S then x i else false)

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}

theorem restore_eq (h : Agrees z x U) : restore U z x = x := by
  funext i
  by_cases hi : i ∈ U
  · simp [restore,hi,h i hi]
  · simp [restore,hi]

theorem reads_id (b : Block I) (h : Agrees z x U) :
    (view I).reads (recordOf b U z x) = b.reads x \ U := by
  simp [view,recordOf,restore_eq h]

theorem self_fits (b : Block I) (U : Finset I) (z x : Bits I) :
    Fits (view I) (recordOf b U z x) x := by
  intro i hi
  simp only [view,recordOf] at *
  simp [hi]

theorem agree_view (h : Agrees z x U) (hf : Fits (view I) (recordOf b U z x) y) :
    Agrees x (restore U z y) (b.reads x) := by
  intro i hi
  by_cases hu : i ∈ U
  · simp [restore,hu,h _ hu]
  · have hh : i ∈ (view I).reads (recordOf b U z x) := by
      rw [reads_id _ h];exact mem_sdiff.mpr ⟨hi,hu⟩
    simp only [restore,hu,ite_false]
    exact ((self_fits _ _ _ _).agrees hf) i hh

theorem deterministic (b : Block I) (h : ∀ x, w x ≠ 0 → Agrees z x U) :
    Determines (view I) (recordOf b U z) w := by
  intro x hx y hf
  have he := b.fixed _ _ (agree_view (h x hx) hf)
  have hg := (self_fits _ _ _ _).agrees hf
  rw [reads_id b (h x hx)] at hg
  simp only [recordOf,he,restore_eq (h x hx)]
  congr 1
  funext i
  by_cases hi : i ∈ b.reads x \ U
  · simp [hi,hg i hi]
  · simp [hi]

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
