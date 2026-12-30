import Mettapedia.Combinatorics.WitnessRigidity.EluderObserve
import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleColumns

/-!
# Sampling violated arcs through witness queries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArcSample
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation
open scoped Classical

noncomputable section

variable {I K : Type*} [Fintype I] {G : I → I → Prop} {x y : Bits I}
variable {F : K → Finset (Bits I)} {m n : ℕ}


def ask (K : Type*) : (l : List (Arc G)) → QueryTree (Bits I) Bool (Index G K) l.length
  | [] => .done none
  | e::l => .ask (endpoints e.val)
      (fun b => if b then .done (some (.inl e)) else ask K l)

def output (K : Type*) (x : Bits I) (l : List (Arc G)) :=
  (ask K l).run (Eluder.answers (solution G) x)

theorem success_iff (x : Bits I) (l : List (Arc G)) :
    Success (solution G x) (columns G F) (output K x l) ↔
      Allowed G x ∨ ∃ e ∈ l, e.val ∈ conflicts G x := by
  induction l with
  | nil => simpa [output,ask,QueryTree.run] using
      (positive (G := G) (F := F) (x := x))
  | cons e l ih =>
    have hh : Eluder.answers (solution G) x (endpoints e.val) = true ↔
        e.val ∈ conflicts G x := by simp [Eluder.answers,hit_iff]
    rw [output,ask,QueryTree.run]
    by_cases h : e.val ∈ conflicts G x
    · simp [hh.mpr h,QueryTree.run,sample,h]
    · have he : Eluder.answers (solution G) x (endpoints e.val) = false :=
        Bool.eq_false_iff.mpr (mt hh.mp h)
      simpa [he,h,output] using ih

abbrev Draws (G : I → I → Prop) (n : ℕ) := Fin n → Arc G

def scan (w : Draws G n) : List (Arc G) := List.ofFn w

theorem mem_scan {e : Arc G} {w : Draws G n} : e ∈ scan w ↔ ∃ j, w j = e := by
  simp [scan,List.mem_ofFn]

theorem failure (F : K → Finset (Bits I)) (x : Bits I) (w : Draws G n) :
    ¬Success (solution G x) (columns G F) (output K x (scan w)) ↔
      ¬Allowed G x ∧ ∀ j, (w j).val ∉ conflicts G x := by
  rw [success_iff,not_or]
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun h j hj => h ⟨_,mem_scan.mpr ⟨j,rfl⟩,hj⟩
  · rintro h ⟨e,he,hc⟩
    obtain ⟨j,rfl⟩ := mem_scan.mp he
    exact h j hc

end

end Mettapedia.Combinatorics.WitnessRigidity.ArcSample
