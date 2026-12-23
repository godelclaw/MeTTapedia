import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceBound

/-!
# A two-stage tree tests one mask on every input
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}
variable {Q : (I → Bool) → Finset I} {s : Finset I} {k : ℕ}

open LocalCertificate

def leave (f : (I → Bool) → Bool) (s : Finset I) (x : I → Bool) :=
  if Face f x s then s else ∅

theorem two_stage (f : (I → Bool) → Bool) (s : Finset I) :
    ∃ t : QueryTree I Bool Bool (Fintype.card I), Solves (Value f) t ∧ omitted t = leave f s := by
  let finish := fun y : I → Bool => QueryTree.done (Q := I) (V := Bool) (k := 0) (f y)
  let next := fun x : I → Bool =>
    if Face f x s then QueryTree.done (f x) else batch x finish s.toList
  have hd : 0 + s.toList.length + sᶜ.toList.length = Fintype.card I := by
    simp only [length_toList,zero_add,add_comm s.card,card_compl_add_card]
  let t := batch (fun _ => false) next sᶜ.toList
  have main (x : I → Bool) : t.run x = f x ∧ omitted t x = leave f s x := by
    obtain ⟨y,hy,_,hr,ht⟩ := batch_set (fun _ => false) next sᶜ x
    have hh : Face f y s ↔ Face f x s :=
      ⟨fun h => h.recenter fun i hi => hy i (mem_compl.mpr hi),
       fun h => h.recenter fun i hi => (hy i (mem_compl.mpr hi)).symm⟩
    unfold omitted t
    rw [hr,ht]
    by_cases h : Face f x s
    · have he := h y (fun i hi => (hy i (mem_compl.mpr hi)).symm)
      simp [next,hh,h,he,QueryTree.run,QueryTree.trace,leave]
    obtain ⟨z,hz,hz',hr',ht'⟩ := batch_set y finish s x
    have he : z = x := by
      funext i
      by_cases hi : i ∈ s
      · exact hz i hi
      exact (hz' i hi).trans (hy i (mem_compl.mpr hi))
    simp [next,hh,h,hr',ht',he,finish,QueryTree.run,QueryTree.trace,leave]
  rw [← hd]
  exact ⟨t,fun x => (main x).1.symm,funext fun x => (main x).2⟩

theorem record_leave (f : (I → Bool) → Bool) (s : Finset I) : Record f (leave f s) := by
  obtain ⟨_,ht,he⟩ := two_stage f s
  rw [← he]
  exact record_of_tree (fun _ _ h => h) ht

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
