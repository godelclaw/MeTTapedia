import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceStep

/-!
# Keeping the hard history on a promised input
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [DecidableEq J] [DecidableEq B]
variable {s : Finset (Site J B)} {x : Data J B}
variable {O : Type*}

theorem extend_path (p : Strategy (Site J B) O) (ho : OpenRows s x) (hc : x (.inl ()) = false)
    (hu : ∃ j, ¬Complete s j) :
    ∃ y, Matches s x y ∧ yes y = true ∧ y (.inl ()) = false ∧
      (OpenRows (s ∪ (run y p).1.toFinset) y ∨
        ∀ j, Complete (s ∪ (run y p).1.toFinset) j) := by
  induction p generalizing s x with
  | stop a =>
    obtain ⟨j,hj⟩ := hu
    exact ⟨x,fun _ _ => rfl,(yes_iff _).mpr (.inr ⟨j,(ho j).mpr hj⟩),hc,
      .inl (by simpa [run] using ho)⟩
  | ask i next ih =>
    by_cases hn : ∃ j, ¬Complete (insert i s) j
    · obtain ⟨y,hy,hy',hc'⟩ := next_reply ho hc i
      obtain ⟨z,hz,hp,hc'',hs⟩ := ih (y i) hy' hc' hn
      have he : z i = y i := hz _ (mem_insert_self ..)
      refine ⟨z,fun a ha => (hz a (mem_insert_of_mem ha)).trans (hy a ha),hp,hc'',?_⟩
      simpa only [run,he,List.toFinset_cons,insert_union,union_insert] using hs
    obtain ⟨j,hj⟩ := hu
    refine ⟨x,fun _ _ => rfl,(yes_iff _).mpr (.inr ⟨j,(ho j).mpr hj⟩),hc,.inr ?_⟩
    push Not at hn
    intro a b
    have hh := hn a b
    simp [run] at hh ⊢
    tauto

theorem path [Nonempty J] [Nonempty B] (p : Strategy (Site J B) O) :
    ∃ x, yes x = true ∧ x (.inl ()) = false ∧
      (OpenRows (run x p).1.toFinset x ∨ ∀ j, Complete (run x p).1.toFinset j) := by
  let y : Data J B := Sum.elim (fun _ => false) (fun _ => true)
  have ho : OpenRows ∅ y := by simp [OpenRows,live,Complete,y]
  obtain ⟨x,_,hx,hc,hs⟩ := extend_path p ho rfl (by simp [Complete])
  exact ⟨x,hx,hc,by simpa using hs⟩

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
