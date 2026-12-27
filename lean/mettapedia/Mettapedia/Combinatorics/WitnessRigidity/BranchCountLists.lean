import Mettapedia.Combinatorics.WitnessRigidity.BranchCountIncidence

/-!
# When local avoidance guarantees all colours on a list are realized
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BranchCount
open Finset DynamicCover Profile ColourBias TreeBias
open scoped Classical

variable {V : Type*} {m n : ℕ}

def edge (G : Net V) (x y : V) := y ∈ G.adj x

theorem symmetric (G : Net V) : Std.Symm (edge G) := ⟨fun _ _ h => G.rev h⟩

variable {G : Net V} {u v w z : V} {l t : List V}
variable [Fintype V] {x : V → Colour}

abbrev Route (G : Net V) (m : ℕ) := ↥(tails G [] (m+1))

def trace (G : Net V) (m : ℕ) (l : Route G m) := l.val

theorem short (free : (paths (trace G m)).Avoid univ x)
    (ok : Trail G l) (run : Propagates l x) : l.length ≤ m := by
  by_contra! long
  have good : l.take (m+1) ∈ tails G [] (m+1) :=
    mem_tails.mpr ⟨by rw [List.length_take,min_eq_left long], ok.take _⟩
  apply free ⟨_,good⟩ (subset_univ _)
  obtain ⟨c,hc⟩ := run
  exact ⟨c,run_take hc (m+1)⟩

theorem full (g : Clear G m) (free : (paths (trace G m)).Avoid univ x) :
    Full (edge G) x := by
  apply full_of_safe (symmetric G)
  intro a h
  obtain ⟨l,ok,last,str⟩ := shortcut Prod.fst force_turn h
  have t : Trail G ((a::l).map Prod.fst) :=
    ⟨List.isChain_map_of_isChain Prod.fst (fun _ _ h => h.1) ok,str⟩
  have len := short free t ⟨_,chain_run ok⟩
  have nd := t.simple g (len.trans (Nat.le_add_right _ _))
  cases l with
  | nil =>
    have e : a = other a := last
    have d := congrArg Prod.snd e
    simp [other] at d
  | cons b l =>
    apply (List.nodup_cons.mp nd).1
    have e : other a ∈ b::l := by
      rw [← last,List.getLast_cons_cons]
      exact List.getLast_mem (by simp)
    exact List.mem_map.mpr ⟨_,e,rfl⟩

end Mettapedia.Combinatorics.WitnessRigidity.BranchCount
