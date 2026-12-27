import Mettapedia.Combinatorics.WitnessRigidity.ClauseGraphWitness

/-!
# Every proper colouring supplies one consistent assignment for all clauses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
open Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {V X Y : Type*} {m n : ℕ}

noncomputable section

variable {H : Formula V m}

theorem normalize (h : Colourable H) :
    ∃ c, proper (Link H) c ∧ ∀ a, c (palette H a) = a := by
  obtain ⟨c,g⟩ := h
  let f := fun a => c (palette H a)
  have inj : Function.Injective f := by
    intro a b e
    by_contra n
    exact g _ _ (.different n) e
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨fun v => e.symm (c v),fun _ _ h => e.symm.injective.ne (g _ _ h),
    fun a => e.symm_apply_apply a⟩

theorem complement : ∀ a b : Colour, a ≠ 2 → b ≠ 2 → a ≠ b →
    b = paint (!(decode a)) := by
  unfold paint decode
  decide +kernel

theorem assignment {c : Vertex H → Colour} (h : proper (Link H) c)
    (base : ∀ a, c (palette H a) = a) :
    ∃ z, ∀ l, c (literal H l) = paint (truth z l) := by
  have b (l) : c (literal H l) ≠ 2 := by
    have := h _ _ (.boolean l)
    rw [base] at this
    exact this
  refine ⟨fun v => decode (c (literal H (v,false))),?_⟩
  rintro ⟨v,t⟩
  cases t
  · exact (from_colour _ (b _)).symm
  exact complement _ _ (b _) (b _) (h _ _ (.complement v))

theorem reverse (h : Colourable H) : ∃ z, satisfies H z := by
  obtain ⟨c,g,base⟩ := normalize h
  obtain ⟨z,t⟩ := assignment g base
  refine ⟨z,fun i => ?_⟩
  refine true_clause (s := H.word i) (c := fun u => c (embed H i u))
    ⟨base,fun j => t _⟩ ?_
  exact fun _ _ e => g _ _ (.clause i e)

theorem iff_sat {o : V → Bool} (h : suited H o) :
    Colourable H ↔ ∃ z, satisfies H z :=
  ⟨reverse,fun ⟨_,t⟩ => forward h t⟩

theorem prepared_iff_sat (h : prepared H) :
    Colourable H ↔ ∃ z, satisfies H z :=
  iff_sat (ready H h (fun _ => false))

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
