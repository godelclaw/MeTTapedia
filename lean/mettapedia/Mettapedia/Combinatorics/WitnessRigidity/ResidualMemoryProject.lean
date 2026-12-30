import Mettapedia.Combinatorics.WitnessRigidity.ReplicationAlias
import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryExact

/-!
# Substitution of constants and signed literals without aliases
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram ProbeProjection Replication
open scoped Classical

noncomputable section

variable {I J Q : Type*} {p : Wiring I J} {M : Machine J Q}
variable {i : I} {j : J} {d : Bool} {f : Test I} {g : Test J}
variable {S : Set (Test I)} {T : Set (Test J)} {b k : ℕ}

def project (p : Wiring I J) (g : Test J) : Test I := fun x => g (p.bit x)

theorem silent (p : Wiring I J) (g : Test J) (hn : p.tap j = none) :
    project p (fixBit g j (p.mask j)) = project p g := by
  funext x
  apply congrArg g
  funext u
  by_cases e : u = j
  · subst u; simp [Wiring.bit,hn]
  · simp [e]

variable [Fintype J]

theorem signed (hp : p.Separate univ) (g : Test J) (he : p.tap j = some i) (d : Bool) :
    project p (fixBit g j (d ^^ p.mask j)) = fixBit (project p g) i d := by
  funext x
  apply congrArg g
  funext u
  by_cases e : u = j
  · subst u; simp [Wiring.bit,he]
  cases h : p.tap u with
  | none => simp [Wiring.bit,h,e]
  | some v =>
    have hv : v ≠ i := fun h' => e (hp u (mem_univ _) j (mem_univ _) i (h' ▸ h) he)
    simp [Wiring.bit,h,e,hv]

theorem Closed.next_project (ht : Closed T) (hp : p.Separate univ)
    (hg : g ∈ T) (hf : ¬Flat (project p g)) :
    ∃ i, Essential (project p g) i ∧ ∀ d, fixBit (project p g) i d ∈ project p '' T := by
  induction g using WellFounded.induction (measure (fun g : Test J => (scope g).card)).wf with
  | h g ih =>
    obtain ⟨j,hj,hc⟩ := ht g hg (fun h => hf fun x y => h _ _)
    have go (d : Bool) (he : project p (fixBit g j d) = project p g) :
        ∃ i, Essential (project p g) i ∧ ∀ d, fixBit (project p g) i d ∈ project p '' T := by
      have hh := ih _ (shrink hj d) (hc d) (he ▸ hf)
      rwa [he] at hh
    cases ht : p.tap j with
    | none => exact go _ (silent p g ht)
    | some i =>
      by_cases he : Essential (project p g) i
      · exact ⟨i,he,fun d => ⟨_,hc _,signed hp g ht d⟩⟩
      exact go _ ((signed hp g ht false).trans (ignore he _))

theorem Closed.project (ht : Closed T) (hp : p.Separate univ) :
    Closed (ResidualMemory.project p '' T) := by
  rintro _ ⟨g,hg,rfl⟩
  exact ht.next_project hp hg

theorem project_size [Fintype I] (p : Wiring I J) (T : Set (Test J)) :
    Fintype.card (project p '' T) ≤ Fintype.card T := by
  let e (f : T) : (project p '' T) := ⟨_,Set.mem_image_of_mem _ f.property⟩
  apply Fintype.card_le_of_surjective e
  rintro ⟨_,g,hg,rfl⟩
  exact ⟨⟨g,hg⟩,rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
