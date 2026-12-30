import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramTrace

/-!
# Essential probes and families of Boolean residuals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

abbrev Test (I : Type*) := Bits I → Prop

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

def fixBit (f : Test I) (i : I) (d : Bool) : Test I :=
  fun x => f (Function.update x i d)

def Essential (f : Test I) (i : I) := ∃ d, fixBit f i d ≠ f

def Flat (f : Test I) := ∀ x y, f x → f y

def Closed (S : Set (Test I)) :=
  ∀ f ∈ S, ¬Flat f → ∃ i, Essential f i ∧ ∀ d, fixBit f i d ∈ S

theorem ignore (h : ¬Essential f i) (d : Bool) : fixBit f i d = f :=
  Classical.byContradiction fun he => h ⟨d,he⟩

theorem fixed (f : Test I) (i : I) (d : Bool) : ¬Essential (fixBit f i d) i := by
  rintro ⟨v,hv⟩
  apply hv
  funext x
  simp [fixBit]

theorem inherited (h : Essential (fixBit f i d) j) : Essential f j := by
  have hn : j ≠ i := fun e => fixed f i d (e ▸ h)
  by_contra he
  obtain ⟨v,hv⟩ := h
  apply hv
  funext x
  change f (Function.update (Function.update x j v) i d) = _
  rw [Function.update_comm hn]
  exact congrFun (ignore he v) _

variable [Fintype I]

def scope (f : Test I) := univ.filter (Essential f)

theorem in_scope : i ∈ scope f ↔ Essential f i := by simp [scope]

theorem small (f : Test I) (i : I) (d : Bool) :
    scope (fixBit f i d) ⊆ scope f :=
  fun _ h => in_scope.mpr (inherited (in_scope.mp h))

theorem shrink (h : Essential f i) (d : Bool) :
    (scope (fixBit f i d)).card < (scope f).card := by
  apply card_lt_card
  refine ⟨small _ _ _,fun h' => fixed f i d ?_⟩
  exact in_scope.mp (h' (in_scope.mpr h))

theorem flat_scope (h : Flat f) : scope f = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨d,hd⟩ := in_scope.mp hi
  exact hd (funext fun x => propext ⟨h _ _,h _ _⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
