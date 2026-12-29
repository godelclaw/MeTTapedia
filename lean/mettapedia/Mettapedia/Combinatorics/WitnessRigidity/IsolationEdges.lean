import Mettapedia.Combinatorics.WitnessRigidity.IsolationTransfer
import Mettapedia.Combinatorics.WitnessRigidity.PercentDeficit

/-!
# A necessary column size from separated negative instances
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection LabelCover
open scoped Classical

noncomputable section

variable {I Y K L : Type*} {G : I → I → Prop} {side : I → Bool}
variable {F : K → Finset Y} {T : I → Finset L} {d : Y}

/-- The extra witnesses of distinct negative instances are disjoint.
The same instance may be indexed repeatedly if its indices carry distinct tags. -/
theorem mandatory {R : Bits I → Y → Prop} {P : Bits I → Prop}
    {E A : Type*} [Fintype E] [Fintype A]
    (hp : ∃ x, P x) (hd : ∀ x, R x d) (hu : ∀ x, P x → Alone (R x) d)
    (x : E → Bits I) (tag : E → A) (hn : ∀ e, ¬ P (x e))
    (hs : ∀ e f y, tag e = tag f → y ≠ d → R (x e) y → R (x f) y → e = f)
    (hr : ∃ yes, Decodes (fun z => Success (R z) F) yes P)
    {k : K} (hk : d ∈ F k) :
    Fintype.card E ≤ Fintype.card A * ((F k).card-1) := by
  have he := (decoder_iff F hp hd hu).mp hr
  choose y hy hd' hy' using fun e => he (x e) (hn e) k hk
  let f : E → A × ↥((F k).erase d) :=
    fun e => (tag e,⟨y e,mem_erase.mpr ⟨hd' e,hy e⟩⟩)
  have hi : Function.Injective f := by
    intro e j h
    have hh : y e = y j := congrArg (fun z => z.2.val) h
    exact hs e j (y e) (congrArg Prod.fst h) (hd' e) (hy' e) (hh.symm ▸ hy' j)
  have hb := Fintype.card_le_of_injective f hi
  rwa [Fintype.card_prod,Fintype.card_coe,card_erase_of_mem hk] at hb

def endpoints (e : I × I) : Bits I := fun i => decide (i = e.1 ∨ i = e.2)

theorem endpoints_true (e : I × I) (j : I) :
    endpoints e j = true ↔ j = e.1 ∨ j = e.2 := by simp [endpoints]

theorem endpoints_illegal {e : I × I} (he : G e.1 e.2) : ¬ Legal G (endpoints e) :=
  fun h => h he ((endpoints_true e e.1).mpr (Or.inl rfl)) ((endpoints_true e e.2).mpr (Or.inr rfl))

theorem active_pair (ht : Represents T (Legal G))
    {a : L} {z : Bits I} (he : Enabled T z a) :
    ∃ i j, G i j ∧ a ∈ T i ∧ a ∈ T j := by
  let u := fun i => decide (a ∈ T i)
  have hn : ¬ Legal G u := by
    intro h
    exact (ht u).mp h ⟨a,he.1,fun i hi => by simp [u,hi]⟩
  unfold Legal at hn
  push Not at hn
  obtain ⟨i,j,hg,hi,hj⟩ := hn
  exact ⟨i,j,hg,of_decide_eq_true hi,of_decide_eq_true hj⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
