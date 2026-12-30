import Mettapedia.Combinatorics.WitnessRigidity.FiberLiftSelector
import Mettapedia.Combinatorics.WitnessRigidity.TriggerCopies

/-!
# Local tests on a single group of witness bits per label
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw
open scoped Classical

noncomputable section

variable {I E K : Type} {r g : ℕ} {a : Setting E r} {T : I → Finset E}
variable {P : Bits I → Prop} {x : Bits I} {y : Word E r} {e : E}
variable {F : K → Column E r} {k : K}

def Calls (T : I → Finset E) (a : Setting E r) (i : I) (y : Word E r) :=
  ∃ j ∈ (T i) ×ˢ (univ : Finset (Fin r)), Hit a y j

def Answers (T : I → Finset E) (a : Setting E r) (x : Bits I) (y : Word E r) :=
  y = center a ∨ ((∃ i, Calls T a i y) ∧ ∀ i, Calls T a i y → x i = true)

theorem present (T : I → Finset E) (a : Setting E r) (x : Bits I) :
    Answers T a x (center a) := .inl rfl

theorem unique (hp : Represents T P) (hx : P x) : Alone (Answers T a x) (center a) := by
  intro y
  refine or_iff_left ?_
  rintro ⟨⟨i,j,hj,h⟩,ht⟩
  apply (hp x).mp hx
  exact ⟨j.1,⟨i,(mem_product.mp hj).1⟩,fun u hu => ht _ ⟨j,mem_product.mpr ⟨hu,mem_univ _⟩,h⟩⟩

theorem Single.answers (hs : Single a y e) (he : Enabled T x e) : Answers T a x y := by
  obtain ⟨i,hi⟩ := he.1
  obtain ⟨j,rfl,hj,ho⟩ := hs
  refine .inr ⟨⟨i,j,mem_product.mpr ⟨hi,mem_univ _⟩,hj⟩,?_⟩
  rintro u ⟨l,hl,h⟩
  obtain rfl := ho l h
  exact he.2 _ (mem_product.mp hl).1

variable [Fintype E]

/-- Every enabled label at a successful column containing the center
must lie in its fixed exceptional set. -/
theorem confined (hd : center a ∈ F k) (hs : Success (Answers T a x) F k)
    (he : Enabled T x e) : e ∈ missing (F k) a := by
  refine mem_missing.mpr ⟨hd,?_⟩
  rintro ⟨y,hy,h⟩
  exact (shared_success (present T a x) hd).mp hs ⟨y,hy,h.ne,h.answers he⟩

omit [Fintype E] in
theorem zeros (hp : Represents T P) (hx : P x) (S : Finset E) :
    ∃ U : Finset I, U.card ≤ S.card ∧ ZeroOn U x ∧
      ∀ z, ZeroOn U z → ∀ e ∈ S, ¬ Enabled T z e := by
  let W := S.filter fun e => ∃ i, e ∈ T i
  have hh (e : W) : ∃ i, e.val ∈ T i ∧ x i = false := by
    by_contra! h
    exact (hp x).mp hx ⟨e.val,(mem_filter.mp e.property).2,fun j hj => by
      have := h j hj
      cases he : x j <;> simp_all⟩
  choose i hi using hh
  refine ⟨univ.image i,card_image_le.trans ?_,?_,?_⟩
  · rw [card_univ,Fintype.card_coe]
    exact card_filter_le _ _
  · intro j hj
    obtain ⟨e,_,rfl⟩ := mem_image.mp hj
    exact (hi e).2
  intro z hz e he h
  let w : W := ⟨e,mem_filter.mpr ⟨he,h.1⟩⟩
  exact Bool.false_ne_true ((hz _ (mem_image_of_mem i (mem_univ w))).symm.trans
    (h.2 _ (hi w).1))

/-- The extra predicate can restrict the admissible answers arbitrarily.
It is enough to control the columns ever admissible on positive inputs. -/
theorem local_certificates {G : I → I → Prop} (ht : Represents T (Legal G))
    {ok : Bits I → K → Prop}
    (ho : ∀ x k, ok x k → Success (Answers T a x) F k)
    (hu : ∀ x, Legal G x → ∀ k, ok x k → (missing (F k) a).card ≤ g) :
    Certifies G ok g := by
  intro x hx k hk
  have hd := (alone_success (unique ht hx) F k).mp (ho x k hk)
  obtain ⟨U,hc,hz,he⟩ := zeros ht hx (missing (F k) a)
  refine ⟨U,hc.trans (hu x hx k hk),hz,?_⟩
  intro z h hz
  apply (ht z).mpr
  rintro ⟨e,h'⟩
  exact he z h e (confined hd (ho z k hz) h') h'

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
