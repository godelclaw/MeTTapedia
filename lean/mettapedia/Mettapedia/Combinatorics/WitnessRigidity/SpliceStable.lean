import Mettapedia.Combinatorics.WitnessRigidity.SpliceMask

/-!
# Stable observations can always be subtracted from separated masks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} {U V O : Bits I → Finset I} {x y : Bits I} {i j : I}

def mask (U : Bits I → Finset I) (x : Bits I) (i : I) := decide (i ∈ U x)

@[simp] theorem mask_eq : mask U x i = mask V y j ↔ (i ∈ U x ↔ j ∈ V y) := by
  simp [mask]

def Compatible (U : Bits I → Finset I) (x y : Bits I) :=
  ∀ i, i ∈ U x → i ∈ U y → x i = y i

/-- On compatible inputs the observed coordinates do not detect any
difference. -/
def Local (U : Bits I → Finset I) :=
  ∀ x y, Compatible U x y → Agrees x y (U x)

theorem local_of_stable (h : Stable U) : Local U := by
  intro x y he
  let z : Bits I := fun i => if i ∈ U x then x i else y i
  have hx : Agrees x z (U x) := fun i hi => by simp [z,hi]
  have hy : Agrees y z (U y) := fun i hi => by
    by_cases hj : i ∈ U x
    · simp [z,hj,he i hj hi]
    · simp [z,hj]
  have hh := (h x z hx).symm.trans (h y z hy)
  exact fun i hi => (he i hi (hh ▸ hi)).symm

theorem Local.subset (h : Local U) (hy : Agrees x y (U x)) : U y ⊆ U x := by
  intro i hi
  by_contra hn
  have hh : Agrees x (toggle i x) (U x) :=
    fun j hj => toggle_else (by rintro rfl; contradiction) _
  have ht := h (toggle i x) x (fun j _ hj => hh _ hj)
  have hg : i ∉ U (toggle i x) := by
    intro he
    have := ht i he
    simp at this
  have hb := h y x (fun j _ hj => hy _ hj)
  have he := h y (toggle i x) (fun j hj hk =>
    (hb j hj).symm.trans (toggle_else (by rintro rfl; contradiction) _).symm)
  have hf := (he i hi).trans (hb i hi).symm
  simp at hf

theorem Local.stable (h : Local U) : Stable U :=
  fun _ _ he => Subset.antisymm (h.subset he)
    (h.subset fun i hi => (he i (h.subset he hi)).symm)

theorem stable_iff : Stable U ↔ Local U := ⟨local_of_stable,Local.stable⟩

theorem separated_of_stable (hu : Stable U) : Separated (mask U) := by
  intro x y hn
  by_cases hh : Compatible U x y
  · have he := hu x y (local_of_stable hu x y hh)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,hi,mask_eq.mpr (by rw [he])⟩
  · unfold Compatible at hh
    push Not at hh
    obtain ⟨i,hx,hy,hi⟩ := hh
    exact ⟨i,hi,mask_eq.mpr (by simp [hx,hy])⟩

def minus (U O : Bits I → Finset I) (x : Bits I) := U x \ O x

theorem subtract (hv : Separated (mask V)) (ho : Stable O) :
    Separated (mask (minus V O)) := by
  intro x y hn
  by_cases hh : Compatible O x y
  · have he := ho x y (local_of_stable ho x y hh)
    obtain ⟨i,hi,hv'⟩ := hv _ _ hn
    refine ⟨i,hi,mask_eq.mpr ?_⟩
    simp only [minus,mem_sdiff,he,mask_eq.mp hv']
  · unfold Compatible at hh
    push Not at hh
    obtain ⟨i,hx,hy,hi⟩ := hh
    exact ⟨i,hi,mask_eq.mpr (by simp [minus,hx,hy])⟩

variable [Fintype I]

/-- One comparison bit suffices to select the second set of probes. -/
def branch (i : I) (b : Bool) (S : Finset I) (x : Bits I) :=
  if x i = b then insert i S else univ

theorem branch_stable (i : I) (b : Bool) (S : Finset I) : Stable (branch i b S) := by
  intro x y he
  have hh := he i (by unfold branch; split <;> simp)
  simp [branch,hh]

theorem stable_of_branches (h : ∀ i b S, Separated (mask (minus (branch i b S) O))) :
    Stable O := by
  apply Local.stable
  intro x y he i hi
  by_contra hn
  obtain ⟨j,hj,hv⟩ := h i (x i) (O y) x y (fun hh => hn (by rw [hh]))
  have hf := mask_eq.mp hv
  simp only [minus,mem_sdiff,branch,ite_true,ite_eq_right hn,mem_insert,mem_univ] at hf
  by_cases hu : j ∈ O y
  · have hh : j ∉ O x := fun hk => hj (he j hk hu)
    simp [hu,hh] at hf
  · have hh := hf.mpr ⟨trivial,hu⟩
    exact hh.2 (hh.1.resolve_right hu ▸ hi)

theorem stable_iff_subtract : Stable O ↔
    ∀ V, Separated (mask V) → Separated (mask (minus V O)) :=
  ⟨fun ho _ hv => subtract hv ho,fun h => stable_of_branches
    (fun i b S => h _ (separated_of_stable (branch_stable i b S)))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
