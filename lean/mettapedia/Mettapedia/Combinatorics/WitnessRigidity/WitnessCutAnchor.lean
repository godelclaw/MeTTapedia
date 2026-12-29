import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutCompose

/-!
# The transcript product bound for each column through a common witness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation
open scoped Classical

noncomputable section

variable {I X J K Y T : Type*} {U : Finset I} {A P : Bits I → Prop}
variable {f : X → Bits I} {w : ℕ} {R : Bits I → Y → Prop} {F : K → Finset Y}

variable {d : Y} {k : K} {yes : K → Prop} {c : Y → ℕ}

theorem anchor_view (hd : Decodes (fun x => Success (R x) F) yes P)
    (ha : ∀ x, R x d) (hu : ∀ x, P x → Alone (R x) d)
    (hk : d ∈ F k)
    (h : ∀ y ∈ (F k).erase d, View U P (fun x => R x y) (c y)) :
    View U P P (∏ y ∈ (F k).erase d, c y) := by
  rw [← prod_attach]
  apply view_pi (B := fun y : ↥((F k).erase d) => fun x => R x y.val)
    (c := fun y => c y.val) (fun y => h y.val y.property)
  intro x z hh
  have hs := (alone_success (hu z.val z.property) F k).mpr hk
  have he : Success (R (splice U x.val z.val)) F k := by
    refine (success_congr (Q := R z.val) (fun y hy => ?_)).mpr hs
    by_cases hn : y = d
    · subst y
      exact iff_of_true (ha _) (ha _)
    exact hh ⟨y,mem_erase.mpr ⟨hn,hy⟩⟩
  exact (hd _ k he).symm.trans (hd _ k hs)

theorem Fooling.column [Fintype X] (h : Fooling U P f)
    (hd : Decodes (fun x => Success (R x) F) yes P)
    (ha : ∀ x, R x d) (hu : ∀ x, P x → Alone (R x) d)
    (hk : d ∈ F k)
    (hv : ∀ y ∈ (F k).erase d, View U P (fun x => R x y) w) :
    Fintype.card X ≤ w ^ ((F k).card-1) := by
  have he := h.bound (anchor_view (c := fun _ => w) hd ha hu hk hv)
  rwa [prod_const,card_erase_of_mem hk] at he

theorem Fooling.all_columns [Fintype X] [Fintype K] (h : Fooling U P f)
    (hd : Decodes (fun x => Success (R x) F) yes P)
    (hv : ∀ x, P x → ∃ k, Success (R x) F k)
    (hc : ∀ y, View U P (fun x => R x y) (c y)) :
    Fintype.card X ≤ ∑ k : ↥(univ.filter yes), ∏ y ∈ F k.val, c y :=
  h.bound (view_decode hd hv hc)

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
