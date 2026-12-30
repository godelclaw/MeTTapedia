import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphBlock
import Mettapedia.Combinatorics.WitnessRigidity.PortLineGrid
import Mettapedia.Combinatorics.WitnessRigidity.TripleSelector
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphDisjoint

/-!
# Filter counts for the unmarked and fully marked three-literal grids
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Eight

variable {J V K : Type} [Fintype J] {n : ℕ}

abbrev Places (J : Type) := J × Site
abbrev Observe (J : Type) (n : ℕ) (V : Type) := Bits (PortLine.Site (Places J) n) → V
abbrev All (J : Type) := repeatBits J (fun _ : Site => true)

def Common (s : Slots (Places J) (Places J) n) (π : Observe J n V) (F : K → Finset V) :=
  ∀ d : Places J → Byte, ∃ k,
    Isolation.Success (view π (grid s d (origin _))) F k ∧
    Isolation.Success (view π (grid s d (All J))) F k

variable {s : Slots (Places J) (Places J) n} {π : Observe J n V} {F : K → Finset V}

omit [Fintype J] in
theorem readout (π : Observe J n V) (s : Slots (Places J) (Places J) n) (d : Places J → Byte)
    (x : Bits (Places J)) :
    view π (grid s d x) = modelsAt (At s x) (π ∘ wire s) d := by
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := (models_iff ..).mp hz
    exact ⟨y,hy,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨_,(models_iff ..).mpr ⟨y,hy,rfl⟩,rfl⟩

omit [Fintype J] in
theorem common_iff (hs : Listing s (copies J edge)) :
    Common s π F ↔ Anchors (Conflict s) (π ∘ wire s) F := by
  rw [← shared_iff (p := origin _) hs (by intro i j _ h;cases h)]
  unfold Common Shared
  simp_rw [readout]

theorem grid_bound [Fintype K] (hs : Listing s (copies J edge))
    (he : Function.Injective (π ∘ wire s)) (hc : Common s π F) :
    14 ^ (Fintype.card J * 8) ≤ Fintype.card K * 3 ^ (Fintype.card J * 8) := by
  simpa [Addr] using filters hs he ((common_iff hs).mp hc)

theorem one_grid [Fintype K] [Unique J] (hs : Listing s (copies J edge))
    (he : Function.Injective (π ∘ wire s)) (hc : Common s π F) :
    224934 ≤ Fintype.card K := by
  have hh := grid_bound hs he hc
  rw [Fintype.card_unique] at hh
  norm_num at hh
  omega

theorem physical (J : Type) [Fintype J] :
    ∃ s : Slots (Places J) (Places J) 2, Listing s (copies J edge) ∧
      Maximum (Conflict (A := Addr) s) (4 ^ (Fintype.card J * 8)) ∧
      (∀ (K : Type) [Fintype K] (F : K → Finset (Bits (PortLine.Site (Places J) 2))),
        Common s id F → 14 ^ (Fintype.card J * 8) ≤ Fintype.card K * 3 ^ (Fintype.card J * 8)) ∧
      ∃ U : ((J × Addr) → (Bool × Bool) × Bool) → Finset (Bits (PortLine.Site (Places J) 2)),
        Common s id U := by
  obtain ⟨s,hs⟩ := listing (m := 2) (fun p : Places J => (degree p).le)
  refine ⟨s,hs,by simpa [Addr] using maximum (A := Addr) hs,fun K _ F h =>
    grid_bound (π := id) hs (wire_injective s) h,?_⟩
  obtain ⟨U,hU⟩ := eight hs (wire_injective s)
  exact ⟨U,(common_iff hs).mpr hU⟩

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
