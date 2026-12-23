import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthCapacity

/-!
# Perfect binary games and padding to a common depth
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
def Shape : ℕ → Type
  | 0 => Fin 3
  | d+1 => Bool × Shape d × Shape d

def interpret : {d : ℕ} → Shape d → Game
  | 0, x => .done x
  | d+1, t =>
    if t.1 then either (interpret (d := d) t.2.1) (interpret (d := d) t.2.2)
    else both (interpret (d := d) t.2.1) (interpret (d := d) t.2.2)

def Fits (d : ℕ) (g : Game) :=
  ∃ t : Shape d, g ≤ interpret t ∧ interpret t ≤ g

def fork (v : Bool) (x y : Shape d) : Shape (d+1) := (v,x,y)

theorem bits_both (hf : Fits d f) (hg : Fits d g) : Fits (d+1) (both f g) := by
  obtain ⟨x,hx,he⟩ := hf
  obtain ⟨y,hy,hu⟩ := hg
  refine ⟨fork false x y,?_,?_⟩
  · have hh := le_both.mp (le_refl (both f g))
    exact le_both.mpr ⟨hh.1.trans hx,hh.2.trans hy⟩
  have hh := le_both.mp (le_refl (both (interpret x) (interpret y)))
  exact le_both.mpr ⟨hh.1.trans he,hh.2.trans hu⟩

theorem bits_either (hf : Fits d f) (hg : Fits d g) : Fits (d+1) (either f g) := by
  obtain ⟨x,hx,he⟩ := hf
  obtain ⟨y,hy,hu⟩ := hg
  refine ⟨fork true x y,?_,?_⟩
  · have hh := either_le.mp (le_refl (either (interpret x) (interpret y)))
    exact either_le.mpr ⟨hx.trans hh.1,hy.trans hh.2⟩
  have hh := either_le.mp (le_refl (either f g))
  exact either_le.mpr ⟨he.trans hh.1,hu.trans hh.2⟩

theorem Fits.raise (h : Fits m g) (he : m ≤ n) : Fits n g := by
  induction he with
  | refl => exact h
  | step _ ih =>
    obtain ⟨t,ht,hu⟩ := bits_either ih ih
    exact ⟨t,(either_le.mp ht).1,hu.trans (either_le.mpr ⟨le_rfl,le_rfl⟩)⟩

theorem fits_done (x : Fin 3) (d : ℕ) : Fits d (.done x) :=
  Fits.raise (m := 0) ⟨x,le_rfl,le_rfl⟩ (Nat.zero_le d)

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
