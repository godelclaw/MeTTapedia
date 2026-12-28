import MettapediaFourColor.LocalPortBatchCut

/-!
# Consecutive cuts remember a common complete colouring
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)

namespace Batch
variable {W : Type} {G H : SimpleGraph W} {p q r : W → Ink} {d e : Ink} {b : W → F2}

def cut (d : Ink) (p : W → Ink) := fun i => bit d (p i)

def Together (H : SimpleGraph W) (x y : W → F2) :=
  ∀ ⦃i j⦄, H.Adj i j → x i = x j → y i ≠ y j

variable {x y : W → F2}

theorem Together.symm (h : Together H x y) : Together H y x :=
  fun _ _ adj r s => h adj s r

theorem Together.left (h : Together H x y) : Viable H x :=
  viable_iff.mpr ⟨y,fun _ _ g => h g.1 g.2⟩

theorem Together.right (h : Together H x y) : Viable H y := h.symm.left

theorem Together.paint (h : Together H x y) (u : d ≠ 0) (v : e ≠ 0) (ne : d ≠ e) :
    ∃ p, Vertex.Proper H p ∧ cut d p = x ∧ cut e p = y := by
  choose p f g using fun i => coordinates u v ne (x i) (y i)
  refine ⟨p,?_,funext f,funext g⟩
  intro i j adj eq
  exact h adj ((f i).symm.trans ((congrArg (bit d) eq).trans (f j)))
    ((g i).symm.trans ((congrArg (bit e) eq).trans (g j)))

theorem reads (h : Vertex.Proper H p) (nz : d ≠ 0) :
    Together H (cut d p) b ↔ Separates H p d b := by
  constructor
  · intro l i j f
    exact l f.1 ((show ∀ x y d : Ink, x+y = d → bit d x = bit d y
      by decide +kernel) _ _ _ f.2)
  intro l i j adj eq
  exact l ⟨adj,(show ∀ x y d : Ink, d ≠ 0 → x ≠ y → bit d x = bit d y → x+y = d
    by decide +kernel) _ _ _ nz (h adj) eq⟩

theorem cut_viable (h : Vertex.Proper H p) (nz : d ≠ 0) : Viable H (cut d p) :=
  (lift_bit nz).mpr ⟨_,h,fun _ => rfl⟩

theorem one_iff (sub : H ≤ G) (hp : Vertex.Proper H p) (u : d ≠ 0) :
    (∃ q, Round H p q d ∧ Vertex.Proper G q) ↔ Viable G (cut d p) := by
  constructor
  · rintro ⟨q,h,g⟩
    exact (lift_bit u).mpr ⟨_,g,fun i => (h.fixed i).symm⟩
  intro h
  obtain ⟨q,g,c⟩ := (lift_bit u).mp h
  exact ⟨q,(round_iff u).mpr ⟨hp,fun _ _ a => g (sub a),fun i => (c i).symm⟩,g⟩

theorem transfer (hp : Vertex.Proper H p) (u : d ≠ 0) (v : e ≠ 0) (ne : d ≠ e) :
    Together H (cut d p) b ↔ ∃ q, Round H p q d ∧ cut e q = b := by
  rw [reads hp u]
  constructor
  · intro h
    obtain ⟨q,g,c⟩ := realize hp u v ne h
    exact ⟨q,g,funext c⟩
  rintro ⟨q,h,rfl⟩
  exact h.separates v ne

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
