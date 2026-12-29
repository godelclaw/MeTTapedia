import MettapediaFourColor.LocalPortBinaryReturn

/-!
# The fibres of the map to physical edge labels
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

abbrev Adjacent (H : SimpleGraph W) := {e : W × W // H.Adj e.1 e.2}

def record (H : SimpleGraph W) (p : W → Ink) (e : Adjacent H) : Ink :=
  Cube.name p e.1.1 e.1.2

theorem Different.ne (h : Different H p q) : record H p ≠ record H q := by
  obtain ⟨i,j,e,d⟩ := h
  exact fun v => d (congrFun v ⟨(i,j),e⟩)

/-- The only freedom left by the edge labels is a separate translation
on each connected component, including any erased isolated vertices. -/
def Flat (H : SimpleGraph W) (v : W → Ink) := ∀ ⦃i j⦄, H.Adj i j → v i = v j

theorem flat_iff : Flat H (p+q) ↔ record H p = record H q := by
  have eq : ∀ a b c d : Ink, a+b = c+d ↔ a+c = b+d := by decide +kernel
  constructor
  · intro h
    funext e
    exact (eq _ _ _ _).mp (h e.2)
  intro h i j e
  exact (eq _ _ _ _).mpr (congrFun h ⟨(i,j),e⟩)

theorem Flat.stable {v : W → Ink} (h : Flat H v) : record H (p+v) = record H p := by
  funext e
  change p _ + v _ + (p _ + v _) = p _ + p _
  rw [h e.2]
  exact (show ∀ a b c : Ink, a+c + (b+c) = a+b by decide +kernel) _ _ _

theorem Flat.route [Finite W] {v : W → Ink} (h : Flat H v) (ok : Vertex.Proper H p) :
    Vertex.Route H p (p+v) := by
  have finish : Vertex.Proper H (p+v) := by
    intro i j e u
    rw [Pi.add_apply,Pi.add_apply,h e] at u
    exact ok e (add_right_cancel u)
  refine (projections ok finish (a := ink 1) (b := ink 2) (by decide +kernel)
    (by decide +kernel)).mpr ⟨0,?_⟩
  intro i j e a y
  simp only [Function.comp_apply,Pi.add_apply,h e] at y
  exact (show ∀ x y c : Ink, x ≠ y → bit (ink 1) x = bit (ink 1) y →
    bit (ink 2) (x+c) ≠ bit (ink 2) (y+c) by decide +kernel) _ _ _ (ok e) a y

variable [Fintype W]
attribute [local instance] Classical.propDecidable

def levels (H : SimpleGraph W) : Finset (W → Ink) := Finset.univ.filter (Flat H)
def reach (H : SimpleGraph W) (p : W → Ink) := Finset.univ.filter (Vertex.Route H p)
def sheets (H : SimpleGraph W) (p : W → Ink) := (reach H p).image (record H)

theorem member : q ∈ reach H p ↔ Vertex.Route H p q := by simp [reach]
theorem levels_pos (H : SimpleGraph W) : 0 < (levels H).card :=
  Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ _ => rfl⟩⟩

theorem card_record (ok : Vertex.Proper H p) (e : q ∈ reach H p) :
    ((reach H p).filter (fun r => record H r = record H q)).card = (levels H).card := by
  refine (Finset.card_bij (fun v _ => q+v) ?_ ?_ ?_).symm
  · intro v hv
    have h := (Finset.mem_filter.mp hv).2
    have path := member.mp e
    exact Finset.mem_filter.mpr
      ⟨member.mpr (path.trans (h.route (Vertex.route_proper ok path))),h.stable⟩
  · exact fun _ _ _ _ u => add_left_cancel u
  intro r hr
  refine ⟨q+r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    flat_iff.mpr (Finset.mem_filter.mp hr).2.symm⟩,?_⟩
  funext i
  exact (show ∀ a b : Ink, a+(a+b) = b by decide +kernel) _ _

theorem accounting (ok : Vertex.Proper H p) :
    (reach H p).card = (sheets H p).card * (levels H).card := by
  calc
    _ = ∑ f ∈ sheets H p, ((reach H p).filter (fun r => record H r = f)).card :=
      Finset.card_eq_sum_card_fiberwise (fun r h => Finset.mem_image_of_mem _ h)
    _ = ∑ _f ∈ sheets H p, (levels H).card := by
      refine Finset.sum_congr rfl fun f hf => ?_
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
      exact card_record ok hq
    _ = _ := by simp

end
end FourColor.Augment.Local.Port.Vertex.Binary
