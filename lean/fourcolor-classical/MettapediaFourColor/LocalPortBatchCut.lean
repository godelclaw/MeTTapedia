import MettapediaFourColor.LocalPortBatchRound

/-!
# A single separating cut for two consecutive rounds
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

/-- The two palettes may be any ordered basis of the Klein group. -/
theorem coordinates (u : d ≠ 0) (v : e ≠ 0) (ne : d ≠ e)
    (b c : F2) : ∃ t, bit d t = b ∧ bit e t = c :=
  (show ∀ d e : Ink, d ≠ 0 → e ≠ 0 → d ≠ e → ∀ b c, ∃ t,
    bit d t = b ∧ bit e t = c by decide +kernel) d e u v ne b c

def Separates (H : SimpleGraph W) (p : W → Ink) (d : Ink) (b : W → F2) :=
  ∀ ⦃x y⦄, (Vertex.chains H p d).Adj x y → b x ≠ b y

def Two (G H : SimpleGraph W) (p : W → Ink) (d e : Ink) :=
  ∃ q r, Round H p q d ∧ Round H q r e ∧ Vertex.Proper G r

theorem Round.separates (h : Round H p q d) (v : e ≠ 0) (ne : d ≠ e) :
    Separates H p d (fun i => bit e (q i)) := by
  intro x y g
  exact (show ∀ d e x y : Ink, d ≠ 0 → e ≠ 0 → d ≠ e → x+y = d →
      bit e x ≠ bit e y by decide +kernel)
    _ _ _ _ h.nz v ne ((h.preserves g.1).mp g.2)

theorem realize (ok : Vertex.Proper H p) (u : d ≠ 0) (v : e ≠ 0) (ne : d ≠ e)
    (s : Separates H p d b) :
    ∃ q, Round H p q d ∧ ∀ x, bit e (q x) = b x := by
  choose q k l using fun i => coordinates u v ne (bit d (p i)) (b i)
  refine ⟨q,(round_iff u).mpr ⟨ok,?_,fun i => (k i).symm⟩,l⟩
  intro x y f same
  have eq := (k x).symm.trans ((congrArg (bit d) same).trans (k y))
  have delta := (show ∀ d x y : Ink, d ≠ 0 → x ≠ y → bit d x = bit d y →
    x+y = d by decide +kernel) _ _ _ u (ok f) eq
  exact s ⟨f,delta⟩ ((l x).symm.trans ((congrArg (bit e) same).trans (l y)))

theorem lift_bit (v : e ≠ 0) : Viable G b ↔
    ∃ r, Vertex.Proper G r ∧ ∀ x, bit e (r x) = b x := by
  rw [viable_iff]
  obtain ⟨d,u,ne⟩ := (show ∀ e : Ink, ∃ d : Ink, d ≠ 0 ∧ d ≠ e by decide +kernel) e
  constructor
  · rintro ⟨a,h⟩
    choose r f g using fun x => coordinates u v ne (a x) (b x)
    refine ⟨r,?_,g⟩
    intro x y adj same
    exact h ⟨adj,(g x).symm.trans ((congrArg (bit e) same).trans (g y))⟩
      ((f x).symm.trans ((congrArg (bit d) same).trans (f y)))
  rintro ⟨r,h,f⟩
  refine ⟨fun i => bit d (r i),?_⟩
  intro x y adj
  have eq := (f x).trans (adj.2.trans (f y).symm)
  exact (show ∀ d e x y : Ink, d ≠ 0 → e ≠ 0 → d ≠ e → x ≠ y →
    bit e x = bit e y → bit d x ≠ bit d y by decide +kernel)
    _ _ _ _ u v ne (h adj.1) eq

/-- Only the first direction matters. The second may be either of the
other two. On the whole graph both sides of the cut must be bipartite. -/
theorem two_iff (sub : H ≤ G) (ok : Vertex.Proper H p)
    (u : d ≠ 0) (v : e ≠ 0) (ne : d ≠ e) :
    Two G H p d e ↔ ∃ b, Separates H p d b ∧ Viable G b := by
  constructor
  · rintro ⟨q,r,h,g,k⟩
    exact ⟨_,h.separates v ne,(lift_bit v).mpr ⟨r,k,fun i => (g.fixed i).symm⟩⟩
  rintro ⟨b,s,l⟩
  obtain ⟨q,h,f⟩ := realize ok u v ne s
  obtain ⟨r,k,t⟩ := (lift_bit v).mp l
  exact ⟨q,r,h,(round_iff v).mpr ⟨h.last,fun _ _ g => k (sub g),
    fun i => (f i).trans (t i).symm⟩,k⟩

theorem Two.repair [Finite W] (h : Two G H p d e) :
    ∃ r, Vertex.Route H p r ∧ Vertex.Proper G r := by
  obtain ⟨_,r,f,g,h⟩ := h
  exact ⟨r,f.route.trans g.route,h⟩

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
