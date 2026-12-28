import MettapediaFourColor.LocalPortFlankRise

/-!
# Kempe invariance of the flank test
-/
namespace FourColor.Augment.Local.Port.Dual.Flank
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {d : Ink}
  {l r s t u v x y a b c e : W}

/-- Any ambient graph containing these two fans inherits the obstruction. -/
theorem invariant (f : Fan H l r s t u x a b) (g : Fan H l r s t v y c e)
    (uv : H.Adj u v) (hp : Vertex.Proper H p) (path : Vertex.Route H p q) :
    p l = p r ↔ q l = q r := by
  have forward : ∀ {p q : W → Ink} {d : Ink}, Round H p q d →
      p l = p r → q l = q r := by
    intro w z m h he
    rcases centre f g uv h.start he with i|i
    · exact across f g uv h he i
    · exact across g f uv.symm h he i
  induction path with
  | refl => exact Iff.rfl
  | tail h s ih =>
    obtain ⟨_,nz,i,rfl⟩ := s
    have r := Round.single (x := i) (Vertex.route_proper hp h) nz
    exact ih.trans ⟨forward r,forward ((round_iff nz).mpr
      ⟨r.last,r.start,fun j => (r.fixed j).symm⟩)⟩

/-- A single five-cycle cannot meet these three flank constraints in a
proper colouring that leaves a fourth colour for the hub. -/
theorem rim {z : W} (hp : Vertex.Proper H p)
    (ax : H.Adj a x) (bx : H.Adj b x) (ex : H.Adj e x)
    (ab : H.Adj a b) (ce : H.Adj c e) (ez : H.Adj e z) (za : H.Adj z a)
    (linear : p a = p c) (skip : p b ≠ p e) (last : p b ≠ p z)
    (zx : H.Adj z x) : False := by
  have ae : p e ≠ p a := linear.symm ▸ (hp ce).symm
  exact hp ez (unique (hp ax) (hp ab).symm (hp bx) ae (hp ex) (hp za) (hp zx) skip last)

end
end FourColor.Augment.Local.Port.Dual.Flank
