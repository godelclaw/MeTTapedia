import MettapediaFourColor.LocalPortZigzagFold

/-!
# An unshrinking odd level supplies distinct successors
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k n j : ℕ} {p : Profile G k n}

namespace Front
variable (f : Front p j)

variable [DecidableRel G.Adj]

theorem cover (g : Geometry G) (v) : p.h v = 2 * j + 2 ↔ ∃ i, f.r i = v := by
  constructor
  · intro l
    have := f.live
    obtain ⟨x,e,t⟩ := p.prev v (by omega) (by omega)
    obtain ⟨i,rfl⟩ := (f.lower x).mp (by omega)
    obtain ⟨a,rfl⟩ := (finRotate k).surjective i
    rcases f.lower_list g a v e.symm with z|z|z
    · exact ⟨_,z.symm⟩
    · exact ⟨_,z.symm⟩
    rw [z,f.prev_h] at l
    omega
  rintro ⟨i,rfl⟩
  exact f.upper i

theorem advance_unique (g : Geometry G) (i) (v) (e : G.Adj (f.r i) v)
    (u : p.h v = 2 * j + 3) : f.ahead i = v := by
  rcases f.upper_list g i _ e with z|z|z
  · rw [z,f.level] at u; omega
  · rw [z,f.level] at u; omega
  exact z.symm

theorem behind_unique (g : Geometry G) (i) (v) (e : G.Adj (f.l i) v)
    (u : p.h v = 2 * j) : f.behind i = v := by
  obtain ⟨a,rfl⟩ := (finRotate k).surjective i
  rcases f.lower_list g a v e with z|z|z
  · rw [z,f.upper] at u; omega
  · rw [z,f.upper] at u; omega
  exact z.symm

theorem onto (g : Geometry G) (h : j < n) (v) :
    p.h v = 2*(j+1) + 1 ↔ ∃ i, f.ahead i = v := by
  constructor
  · intro l
    obtain ⟨x,e,t⟩ := p.prev v (by omega) (by omega)
    obtain ⟨i,rfl⟩ := (f.cover g x).mp (by omega)
    exact ⟨i,f.advance_unique g i v e.symm (by omega)⟩
  rintro ⟨i,rfl⟩
  rw [f.next_h]; omega

theorem unmerged (g : Geometry G) (h : j < n) : Function.Injective f.ahead := by
  classical
  have eq : Finset.univ.image f.ahead = shell p.h (2*(j+1) + 1) := by
    ext x; simp [shell,f.onto g h]
  have z : (Finset.univ.image f.ahead).card = (Finset.univ : Finset (Fin k)).card :=
    le_antisymm Finset.card_image_le (by
      rw [eq,Finset.card_univ,Fintype.card_fin]
      exact p.wide _ h)
  exact fun _ _ e => Finset.card_image_iff.mp z (Finset.mem_univ _) (Finset.mem_univ _) e

theorem corner (g : Geometry G) (h : j < n) (i) :
    ∃ z, p.h z = 2*(j+1) + 2 ∧ G.Adj (f.ahead i) z ∧ G.Adj (f.ahead (finRotate k i)) z := by
  obtain ⟨d,e,z,a,b,c,r,s,t,u⟩ := p.hex j h _ _ _ (f.level _) (f.upper i)
    (f.upper (finRotate k i))
    (fun q => next_ne (by have := p.width; omega) i (f.inject g q.symm))
    (f.bend i) (f.join _)
  rw [f.advance_unique g i d r a,f.advance_unique g _ e s b]
  exact ⟨z,by omega,t,u⟩

def advance (g : Geometry G) (h : j < n) : Front p (j+1) where
  l := f.ahead
  r i := (f.corner g h i).choose
  live := h
  unique := f.unmerged g h
  lower := f.onto g h
  upper i := (f.corner g h i).choose_spec.1
  join i := (f.corner g h i).choose_spec.2.1
  bend i := (f.corner g h i).choose_spec.2.2

end Front

end Zigzag

end
end FourColor.Augment.Local.Port.Height
