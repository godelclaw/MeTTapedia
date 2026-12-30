import MettapediaFourColor.LocalPortTriadArm

/-!
# One shared choice at both ends of a pair of stars
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
namespace Gram
variable {W : Type} {G : SimpleGraph W} {x y u v l : W} {z : Fin 5 → W}
  {p : W → Ink} {P Q : Fin 5 → W → Ink} {t : Fin 5}
variable {a b : W → Trit} {r : Fin 5 → W}

theorem Arm.reverse (h : Arm G x y a) : Arm G x y (fun i => -a i) where
  zero := by simp [h.zero]
  nz _ e f := neg_ne_zero.mpr (h.nz e f)
  path _ _ e f g h₁ h₂ := by rw [← neg_add,h.path e f g h₁ h₂,neg_zero]
  tips _ _ e f g k ne := by rw [← neg_add,h.tips e f g k ne,neg_zero]

structure Bridge (G : SimpleGraph W) (x y : W) (a b : W → Trit) : Prop where
  edge : G.Adj x y
  first : Arm G x y a
  second : Arm G y x b
  compatible : ∀ ⦃i⦄, G.Adj x i → G.Adj y i → a i + b i = 0

theorem Bridge.symm (h : Bridge G x y a b) : Bridge G y x b a where
  edge := h.edge.symm
  first := h.second
  second := h.first
  compatible _ e f := (add_comm _ _).trans (h.compatible f e)

theorem bridge (d : Blink.Disk G x z) (m : Blink.Disk G y r) (e : G.Adj x y) :
    ∃ a b, Bridge G x y a b := by
  obtain ⟨a,t⟩ := arm d e
  obtain ⟨b,h⟩ := arm m e.symm
  obtain ⟨i,rfl⟩ := d.full _ e
  let k := z (i+1)
  have ex : G.Adj x k := d.center _
  have ey : G.Adj (z i) k := d.rim _
  have signs : ∃ c, Arm G (z i) x c ∧ a k + c k = 0 := by
    rcases (show ∀ u v : Trit, u ≠ 0 → v ≠ 0 → u + v = 0 ∨ u + -v = 0 by decide +kernel)
      _ _ (t.nz ex ey.ne.symm) (h.nz ey ex.ne.symm) with s|s
    · exact ⟨b,h,s⟩
    · exact ⟨_,h.reverse,s⟩
  obtain ⟨c,f,g⟩ := signs
  refine ⟨a,c,e,t,f,?_⟩
  intro j u v
  by_cases eq : j = k
  · exact eq.symm ▸ g
  have p := eq_neg_of_add_eq_zero_left (t.tips u v ex ey eq)
  have q := eq_neg_of_add_eq_zero_left (f.tips v u ey ex eq)
  rw [p,q,← neg_add,g,neg_zero]

def link (x : W) (a : W → Trit) (i j : W) :=
  if i = x then a j else if j = x then a i else 0

def joint (x y : W) (a b : W → Trit) (i j : W) := link x a i j + link y b i j

theorem link_sym (x : W) (a : W → Trit) (i j : W) : link x a i j = link x a j i := by
  by_cases m : i = x
  · subst i
    by_cases h : j = x
    · subst j; rfl
    simp [link,h]
  simp [link,m]

theorem joint_sym (x y : W) (a b : W → Trit) (i j : W) :
    joint x y a b i j = joint x y a b j i := by
  rw [joint,joint,link_sym x,link_sym y]

theorem joint_rev (x y : W) (a b : W → Trit) : joint x y a b = joint y x b a := by
  funext i j
  exact add_comm _ _

end Gram

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
