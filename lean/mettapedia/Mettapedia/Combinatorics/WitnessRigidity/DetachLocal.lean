import Mettapedia.Combinatorics.WitnessRigidity.DetachModels

/-!
# Recognizing the two local models from the radial and vertical derivatives
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Detach
open scoped Classical Pointwise
open Module Cross Cross.Ternary SumFactor
variable {Y : Type*} [AddCommGroup Y] [Module F Y] {u v A D C : Y}

def poly (u v A D C : Y) (z : Letter) :=
  z.1 • u + z.2 • v + ((z.1^2) • A + (z.1*z.2) • D + (z.2^2) • C)

def blend (u v : Y) : Letter →+ Y where
  toFun z := z.1 • u + z.2 • v
  map_zero' := by simp
  map_add' x y := by simp [add_smul]; abel

def scale (C : Y) : F →+ Y where
  toFun t := t • C
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b C

theorem curved_coefficients (h : Local u v A D C) (n : C ≠ 0) :
    ∃ s : F, D = s • C ∧ A = (s^2-1) • C := by
  obtain ⟨rfl,rfl⟩ := h.curved n
  obtain ⟨_,p,q⟩ := h.1.curved n
  by_cases d : D = 0
  · have e := p (by simp [d])
    exact ⟨0,by simp [d],by simpa using congrArg Neg.neg e⟩
  have a : A = 0 := by simpa using q (by simpa using d)
  have f := h.1.2.1
  simp only [zero_add,zero_sub,a,neg_zero,sub_eq_zero] at f
  rcases f with t|t
  · exact ⟨1,by simpa,by simp [a]⟩
  · exact ⟨-1,by simpa using congrArg Neg.neg t,by simp [a]⟩

theorem curved (h : Local u v A D C) (n : C ≠ 0) :
    ∃ s, poly u v A D C = scale C ∘ arc s := by
  obtain ⟨s,e,f⟩ := curved_coefficients h n
  obtain ⟨p,q⟩ := h.curved n
  refine ⟨s,?_⟩
  funext z
  have t : z.1^2 * (s^2-1) + z.1*z.2*s + z.2^2 = arc s z :=
    (by decide : ∀ t : F, ∀ w : Letter, w.1^2*(t^2-1)+w.1*w.2*t+w.2^2 = arc t w) s z
  simp only [poly,p,q,f,e,smul_zero,zero_add,smul_smul,← add_smul,t,
    Function.comp_apply,scale,AddMonoidHom.coe_mk,ZeroHom.coe_mk]

theorem flat (h : Local u v A D 0) (n : v ≠ 0) :
    ∃ s, s ≠ 0 ∧ poly u v A D 0 = blend u v ∘ fan s := by
  obtain ⟨s,b,e,f⟩ : ∃ s : F, s ≠ 0 ∧ A = s • u ∧ D = s • v := by
    rcases h.flat n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨1,one_ne_zero,by simp,by simp⟩
    · exact ⟨-1,by decide,by simp,by simp⟩
  refine ⟨s,b,?_⟩
  funext z
  change _ = ((1 + s*z.1)*z.1) • u + ((1 + s*z.1)*z.2) • v
  simp only [poly,e,f,smul_zero,add_zero,smul_smul,add_mul,one_mul,add_smul,sq]
  rw [mul_comm (z.1*z.1) s,mul_comm (z.1*z.2) s,← mul_assoc,← mul_assoc]
  abel

omit [Module F Y] in
theorem recode {G : Type*} [AddCommGroup G] {p : Letter → G} {n : ℕ}
    (f : G →+ Y) (h : covered (pos p) (neg p) ∧ (pos p).ncard = n)
    (s : Disjoint (pos (f ∘ p)) (neg (f ∘ p))) :
    covered (pos (f ∘ p)) (neg (f ∘ p)) ∧ (pos (f ∘ p)).ncard = n := by
  simp only [pos,neg,Set.image_comp] at s ⊢
  obtain ⟨t,e⟩ := preserve h.1 f s
  exact ⟨t,e.trans h.2⟩

theorem local_count (h : Local u v A D C) (k : C = 0 → v ≠ 0)
    (s : Disjoint (pos (poly u v A D C)) (neg (poly u v A D C))) :
    covered (pos (poly u v A D C)) (neg (poly u v A D C)) ∧
      (pos (poly u v A D C)).ncard = if C = 0 then 4 else 2 := by
  by_cases n : C = 0
  · subst C
    obtain ⟨t,b,e⟩ := flat h (k rfl)
    rw [e] at s ⊢
    rw [ite_eq_left rfl]
    exact recode _ (fan_count t b) s
  obtain ⟨t,e⟩ := curved h n
  rw [e] at s ⊢
  rw [ite_eq_right n]
  exact recode _ (arc_count t) s

end Mettapedia.Combinatorics.WitnessRigidity.Detach
