import MettapediaFourColor.LocalPortHats
import MettapediaFourColor.EvenWheelJointRepair

/-!
# Colouring a wheel after releasing a single hat

One petal i sees only its free vertex and a hat r shared with i - 1.
If all free vertices have colour a, all hats had colour b and r has
just switched to b + t, give the hub colour a and petal i colour b.
Colour the rest backwards, starting with a+t at i - 1 and alternating
with b + t. The two edges that close the path meet the special colour
b, so this construction has no parity condition.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor PhysicalKempeBoundary
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {n : ℕ}
  {sites : Fin (n + 2) → Set W} {hats : Set W} {free : Fin (n + 2) → W}
  {i : Fin (n + 2)} {r : W} {a b t : Ink}

def Fill (sites : Fin (n + 2) → Set W) (p : W → Ink) (c : Ink) (x : Fin (n + 2) → Ink) :=
  ∀ j, x j ≠ c ∧ x j ≠ x (j+1) ∧ ∀ v ∈ sites j, x j ≠ p v

theorem install_all {x : Fin (n + 2) → Ink} (ok : Vertex.Proper H p) (done : Fill sites p a x) :
    ∃ C : (EvenWheelJointRepair.target H sites).Coloring Color,
      (∀ v, palette (C (.inl v)) = p v) ∧ palette (C (.inr none)) = a ∧
      ∀ j, palette (C (.inr (some j))) = x j := by
  let c : EvenWheelJointRepair.Vertex W n → Ink
    | .inl v => p v
    | .inr none => a
    | .inr (some j) => x j
  have proper : Vertex.Proper (EvenWheelJointRepair.target H sites) c := by
    rintro (v|(_|j)) (w|(_|k)) e
    · exact ok e
    · exact False.elim e
    · exact ((done k).2.2 v e).symm
    · exact False.elim e
    · exact False.elim e
    · exact (done k).1.symm
    · exact (done j).2.2 w e
    · exact (done j).1
    change x j ≠ x k
    rcases cycleGraph_adj.mp e with h|h
    · have h' : j = k+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      rw [h']
      exact (done k).2.1.symm
    have h' : k = j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    rw [h']
    exact (done j).2.1
  refine ⟨SimpleGraph.Coloring.mk (palette.symm ∘ c)
    (fun e => palette.symm.injective.ne (proper e)),fun _ => palette.apply_symm_apply _,?_⟩
  exact ⟨palette.apply_symm_apply _,fun _ => palette.apply_symm_apply _⟩

theorem install {x : Fin (n + 2) → Ink} (ok : Vertex.Proper H p) (done : Fill sites p a x) :
    ∃ C : (EvenWheelJointRepair.target H sites).Coloring Color,
      (∀ v, palette (C (.inl v)) = p v) ∧ palette (C (.inr none)) = a := by
  obtain ⟨C,h,k,_⟩ := install_all ok done
  exact ⟨C,h,k⟩

theorem varied (same : ∀ v ∈ hats, p v = b) (other : ∀ j, p (free j) ≠ b)
    (port : ∀ j v, v ∈ sites j → v ∈ hats ∨ v = free j)
    (change : ¬∀ j, p (free j) = p (free 0)) : ∃ x, Fill sites p b x := by
  let f (j) := palette.symm (p (free j))
  obtain ⟨C,h⟩ := CycleBoundaryRepair.nonconstant (palette.symm b) f
    (fun j e => other j (palette.symm.injective e))
    (fun h => change (fun j => palette.symm.injective (h j)))
  refine ⟨fun j => palette (C j),fun j => ?_⟩
  have ne : palette (C j) ≠ b := fun e => (h j).1 (palette.eq_symm_apply.mpr e)
  refine ⟨ne,palette.injective.ne (C.valid (cycleGraph_adj.mpr (.inr (by abel)))),?_⟩
  intro v hv
  rcases port j v hv with m|rfl
  · rw [same _ m]
    exact ne
  exact fun e => (h j).2 (palette.eq_symm_apply.mpr e)

def stripe (a b t : Ink) (k : ℕ) :=
  if k = 0 then b else if k % 2 = 1 then a+t else b + t

theorem stripe_ok (diff : a ≠ b) (nz : t ≠ 0) (sep : a + b ≠ t) (k : ℕ) :
    stripe a b t k ≠ a ∧ stripe a b t k ≠ stripe a b t (k+1) ∧
    (0 < k → stripe a b t k ≠ b) ∧ (k ≤ 1 → stripe a b t k ≠ b + t) := by
  have aux : ∀ a b t : Ink, a ≠ b → t ≠ 0 → a + b ≠ t →
      a+t ≠ a ∧ b + t ≠ a ∧ a+t ≠ b ∧ b + t ≠ b ∧ a+t ≠ b + t := by decide +kernel
  obtain ⟨a₁,a₂,b₁,b₂,c⟩ := aux a b t diff nz sep
  by_cases z : k = 0
  · subst k
    exact ⟨diff.symm,b₁.symm,by omega,fun _ => b₂.symm⟩
  by_cases e : k%2 = 1
  · have u : (k + 1)%2 ≠ 1 := by omega
    simp only [stripe,ite_eq_right z,ite_eq_left e,ite_eq_right u,Nat.succ_ne_zero,ite_false]
    exact ⟨a₁,c,fun _ => b₁,fun _ => c⟩
  have u : (k+1)%2 = 1 := by omega
  simp only [stripe,ite_eq_right z,ite_eq_right e,ite_eq_left u,Nat.succ_ne_zero,ite_false]
  exact ⟨a₂,c.symm,fun _ => b₂,by omega⟩

theorem released (diff : a ≠ b) (nz : t ≠ 0) (sep : a + b ≠ t)
    (first : ∀ v ∈ sites i, q v = a ∨ q v = b + t)
    (others : ∀ j v, v ∈ sites j → q v = a ∨ q v = b ∨ (q v = b + t ∧ (j = i - 1 ∨ j = i))) :
    ∃ x, Fill sites q a x := by
  let x (j) := stripe a b t (i-j).val
  have laws (j) := stripe_ok diff nz sep (i-j).val
  have new (j) (e : j ≠ i) : x j ≠ b :=
    (laws j).2.2.1 (Fin.pos_of_ne_zero (mt sub_eq_zero.mp e.symm))
  have start : x i = b := by rw [show x i = stripe a b t (i-i).val from rfl,sub_self]; rfl
  refine ⟨x,fun j => ⟨(laws j).1,?_,?_⟩⟩
  · by_cases eq : j = i
    · subst j
      rw [start]
      exact (new _ (by simp)).symm
    have p : 0 < (i-j).val := Fin.pos_of_ne_zero (mt sub_eq_zero.mp (Ne.symm eq))
    have plus : i-j = i-(j+1)+1 := by abel
    have v : (i-j).val = (i-(j+1)).val+1 := by
      have h := congrArg Fin.val plus
      rw [Fin.val_add_one] at h
      split at h <;> omega
    dsimp only [x]
    rw [v]
    exact (laws (j+1)).2.1.symm
  intro v hv
  by_cases eq : j = i
  · subst j
    rw [start]
    rcases first v hv with h|h
    · exact h.symm ▸ diff.symm
    rw [h]
    exact (stripe_ok diff nz sep 0).2.2.2 (by decide)
  rcases others j v hv with h|h|⟨h,rfl|h'⟩
  · rw [h]
    exact (laws j).1
  · rw [h]
    exact new _ eq
  · rw [h]
    apply (laws _).2.2.2
    rw [show i - (i - 1) = 1 by abel]
    simp
  exact (eq h').elim

end
end FourColor.Augment.Local.Port.Wheel
