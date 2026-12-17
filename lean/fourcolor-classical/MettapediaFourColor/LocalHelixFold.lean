import MettapediaFourColor.LocalHelixTape

/-! # Folding a triangular helix

On rail a the vertex at height i receives the colour at 2i with
the names rotated a times. Across the staircase away from the caps,
the two positions differ by one. At the final cap it is essential
to reduce the pin and its neighbour by the same number of periods. -/
namespace FourColor.Augment.Local.Helix
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {n d l r s : ℕ}

variable {v : ℕ → Colour}

theorem spin_free (x : Colour) (h : x ≠ 3) : x ≠ spin x :=
  (show ∀ x : Colour, x ≠ 3 → x ≠ spin x by decide +kernel) x h

theorem Tape.pin (t : Tape l r v) (p : 0 < l) (i : ℕ) (e : i % l = r) :
    v i ≠ 3 ∧ ∀ j, j ≤ l → j%2 = 1 → v (i+j) ≠ v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases b : i < l
    · rw [Nat.mod_eq_of_lt b] at e
      subst i
      refine ⟨t.final,fun j h a => ?_⟩
      rcases h.eq_or_lt with g|g
      · rw [g,t.twist]
        exact (spin_free _ t.final).symm
      exact t.south j g a
    have q : i-l+l = i := by omega
    have x : (i-l)%l = r := by rw [← Nat.add_mod_right _ l,q,e]
    obtain ⟨z,k⟩ := ih (i-l) (by omega) x
    have shift : v i = spin (v (i-l)) := by
      simpa only [q] using t.twist (i-l)
    rw [shift]
    refine ⟨spin_inj.ne z, fun j h a => ?_⟩
    rw [show i+j=i-l+j+l by omega,t.twist]
    exact spin_inj.ne (k j h a)

def Contact (n d i j : ℕ) : Prop :=
  (j = 0 ∧ i ≤ d) ∨ (i = n ∧ n ≤ j+d) ∨ i = j+d ∨ i = j+d+1

structure Fit (n d : ℕ) (f : ℕ → Colour) : Prop where
  line : ∀ i, i < n → f i ≠ f (i+1)
  cross : ∀ i j, i ≤ n → j ≤ n → Contact n d i j → f i ≠ spin (f j)

theorem Tape.fold (t : Tape (2 * d + 1) (2 * n % (2 * d + 1)) v) :
    Fit n d (fun i => v (2*i)) := by
  constructor
  · intro i _
    rw [show 2*(i+1)=2*i+2 by omega]
    exact (t.short _).2
  intro i j _ h a
  rw [← t.twist]
  rcases a with ⟨rfl,z⟩|⟨rfl,z⟩|e|e
  · rw [t.twist,Nat.mul_zero,t.first]
    exact t.north _ (by omega) (by omega)
  · rw [show 2*j+(2*d+1)=2*i+(2*j+(2*d+1)-2*i) by omega]
    exact ((t.pin (by omega) (2*i) rfl).2 _ (by omega) (by omega)).symm
  · rw [show 2*j+(2*d+1)=2*i+1 by omega]
    exact (t.short _).1
  rw [show 2*i=2*j+(2*d+1)+1 by omega]
  exact (t.short _).1.symm

theorem fit (n : ℕ) (hd : 2 ≤ d) : ∃ f, Fit n d f := by
  obtain ⟨_,t⟩ := tape (l := 2*d+1) (r := 2*n%(2*d+1)) (by omega) (by omega)
    (Nat.mod_lt _ (by omega))
  exact ⟨_,t.fold⟩

end FourColor.Augment.Local.Helix
