import MettapediaFourColor.LocalDoorEscape

/-!
# Every two-colour lock survives simultaneous swaps

If two boundary vertices have colour zero and the other two avoid 0 and
c, either the far end of the band or the two rails and the near end
connect the equal vertices by an alternating path in the pair {0,c}.
The argument works even for an involution that swaps two pairs at once.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {A B A' B' : Type} {D : Panel A} {E : Panel B} {w z : Field A B} {k : ℕ}
open Place

def Pair (c z : C) := z = 0 ∨ z = c

theorem pair_move {σ : Perm} (h : Function.Involutive σ) {a b : C}
    (i : Pair (σ 0) a) (m : b = a ∨ b = σ a) : Pair (σ 0) b := by
  rcases i with rfl|rfl <;> rcases m with rfl|rfl <;> simp [Pair,h 0]

theorem two {x u y c : C} (a : Pair c x) (b : Pair c u) (d : Pair c y)
    (e : u ≠ x) (f : u ≠ y) : x = y := by unfold Pair at *; grind

theorem four {x u v w y c : C} (a : Pair c x) (b : Pair c u) (d : Pair c v)
    (g : Pair c w) (i : Pair c y) (l : u ≠ x) (m : u ≠ v) (n : w ≠ v) (o : w ≠ y) :
    x = y :=
  (two a b d l m).trans (two d g i n o)

def Held (D : Panel A) :=
  ∀ (σ : Perm), Function.Involutive σ → ∀ ⦃a b x y a' b' p q⦄,
    a ≠ b → ¬ Pair (σ 0) a → ¬ Pair (σ 0) b →
    D 0 0 a b p → D x y a' b' q → Mix σ p q → Pair (σ 0) x → Pair (σ 0) y → x = y

private theorem other {a b c u : C} (ab : a ≠ b) (ac : ¬ Pair c a) (bc : ¬ Pair c b)
    (nz : c ≠ 0) (ua : u ≠ a) (ub : u ≠ b) : Pair c u := by
  unfold Pair C at *
  omega

theorem pole_held : Held Pole := by
  intro σ h a b x y a' b' p q ab ac bc d e m u v
  by_cases z : σ 0 = 0
  · simp [Pair,z] at u v
    exact u.trans v.symm
  have i := other ab ac bc z d.2.2.1 d.2.2.2
  exact two u (pair_move h i (m ())) v e.1 e.2.1

theorem band_held {V : Type} {G : SimpleGraph V} {s t : V} (walk : Even G s t) :
    Held (Band G s t) := by
  intro σ h a b x y a' b' p q ab ac bc d e m u v
  by_cases z : σ 0 = 0
  · simp [Pair,z] at u v
    exact u.trans v.symm
  have eq := even_end d walk
  obtain ⟨_,l,_,r,k,j,_,_,_,_⟩ := d
  obtain ⟨α,_,β,_,_,_,γ,δ,pairs,_⟩ := e
  have start := other ab ac bc z k j
  by_cases ss : p left = p right
  · have l' : Pair (σ 0) (p left) := other ab ac bc z l (ss.symm ▸ r)
    have r' : Pair (σ 0) (p right) := ss ▸ l'
    exact four u (pair_move h l' (m left)) (pair_move h start (m (peg s)))
      (pair_move h r' (m right)) v α (pairs s).1 (pairs s).2 β
  have last : Pair (σ 0) (p (peg t)) := eq ss ▸ start
  exact two u (pair_move h last (m (peg t))) v γ δ

def Involution (D : Panel A) (E : Panel B) (w z : Field A B) :=
  Valid D E w ∧ Valid D E z ∧ ∃ σ : Perm, Function.Involutive σ ∧ Changes σ w z

theorem Involution.paint (h : Involution D E w z) (d : Stable D) (e : Stable E) (σ : Perm) :
    Involution D E (w.paint σ) (z.paint σ) := by
  obtain ⟨a,b,τ,u,v⟩ := h
  refine ⟨a.paint d e σ,b.paint d e σ,conj σ τ,?_,v.paint σ⟩
  intro x
  simp only [conj,Equiv.trans_apply,Equiv.symm_apply_apply,u _,Equiv.apply_symm_apply]

theorem Involution.mirror (h : Involution D E w z) : Involution E D w.mirror z.mirror := by
  obtain ⟨a,b,σ,u,v⟩ := h
  exact ⟨a.mirror,b.mirror,σ,u,v.mirror⟩

end FourColor.Augment.Local.Port.Door
