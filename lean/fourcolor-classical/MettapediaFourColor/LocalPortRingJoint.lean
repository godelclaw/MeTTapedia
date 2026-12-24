import MettapediaFourColor.LocalPortRingWire

/-!
# What two anchored endpoints can forbid jointly

At a change of anchor at least one of the two initial choices
comes free. A nonconstant path can therefore forbid at most
one pair of legal terminal colours. A constant path alternates.
-/
namespace FourColor.Augment.Local.Port.Ring.Wire
open Mettapedia.GraphTheory.FourColor
variable {a : ℕ → Ink} {n i : ℕ} {s t u v : Ink}

def Flat (a : ℕ → Ink) (n : ℕ) := ∀ i ≤ n, a i = a 0

theorem third : ∀ b x y : Ink, b ≠ 0 → Legal b x → Legal b y → x ≠ y →
    x + y = b := by
  decide +kernel

theorem persist : ∀ b c p q : Ink, b ≠ 0 → c ≠ 0 →
    Legal b p → Legal b q → p ≠ q → step c p ≠ 0 → step c q ≠ 0 →
    c = b ∧ step c p ≠ step c q := by
  intro b c p q hb hc hp hq ne np nq
  have off : ∀ r : Ink, step c r ≠ 0 → r ≠ c := by
    rintro r ok rfl
    simp [step,hc] at ok
  have a := third b p q hb hp hq ne
  have k := third c p q hc ⟨hp.1,off p np⟩ ⟨hq.1,off q nq⟩ ne
  exact ⟨k.symm.trans a,by simp [step,hp.1,hq.1,ne]⟩

theorem rigid (nz : ∀ i ≤ n, a i ≠ 0) (l : Legal (a 0) s) (r : Legal (a 0) u)
    (diff : s ≠ u) (p : send a s n ≠ 0) (q : send a u n ≠ 0) :
    Flat a n ∧ send a s n ≠ send a u n := by
  induction n with
  | zero => exact ⟨fun i hi => by rw [Nat.eq_zero_of_le_zero hi],diff⟩
  | succ k ih =>
    have short : ∀ i ≤ k, a i ≠ 0 := fun i hi => nz i (by omega)
    rw [send] at p q
    have ns : send a s k ≠ 0 := by intro h; exact p (by simp [step,h])
    have nu : send a u k ≠ 0 := by intro h; exact q (by simp [step,h])
    obtain ⟨same,ne⟩ := ih short ns nu
    obtain ⟨last,h⟩ := persist _ _ _ _ (short k le_rfl) (nz _ le_rfl)
      ((valid short l).resolve_left ns) ((valid short r).resolve_left nu) ne p q
    refine ⟨fun i hi => ?_,h⟩
    by_cases small : i ≤ k
    · exact same i small
    rw [show i = k+1 by omega,last,same k le_rfl]

theorem forced (nz : ∀ i ≤ n, a i ≠ 0) (l : Legal (a 0) s) (r : Legal (a n) t)
    (fail : ¬Joins a n s t) : send a s n ≠ 0 ∧ send a s n ≠ t := by
  rw [exact_end nz l] at fail
  exact ⟨fun h => fail ⟨r,.inl h⟩,fun h => fail ⟨r,.inr h⟩⟩

theorem two_left : ∀ b x y z : Ink, b ≠ 0 → Legal b x → Legal b y → Legal b z →
    x ≠ z → x ≠ y → y = z := by
  intro b x y z hb h k l nx ny
  exact add_left_cancel ((third b x y hb h k ny).trans (third b x z hb h l nx).symm)

/-- Two excluded pairs on the same varying path have both coordinates equal. -/
theorem one_ban (nz : ∀ i ≤ n, a i ≠ 0) (change : ¬ Flat a n)
    (xs : Legal (a 0) s) (yt : Legal (a n) t) (xu : Legal (a 0) u) (yv : Legal (a n) v)
    (h : ¬Joins a n s t) (k : ¬Joins a n u v) : s = u ∧ t = v := by
  obtain ⟨ns,nt⟩ := forced nz xs yt h
  obtain ⟨nu,nv⟩ := forced nz xu yv k
  have eq : s = u := by
    by_contra ne
    exact change (rigid nz xs xu ne ns nu).1
  subst u
  exact ⟨rfl,two_left _ _ _ _ (nz n le_rfl) ((valid nz xs).resolve_left ns) yt yv nv nt⟩

theorem alternating : ∀ b x : Ink, b ≠ 0 → Legal b x →
    step b x ≠ 0 ∧ step b x ≠ x ∧ step b (step b x) = x := by
  decide +kernel

theorem constant (nz : a 0 ≠ 0) (l : Legal (a 0) s) (flat : Flat a n) :
    send a s n = if n % 2 = 0 then s else step (a 0) s := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [send,ih (fun _ m => flat _ (by omega)),flat _ le_rfl]
    by_cases even : k % 2 = 0
    · rw [ite_eq_left even,ite_eq_right (show (k+1)%2 ≠ 0 by omega)]
    rw [ite_eq_right even,ite_eq_left (show (k+1)%2 = 0 by omega)]
    exact (alternating _ _ nz l).2.2

def Closes (a : ℕ → Ink) (n : ℕ) :=
  ∃ q, Open a n q ∧ q n ≠ q 0

theorem close_from (nz : ∀ i ≤ n, a i ≠ 0) (l : Legal (a 0) s)
    (free : send a s n = 0) : Closes a n := by
  obtain ⟨x,ok,ne⟩ := other_end (a n) s
  obtain ⟨p,h,rfl,rfl⟩ := (exact_end nz l (t := x)).mpr ⟨ok,.inl free⟩
  exact ⟨p,h,ne⟩

/-- The path has n edges and n+1 vertices. Add the closing edge. -/
theorem cycle_iff (nz : ∀ i ≤ n, a i ≠ 0) :
    Closes a n ↔ ¬Flat a n ∨ (n+1) % 2 = 0 := by
  have hi := nz 0 (Nat.zero_le _)
  constructor
  · rintro ⟨p,h,ne⟩
    by_contra no
    have eq : Flat a n := Classical.byContradiction fun k => no (.inl k)
    have even : n % 2 = 0 := by
      have := mt Or.inr no
      omega
    have l := h.1 0 (Nat.zero_le _)
    have ends := (exact_end nz l (t := p n)).mp ⟨p,h,rfl,rfl⟩
    rw [Accepts,constant hi l eq,ite_eq_left even] at ends
    exact ne (ends.2.resolve_left l.1).symm
  obtain ⟨x,l,_⟩ := other_end (a 0) 0
  obtain ⟨y,r,diff⟩ := other_end (a 0) x
  intro good
  by_cases p : send a x n = 0
  · exact close_from nz l p
  by_cases q : send a y n = 0
  · exact close_from nz r q
  have flat := (rigid nz l r diff.symm p q).1
  have odd := good.resolve_left (fun f => f flat)
  have legal := (valid nz l).resolve_left p
  obtain ⟨w,h,hx,he⟩ := (exact_end nz l).mpr ⟨legal,.inr rfl⟩
  refine ⟨w,h,?_⟩
  rw [he,hx,constant hi l flat,ite_eq_right (show n%2 ≠ 0 by omega)]
  exact (alternating _ _ hi l).2.1

end FourColor.Augment.Local.Port.Ring.Wire
