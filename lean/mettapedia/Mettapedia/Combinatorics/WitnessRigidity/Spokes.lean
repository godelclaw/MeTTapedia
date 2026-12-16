import Mettapedia.Combinatorics.WitnessRigidity.ProbeUnions

/-!
# Certificates from one point and its neighbors

For a subcube, a set of failures is useful when every box
containing two of them must also contain the chosen success.
A partition of the complement with at most as many pieces then
uses exactly one failure per piece.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}
variable {I J : Type} [Fintype I] [Fintype J] {x : D.Out} {y : I → D.Out}

structure Spokes (D : Diagram) (x : D.Out) (y : I → D.Out) : Prop where
  outside : ∀ i, y i ≠ x
  median : ∀ i j, i ≠ j → D.median (y i) (y j) x = x

omit [Fintype I] in
theorem Spokes.separate (h : D.Spokes x y) (e : D.Basic Q) (g : ¬Q x)
    {i j : I} (s : Q (y i)) (t : Q (y j)) : i = j := by
  by_contra v
  obtain ⟨_,r⟩ := e
  have b := r.convex _ _ s t x
  rw [h.median i j v] at b
  exact g b

def radial (D : Diagram) (x : D.Out) (y : I → D.Out) : Probe D where
  I := Option I
  sample := fun i => i.elim x y
  label := fun i => i.elim 0 (fun _ => -1)

theorem radial_score (x : D.Out) (y : I → D.Out) (Q : D.Out → Prop) (u : ℤ → K) (j : ℤ) :
    (D.radial x y).score Q u j =
      flag K (Q x) * u j + ∑ i, flag K (Q (y i)) * u (j-1) := by
  change (∑ i : Option I, flag K (Q (i.elim x y)) *
    u (j + i.elim 0 (fun _ => -1))) = _
  rw [Fintype.sum_option]
  simp [sub_eq_add_neg]

theorem Spokes.term (h : D.Spokes x y) (e : D.Basic Q) (g : ¬Q x)
    (w : ∃ i, Q (y i)) (u : ℤ → K) (j : ℤ) :
    (D.radial x y).score Q u j = u (j-1) := by
  obtain ⟨i,r⟩ := w
  rw [radial_score,sum_eq_single i]
  · simp [flag,g,r]
  · intro l _ ne
    have q : ¬Q (y l) := fun z => ne (h.separate e g z r)
    simp [flag,q]
  simp

theorem assign_spokes (h : D.Spokes x y) (b : P x) (no : ∀ i, ¬P (y i))
    {S : J → D.Out → Prop} (d : Fintype.card J ≤ Fintype.card I)
    (e : ∀ j, D.Basic (S j))
    (v : ∀ w, flag ℕ (¬P w) = ∑ j, flag ℕ (S j w)) :
    ∀ j, ¬ S j x ∧ ∃ i, S j (y i) := by
  classical
  have g (j) : ¬ S j x := by
    intro l
    have r := single_le_sum (f := fun a => flag ℕ (S a x))
      (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [← v] at r
    simp [flag,l,b] at r
  have hits (i) : ∃ j, S j (y i) := by
    by_contra! r
    have a := v (y i)
    simp [flag,no i,r] at a
  choose f hf using hits
  have inj : Function.Injective f := by
    intro i j r
    have p := hf i
    rw [r] at p
    exact h.separate (e _) (g _) p (hf j)
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective f inj) d⟩
  intro j
  obtain ⟨i,rfl⟩ := bij.2 j
  exact ⟨g _,i,hf i⟩

theorem Spokes.partition (h : D.Spokes x y) (b : P x) (no : ∀ i, ¬P (y i))
    (e : D.Tiles (fun w => ¬P w) (Fintype.card I)) :
    (D.radial x y).Single K m (fun w => ¬P w) (-1) := by
  obtain ⟨J,f,S,d,e,v⟩ := e
  refine ⟨J,f,S,e,v,fun j => ⟨-1,rfl,fun u _ k => ?_⟩⟩
  obtain ⟨g,r⟩ := assign_spokes h b no d e v j
  exact h.term (e j) g r u k

theorem radial_hit (b : P x) (no : ∀ i, ¬P (y i)) :
    (D.radial x y).Translates K m P 0 := by
  intro u _ j
  simp [radial_score,flag,b,no]

theorem radial_miss (b : P x) (no : ∀ i, ¬P (y i)) (c : Fintype.card I = m)
    (u : ℤ → K) (j : ℤ) :
    (D.radial x y).score (fun w => ¬P w) u j = (m:K) * u (j-1) := by
  simp [radial_score,flag,b,no,nsmul_eq_mul,c]

theorem radial_free (x : D.Out) (y : I → D.Out) (c : Fintype.card I = m) :
    (D.radial x y).Translates K m (fun _ => True) 1 := by
  intro u e j
  simpa [radial_score,flag,nsmul_eq_mul,c] using (e j).symm

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem Spokes.valid (h : D.Spokes x y) (c : Fintype.card I = m) :
    (D.radial x y).Valid K m := by
  intro S g u e
  refine ⟨Probe.score_step _ _ e.step,fun k => ?_⟩
  by_cases b : S x
  · rw [radial_score,show flag K (S x) = 1 by simp [flag,b],one_mul]
    rcases le_total 0 (u (k-1)) with t|t
    · have a : ∑ i, flag K (S (y i)) * u (k-1) ≤ ∑ _ : I, u (k-1) :=
        sum_le_sum fun _ _ => mul_le_of_le_one_left t (flag_le _ _).2
      rw [sum_const,card_univ,nsmul_eq_mul,c] at a
      exact (add_le_add_right a _).trans ((e.step k).ge.trans (e.bound _))
    exact (add_le_of_nonpos_right (sum_nonpos fun _ _ =>
      mul_nonpos_of_nonneg_of_nonpos (flag_le _ _).1 t)).trans (e.bound _)
  by_cases r : ∃ i, S (y i)
  · rw [h.term g b r]
    exact e.bound _
  simp [radial_score,flag,b,not_exists.mp r]

theorem Spokes.group (h : D.Spokes x y) (c : Fintype.card I = m)
    (t : Formula D) (a : D.Basic P) (b : P x) (no : ∀ i, ¬P (y i))
    (d : D.Tiles (fun w => ¬P w) m) : (D.radial x y).Group K m P where
  base := {
    tree := t
    valid := h.valid c
    free := by simpa using radial_free (K := K) x y c
    miss := fun u _ j => by simpa using radial_miss b no c u j }
  hit := (radial_hit b no).single a
  failure := h.partition b no (c.symm ▸ d)

omit [Fintype I] [Fintype J] in
theorem Spokes.join {z : E.Out} {u : J → E.Out} (h : D.Spokes x y) (k : E.Spokes z u)
    (t : Formula D) (v : Formula E) (a : Bool) :
    (node a D E).Spokes (x,z) (Sum.elim (fun i => (y i,z)) (fun j => (x,u j))) := by
  constructor
  · rintro (i|i) e
    · exact h.outside i (congrArg Prod.fst e)
    exact k.outside i (congrArg Prod.snd e)
  have l (D : Diagram) (r : Formula D) (i j : D.Out) :
      D.median i j j = j := Cross.right r id i i j j
  have r (D : Diagram) (s : Formula D) (i j : D.Out) :
      D.median i j i = i := Cross.left s id i i j j
  rintro (i|i) (j|j) e
  · exact Prod.ext (h.median i j (fun g => e (g ▸ rfl))) (E.median_same _ _)
  · exact Prod.ext (l _ t (y i) x) (r _ v z (u j))
  · exact Prod.ext (r _ t x (y j)) (l _ v (u i) z)
  exact Prod.ext (D.median_same _ _) (k.median i j (fun g => e (g ▸ rfl)))

theorem neighbors (t : Formula D) (x : D.Out) :
    ∃ (I : Type) (_ : Fintype I) (y : I → D.Out), Fintype.card I = D.n ∧ D.Spokes x y := by
  induction t with
  | inner =>
    exact ⟨Empty,inferInstance,fun _ => x,by simp [inner],⟨fun i => (nomatch i),
      fun i => (nomatch i)⟩⟩
  | outer b =>
    change Bool at x
    refine ⟨Unit,inferInstance,fun _ => !x,?_,⟨fun _ => ?_,fun _ _ h => ?_⟩⟩
    · simp [outer]
    · exact (Bool.not_eq_self x).mp
    exact (h rfl).elim
  | @node a D E t v ih ik =>
    obtain ⟨x,z⟩ := x
    obtain ⟨I,w,y,c,h⟩ := ih x
    obtain ⟨J,g,u,d,k⟩ := ik z
    let f : I ⊕ J → D.Out × E.Out := Sum.elim (fun i => (y i,z)) (fun j => (x,u j))
    refine ⟨I ⊕ J,inferInstance,f,?_,h.join k t v a⟩
    rw [Fintype.card_sum,c,d]; rfl

theorem point_group (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t : Formula D) (x : D.Out) :
    ∃ p : Probe D, p.Group K D.n (fun w => w = x) := by
  obtain ⟨I,z,y,c,h⟩ := neighbors t x
  exact ⟨_,h.group c t ⟨0,.point x⟩ rfl h.outside (puncture t x)⟩

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
