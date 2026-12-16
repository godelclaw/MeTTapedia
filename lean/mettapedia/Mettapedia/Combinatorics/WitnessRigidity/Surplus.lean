import Mettapedia.Combinatorics.WitnessRigidity.BoxBranches

/-!
# Two compression bounds from the outside surplus

With s more outside leaves than block leaves, every full tree
has a cover by 2^(s−1) subcubes for each fiber. The same fiber's
indicator is a linear combination of at most 2^s−1 subcube
indicators over any commutative ring.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop}
  {a : Bool} {i j k l m n : ℕ} {K : Type*} [CommRing K]

structure Compact (D : Diagram) (K : Type*) [CommRing K] : Prop where
  half : (∃ b, D.Forced b) → D.Packed K (2^(D.n-D.c)) (2^(D.n-D.c))
  full : D.Full → D.Packed K (2^(D.n-D.c-1)) (2^(D.n-D.c)-1)

theorem Side.compact (t : Formula D) (h : D.Side a) (g : D.Compact K) :
    D.c ≤ D.n ∧ D.Packed K (2^(D.n-D.c)) (2^(D.n-D.c)) :=
  ⟨h.lower t,g.half ⟨_,h.neutral⟩⟩

theorem sum_covers (x : 0 < i) (y : 0 < j) : 2^(i-1)+2^(j-1) ≤ 2^(i+j-1) := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show i-1 ≤ i+j-2 by omega)
  have q := Nat.pow_le_pow_right (by decide : 0 < 2) (show j-1 ≤ i+j-2 by omega)
  rw [show i+j-1 = i+j-2+1 by omega,pow_succ]
  omega

theorem sum_signed (i j : ℕ) :
    (2^i-1)+(2^j-1)+(2^i-1)*(2^j-1) ≤ 2^(i+j)-1 := by
  obtain ⟨x,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos i).ne'
  obtain ⟨y,f⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos j).ne'
  rw [pow_add,e,f]
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  rw [show (x+1)*(y+1) = x+y+x*y+1 by ring,Nat.add_sub_cancel]

theorem Packed.combine_full (t : Formula D) (u : Formula E)
    (x : D.Packed K (2^(i-1)) (2^i-1)) (y : E.Packed K (2^(j-1)) (2^j-1))
    (p : 0 < i) (q : 0 < j) (a : Bool) :
    (node a D E).Packed K (2^(i+j-1)) (2^(i+j)-1) := by
  have k := sum_signed i j
  apply x.union y t u _ _ (sum_covers p q) k
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem half_signed (i j : ℕ) : (2^i-1)*2^j ≤ 2^(i+j)-1 := by
  rw [pow_add,Nat.sub_mul,one_mul]
  have := Nat.two_pow_pos j
  omega

theorem Compact.node_full (t : Formula D) (u : Formula E)
    (x : D.Compact K) (y : E.Compact K) (h : (node a D E).Full) :
    (node a D E).Packed K
      (2^((node a D E).n-(node a D E).c-1)) (2^((node a D E).n-(node a D E).c)-1) := by
  obtain ⟨i,j⟩ := (h.forced (!a)).neutral
  have l : D.Side a := ⟨h.active.left,i⟩
  have r : E.Side a := ⟨h.active.right,j⟩
  obtain ⟨ld,v⟩ := l.compact t x
  obtain ⟨re,w⟩ := r.compact u y
  have e : (node a D E).n-(node a D E).c = (D.n-D.c)+(E.n-E.c) := by
    change D.n+E.n-(D.c+E.c) = _
    omega
  rw [e]
  by_cases f : D.Forced a
  · have g := l.full f
    have := g.lower t
    by_cases b : E.Forced a
    · have k := r.full b
      have := k.lower u
      exact Packed.combine_full t u (x.full g) (y.full k) (by omega) (by omega) _
    apply ((x.full g).missing_right w u (Nat.two_pow_pos _) (Nat.two_pow_pos _) b).weaken
    · rw [← pow_add,show D.n-D.c-1+(E.n-E.c) = D.n-D.c+(E.n-E.c)-1 by omega]
    exact half_signed _ _
  have g := r.full ((h.forced a).absorber.resolve_left f)
  have := g.lower u
  apply (v.missing_left (y.full g) t (Nat.two_pow_pos _) (Nat.two_pow_pos _) f).weaken
  · rw [← pow_add,show D.n-D.c+(E.n-E.c-1) = D.n-D.c+(E.n-E.c)-1 by omega]
  rw [Nat.mul_comm,Nat.add_comm (D.n-D.c)]
  exact half_signed _ _

theorem Compact.node_half (t : Formula D) (u : Formula E)
    (x : D.Compact K) (y : E.Compact K) (h : (node a D E).Active) :
    (node a D E).Packed K
      (2^((node a D E).n-(node a D E).c)) (2^((node a D E).n-(node a D E).c)) := by
  let B := (node a D E).n-(node a D E).c
  have be : B = D.n+E.n-(D.c+E.c) := rfl
  change (node a D E).Packed K (2^B) (2^B)
  by_cases f : (node a D E).Full
  · exact (Compact.node_full t u x y f).weaken
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le B 1)) (Nat.sub_le _ _)
  have size (F : Diagram) (v : Formula F) (s : F.Active) (g : ∃ b, F.Forced b) :
      F.c ≤ F.n := by
    obtain ⟨b,e⟩ := g
    exact Side.lower (a := !b) ⟨s,by simpa⟩ v
  by_cases l : ∃ b, D.Forced b
  · have ld := size D t h.left l
    have p := x.half l
    by_cases r : ∃ b, E.Forced b
    · have re := size E u h.right r
      have q := y.half r
      have e : B = (D.n-D.c)+(E.n-E.c) := by omega
      rw [e,pow_add]
      by_cases da : D.Forced a
      · by_cases ea : E.Forced a
        · rcases Nat.eq_zero_or_pos D.c with d|d
          · rw [d,Nat.sub_zero]
            exact q.fix_left t u (Nat.two_pow_pos _) a
          rcases Nat.eq_zero_or_pos E.c with g|g
          · rw [g,Nat.sub_zero]
            exact p.fix_right t u (Nat.two_pow_pos _) a
          exfalso
          apply f
          have z : (node a D E).Side a := by
            obtain ⟨i,s⟩ := h.left_forced (u.positive.mpr g)
            obtain ⟨j,b⟩ := h.right_forced (t.positive.mpr d)
            exact ⟨h,(i,j),(neutral_iff (x := D.cut i) (y := E.cut j)).mpr ⟨s,b⟩⟩
          apply z.full
          obtain ⟨i,s⟩ := da
          obtain ⟨j,_⟩ := ea
          exact ⟨(i,j),(absorb_iff (x := D.cut i) (y := E.cut j)).mpr (.inl s)⟩
        exact p.missing_right q u (Nat.two_pow_pos _) (Nat.two_pow_pos _) ea
      exact p.missing_left q t (Nat.two_pow_pos _) (Nat.two_pow_pos _) da
    obtain ⟨ec,en⟩ := no_constant u h.right r
    have dc : D.c = 0 := by
      by_contra v
      exact r ⟨_,h.right_forced (t.positive.mpr (by omega))⟩
    have w := (exterior K t dc).missing_right (all_points K u) u
      (Nat.two_pow_pos _) (Nat.two_pow_pos _) (a := a) (fun g => r ⟨_,g⟩)
    rw [en,pow_zero,mul_one] at w
    rwa [show B = D.n-1 by omega]
  obtain ⟨dc,dn⟩ := no_constant t h.left l
  have ec : E.c = 0 := by
    by_contra v
    exact l ⟨_,h.left_forced (u.positive.mpr (by omega))⟩
  have w := (all_points K t).missing_left (exterior K u ec) t
    (Nat.two_pow_pos _) (Nat.two_pow_pos _) (a := a) (fun g => l ⟨_,g⟩)
  rw [dn,pow_zero,one_mul] at w
  rwa [show B = E.n-1 by omega]

theorem compact (K : Type*) [CommRing K] (t : Formula D) (h : D.Active) :
    D.Compact K := by
  induction t with
  | inner s =>
    have ne (b : Bool) : ¬ (inner s).Forced b := by
      rintro ⟨w,e⟩
      simp [inner] at e
    exact ⟨fun ⟨_,v⟩ => (ne _ v).elim,fun f => (ne _ (f.forced true)).elim⟩
  | outer s =>
    exact ⟨fun _ => all_points K (.outer s),fun _ => exterior K (.outer s) rfl⟩
  | node _ t u ih ik =>
    exact ⟨fun _ => Compact.node_half t u (ih h.left) (ik h.right) h,
      Compact.node_full t u (ih h.left) (ik h.right)⟩

theorem Full.surplus (h : D.Full) (t : Formula D) (K : Type*) [CommRing K] :
    D.Packed K (2^(D.n-D.c-1)) (2^(D.n-D.c)-1) :=
  (compact K t h.active).full h

theorem surplus (t : Formula D) (h : D.count univ = 2^D.c+1)
    (K : Type*) [CommRing K] (v : D.Out) :
    D.Small K (fun w => D.eval w = D.eval v) (2^(D.n-D.c-1)) (2^(D.n-D.c)-1) :=
  (((full_iff t).mp h).surplus t K (D.cut v)).congr fun _ => t.eval_iff.symm

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
