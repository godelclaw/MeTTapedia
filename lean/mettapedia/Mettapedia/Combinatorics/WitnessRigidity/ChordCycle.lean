import Mettapedia.Combinatorics.WitnessRigidity.ChordScalar

/-!
# Three matchings on a ternary line cannot carry a single quadratic exception
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y]

/-- Nonzero labels are paired at equal positions. At most two positions
are available. A repeated position can be distinguished from the
direction of the line by a linear functional. -/
structure Frame (C : Y) (x a : I → Y) : Prop where
  two : ∀ i j k, x i = x j ∨ x i = x k ∨ x j = x k
  find : ∀ i, a i ≠ 0 → ∃ j, j ≠ i ∧ x i = x j
  same : ∀ i j, x i = x j → a i = a j
  unique : ∀ ⦃i j k⦄, j ≠ i → k ≠ i → x i = x j → x i = x k → j = k
  separate : ∀ ⦃i j k⦄, j ≠ i → x i = x j → x i ≠ x k → a i + a i ≠ C

variable {C : Y} {x y z a b c : I → Y} {i j k : I}

omit [Module F Y] in
theorem Frame.swap (p : Frame C x a) (r : Frame C z c)
    (sum : ∀ l, x l + y l + z l = 0)
    (n : j ≠ i) (e : x i = x j) (d : y i ≠ y j)
    (m : k ≠ j) (f : y j = y k) : z i = z k := by
  have g : z i ≠ z j := by
    intro w
    have h := sum i
    rw [e,w] at h
    exact d (add_left_cancel (add_right_cancel (h.trans (sum j).symm)))
  rcases r.two i j k with u|u|u
  · exact (g u).elim
  · exact u
  have h := sum j
  rw [f,u] at h
  have v := add_right_cancel (add_right_cancel (h.trans (sum k).symm))
  exact (d (by rw [p.unique n.symm m e.symm v,← f])).elim

theorem Frame.three (p : Frame C x a) (q : Frame C y b) (r : Frame C z c)
    (sum : ∀ l, x l + y l + z l = 0)
    (n : j ≠ i) (m : k ≠ j) (v : k ≠ i)
    (e : x i = x j) (f : y j = y k) (g : z i = z k) (l : I) :
    l = i ∨ l = j ∨ l = k := by
  by_contra! h
  have single {u w : I → Y} (s : Frame C u w) {i j k : I}
      (n : j ≠ i) (e : u i = u j) (v : l ≠ i) (t : l ≠ j) (m : k ≠ i) (d : k ≠ j) :
      u k = u l := by
    rcases s.two i k l with z|z|z
    · exact (d (s.unique m n z e)).elim
    · exact (t (s.unique v n z e)).elim
    exact z
  have xe := single p n e h.1 h.2.1 v m
  have ye := single q m f h.2.1 h.2.2 n.symm v.symm
  have ze := single r v g h.1 h.2.2 n m.symm
  have t : x i + x i = x k + x k := by
    have u := sum i
    have w := sum j
    have o := sum k
    rw [e,ye,g] at u
    rw [f,ze] at w
    rw [xe] at o
    rw [e,xe]
    linear_combination (norm := abel) u + w - o - sum l
  rw [twice,twice,neg_inj] at t
  exact m (p.unique v n t e)

theorem Frame.cycle (p : Frame C x a) (q : Frame C y b) (r : Frame C z c)
    (sum : ∀ l, x l + y l + z l = 0)
    (special : a i + b i + c i = C)
    (other : ∀ l, l ≠ i → a l + b l + c l = 0)
    (n : j ≠ i) (e : x i = x j) (d : y i ≠ y j) (w : b j ≠ 0) : False := by
  obtain ⟨k,m,f⟩ := q.find j w
  have v : k ≠ i := fun t => d (t ▸ f.symm)
  have g := p.swap r sum n e d m f
  have all := p.three q r sum n m v e f g
  have zero {u w : I → Y} (s : Frame C u w) {l o t : I}
      (no : o ≠ l) (nt : t ≠ o) (nt' : t ≠ l) (eq : u l = u o)
      (cases : ∀ d, d = l ∨ d = o ∨ d = t) : w t = 0 := by
    by_contra nz
    obtain ⟨d,h,q⟩ := s.find t nz
    rcases cases d with rfl|rfl|rfl
    · exact nt (s.unique nt' no q.symm eq)
    · exact nt' (s.unique nt no.symm q.symm eq.symm)
    · exact h rfl
  have za := zero p n m v e all
  have zb := zero q m v.symm n.symm f (fun d => by specialize all d; tauto)
  have zc := zero r v m.symm n g (fun d => by specialize all d; tauto)
  apply p.separate n e (show x i ≠ x k from fun h => m (p.unique v n h e))
  have o := other j n
  have u := other k v
  rw [← p.same i j e,zc] at o
  rw [za,← q.same j k f,← r.same i k g] at u
  rw [zb] at special
  linear_combination (norm := abel) special + o - u

theorem Frame.start (p : Frame C x a) (q : Frame C y b) (r : Frame C z c)
    (sum : ∀ l, x l + y l + z l = 0) (nz : C ≠ 0)
    (special : a i + b i + c i = C)
    (other : ∀ l, l ≠ i → a l + b l + c l = 0) : a i = 0 := by
  by_contra live
  obtain ⟨j,n,e⟩ := p.find i live
  have az := p.same i j e
  have d : y i ≠ y j := by
    intro w
    have h := sum i
    rw [e,w] at h
    have t := add_left_cancel (h.trans (sum j).symm)
    apply nz
    rw [← special,az,q.same _ _ w,r.same _ _ t,other j n]
  have v : z i ≠ z j := by
    intro w
    have h := sum i
    rw [e,w] at h
    exact d (add_left_cancel (add_right_cancel (h.trans (sum j).symm)))
  by_cases u : b j ≠ 0
  · exact p.cycle q r sum special other n e d u
  have t : c j ≠ 0 := by
    intro t
    have h := other j n
    rw [not_ne_iff.mp u,t,add_zero,add_zero] at h
    exact live (az.trans h)
  exact p.cycle r q (fun l => by rw [add_right_comm,sum])
    (by rw [add_right_comm,special]) (fun l m => by rw [add_right_comm,other l m]) n e v t

theorem Frame.line (p : Frame C x a) (q : Frame C y b) (r : Frame C z c)
    (sum : ∀ l, x l + y l + z l = 0) (nz : C ≠ 0)
    (special : a i + b i + c i = C)
    (other : ∀ l, l ≠ i → a l + b l + c l = 0) : False := by
  have u := p.start q r sum nz special other
  have v := q.start p r (fun l => by rw [add_comm (y l),sum]) nz
    (i := i) (by rw [add_comm (b i),special])
    (fun l m => by rw [add_comm (b l),other l m])
  have w := r.start q p (fun l => by rw [add_comm,← add_assoc,add_right_comm,sum])
    nz (i := i) (by rw [add_comm,← add_assoc,add_right_comm,special])
    (fun l m => by rw [add_comm,← add_assoc,add_right_comm,other l m])
  rw [u,v,w,zero_add,zero_add] at special
  exact nz special.symm

end Mettapedia.Combinatorics.WitnessRigidity.Chord
