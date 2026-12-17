import Mettapedia.Combinatorics.WitnessRigidity.TriadNormalize
import Mettapedia.Combinatorics.WitnessRigidity.TriadSelect

/-!
# Three-site compatibility gives additive lifts after three deletions
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} {E : X}
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {I : Type*} {S : I → X → Prop}

structure Pairs (q : X → Y) (E : X) (S : I → X → Prop) : Prop where
  ok : ∀ i u, S i u → q u = 0
  pair : ∀ i j, i ≠ j → ∀ u, S i u → ∀ v, S j v → Can q E (u+v)

structure Family (q : X → Y) (E : X) (S : I → X → Prop) : Prop extends Pairs q E S where
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ u, S i u → ∀ v, S j v → ∀ w, S k w →
    Can q E (u+v+w)

def Star (d : Reader q E V) (S : I → X → Prop) :=
  ∃ (i j k : I) (x y z : X), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    S i x ∧ S j y ∧ S k z ∧ Free (d.axis x) (d.axis y) (d.axis z) ∧
    ∀ a b c, c = i ∨ c = j ∨ c = k → a ≠ b → a ≠ c → b ≠ c →
      ∀ u, S a u → ∀ v, S b v → ∀ w, S c w → Can q E (u+v+w)

theorem Family.star (d : Reader q E V) (r : Family q E S) (p : Tall d.axis S) :
    Star d S := by
  obtain ⟨i,j,k,x,y,z,ij,ik,jk,hx,hy,hz,f⟩ := p
  exact ⟨i,j,k,x,y,z,ij,ik,jk,hx,hy,hz,f,fun a b c _ => r.triple a b c⟩

theorem flatten (d : Reader q E V) (r : Pairs q E S) (p : Star d S) :
    ∃ (C : Finset I) (c : F) (a : I → X → F), #C ≤ 3 ∧ q (-(c • E)) = 0 ∧
      (∀ i ∉ C, ∀ u, S i u → move q (c • E) (u+a i u • E) = 0) ∧
      ∀ i ∉ C, ∀ j ∉ C, i ≠ j → ∀ u, S i u → ∀ v, S j v →
        move q (c • E) (u+a i u • E+(v+a j v • E)) = 0 := by
  classical
  obtain ⟨i,j,k,x,y,z,ij,ik,jk,hx,hy,hz,f,t⟩ := p
  obtain ⟨c,e,g⟩ := d.anchors f (r.ok i _ hx) (r.ok j _ hy) (r.ok k _ hz)
    (r.pair i j ij _ hx _ hy) (r.pair i k ik _ hx _ hz) (r.pair j k jk _ hy _ hz)
    (t i j k (by simp) ij ik jk _ hx _ hy _ hz)
  let C : Finset I := {i,j,k}
  let A : Set X := {x+c • E,y+c • E,z+c • E}
  have outside {s : I} (h : s ∉ C) : s ≠ i ∧ s ≠ j ∧ s ≠ k := by simpa [C] using h
  have shifts (s : I) (u : X) : ∃ t : F, s ∉ C → S s u →
      Near (move q (c • E)) A (u+t • E) := by
    by_cases b : s ∉ C ∧ S s u
    swap
    · exact ⟨0,fun h v => False.elim (b ⟨h,v⟩)⟩
    obtain ⟨a,l,m⟩ := outside b.1
    obtain ⟨v,h⟩ := g.single (r.ok s _ b.2) (r.pair s i a _ b.2 _ hx)
      (r.pair s j l _ b.2 _ hy) (r.pair s k m _ b.2 _ hz)
      (t s i j (by simp) a l ij _ b.2 _ hx _ hy) (t s i k (by simp) a m ik _ b.2 _ hx _ hz)
      (t s j k (by simp) l m jk _ b.2 _ hy _ hz)
    exact ⟨v,fun _ _ => h⟩
  choose a ha using shifts
  refine ⟨C,c,a,by simp [C,ij,ik,jk],e,fun s h u b => (ha s u h b).1,?_⟩
  intro s h q' b ne u l v m
  obtain ⟨si,sj,sk⟩ := outside h
  obtain ⟨ti,tj,tk⟩ := outside b
  exact g.both (ha s u h l) (ha q' v b m) (r.pair s q' ne _ l _ m)
    (t s q' i (by simp) ne si ti _ l _ m _ hx)
    (t s q' j (by simp) ne sj tj _ l _ m _ hy)
    (t s q' k (by simp) ne sk tk _ l _ m _ hz)

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
