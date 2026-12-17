import Mettapedia.Combinatorics.WitnessRigidity.LeastSigned

/-!
# Indispensable top exchanges below three halves

A pair at five quarters switches the chosen diagonal on one
quadrant of pivot assignments. Its two coefficient vectors differ
at a single double exchange.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {A : Finset ι} {j l : ι}

open Spin

variable {s : ι}

def squareLine (f : Finset ι → F) (i j : ι) (x : Finset ι) :=
  line f i (x.erase j) + line f i (insert j x)

theorem square_sum (f : Finset ι → F) (i j : ι) :
    ∑ x, squareLine f i j x = 4 * weight f := by
  have eq : (univ : Finset (Finset ι)) = (insert j (univ.erase j)).powerset := by simp
  rw [show 4 * weight f = 2 * (2 * weight f) by omega,← line_sum f i,
    eq,sum_powerset_insert (notMem_erase j _),sum_powerset_insert (notMem_erase j _),
    ← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro x hx
  have n := notMem_mono (mem_powerset.mp hx) (notMem_erase j _)
  simp only [squareLine,erase_eq_of_notMem n,erase_insert n,insert_idem]
  omega

def tiltedBit (i l s : ι) (x : Finset ι) : F := bit F i x + bit F l x + bit F s x - 1

def diagonal (A : Finset ι) (i j l s : ι) (x : Finset ι) :=
  monomial F A x * (tiltedBit i l s x * tiltedBit j l s x)

omit [Fintype ι] in
theorem diagonal_line (ni : i ∉ A) (nj : j ∉ A) (n : j ≠ i)
    (li : l ≠ i) (lj : l ≠ j) (si : s ≠ i) (sj : s ≠ j)
    (x : Finset ι) :
    let T := insert l (insert s A)
    let h := diagonal A i j l s
    squareLine (h + monomial F T) i j x =
        present (monomial F A x) + present (monomial F T x) ∧
    squareLine (h - monomial F T) i j x =
        present (monomial F A x) + present (monomial F T x) := by
  dsimp only
  by_cases a : A ⊆ x <;> by_cases b : l ∈ x <;> by_cases c : s ∈ x <;>
    simp [squareLine,line,diagonal,monomial,tiltedBit,bit,insert_subset_iff,erase_sub ni,
      erase_sub nj,insert_sub ni,insert_sub nj,n,n.symm,li,lj,si,sj,a,b,c]
  decide

theorem diagonal_cost (A : Finset ι) (i j l s : ι) :
    Cost (diagonal A i j l s) (A.card+2) := by
  have t (u : ι) : Cost (tiltedBit u l s) 1 :=
    ((((LinearForm.bit F u).cost.add (LinearForm.bit F l).cost).add
      (LinearForm.bit F s).cost).sub (LinearForm.const 1).cost)
  exact (monomial_cost F A).mul ((t i).mul (t j))

omit [Fintype ι] in
theorem diagonal_lead (ni : i ∉ A) (nj : j ∉ A) (n : j ≠ i)
    (e : D = insert i (insert j A)) (ld : l ∉ D) (sd : s ∉ D) :
    coefficient (diagonal A i j l s) D = 1 := by
  have sub : A ⊆ D := e.symm ▸ ((subset_insert j A).trans (subset_insert i _))
  have sz : D.card = A.card + 2 := by
    rw [e,card_insert_of_notMem (by simp [n.symm,ni]),card_insert_of_notMem nj]
  unfold coefficient
  rw [sum_eq_single_of_mem A (mem_powerset.mpr sub)]
  · have u : diagonal A i j l s A = 1 := by
      simp [diagonal,monomial,tiltedBit,bit,ni,nj,notMem_mono sub ld,notMem_mono sub sd]
    rw [u,mul_one,sz,pow_add,show (-1:F)^2 = 1 by decide,mul_one,← mul_pow]
    simp
  intro x hx ne
  have xd := mem_powerset.mp hx
  have lx := notMem_mono xd ld
  have sx := notMem_mono xd sd
  by_cases a : A ⊆ x
  · have b : i ∈ x ∨ j ∈ x := by
      by_contra! h
      apply ne
      refine Subset.antisymm (fun k hk => ?_) a
      have m := xd hk
      rw [e,mem_insert,mem_insert] at m
      rcases m with rfl|rfl|m <;> tauto
    rcases b with b|b <;> simp [diagonal,tiltedBit,bit,lx,sx,b]
  simp [diagonal,monomial,a]

theorem diagonal_pair (h : T ∈ grid D 2 2) (floor : 5 * 2^Dᶜ.card ≤ 4 * n) : Separates D T n := by
  obtain ⟨de,te⟩ := grid_mem.mp h
  obtain ⟨i,j,n,e⟩ := card_eq_two.mp de
  obtain ⟨l,s,_,u⟩ := card_eq_two.mp te
  let A := D ∩ T
  have ed : D = insert i (insert j A) := by
    rw [← show {i,j} ∪ A = insert i (insert j A) by simp,← e]
    ext x; simp [A]; tauto
  have et : T = insert l (insert s A) := by
    rw [← show {l,s} ∪ A = insert l (insert s A) by simp,← u]
    ext x; simp [A]; tauto
  obtain ⟨di,it⟩ := mem_sdiff.mp (show i ∈ D \ T by rw [e]; simp)
  obtain ⟨dj,jt⟩ := mem_sdiff.mp (show j ∈ D \ T by rw [e]; simp)
  obtain ⟨_,ld⟩ := mem_sdiff.mp (show l ∈ T \ D by rw [u]; simp)
  obtain ⟨_,sd⟩ := mem_sdiff.mp (show s ∈ T \ D by rw [u]; simp)
  have ni : i ∉ A := by simp [A,it]
  have nj : j ∉ A := by simp [A,jt]
  have sz : D.card = A.card + 2 := by
    rw [ed,card_insert_of_notMem (by simp [n,ni]),card_insert_of_notMem nj]
  have same : T.card = D.card := by have := sizes D T; omega
  have nt : T ≠ D := fun he => it (he.symm ▸ di)
  let H := diagonal A i j l s
  have eq (x) : squareLine (H + monomial F T) i j x =
        present (monomial F A x) + present (monomial F T x) ∧
      squareLine (H - monomial F T) i j x =
        present (monomial F A x) + present (monomial F T x) := by
    rw [et]
    exact diagonal_line ni nj n.symm (ne_of_mem_of_not_mem di ld).symm
      (ne_of_mem_of_not_mem dj ld).symm (ne_of_mem_of_not_mem di sd).symm
      (ne_of_mem_of_not_mem dj sd).symm x
  have w := sum_congr (s₁ := univ) rfl (fun x _ => (eq x).1)
  have z := sum_congr (s₁ := univ) rfl (fun x _ => (eq x).2)
  have sa : Aᶜ.card = Dᶜ.card + 2 := by
    have := card_le_univ D
    rw [card_compl,card_compl]
    omega
  have tc : Tᶜ.card = Dᶜ.card := by rw [card_compl,card_compl,same]
  simp only [square_sum,sum_add_distrib,present_sum,monomial_weight,tc,sa,pow_add] at w z
  have lead : coefficient H D = 1 := diagonal_lead ni nj n.symm ed ld sd
  have c : Cost H D.card := by rw [sz]; exact diagonal_cost A i j l s
  have t := (monomial_cost F T).mono same.le
  have p : coefficient (H + monomial F T) D = 1 := by
    simp [coefficient_add,lead,coefficient_monomial,nt]
  have q : coefficient (H - monomial F T) D = 1 := by
    simp [coefficient_sub,lead,coefficient_monomial,nt]
  refine ⟨H + monomial F T,H - monomial F T,
    ⟨(c.add t).degree,p,by omega⟩,
    ⟨(c.sub t).degree,q,by omega⟩,?_,
    fun S ne => by simp [coefficient_add,coefficient_sub,coefficient_monomial,ne]⟩
  have atT : H T = 1 := by
    have a : A ⊆ T := inter_subset_right
    have lT : l ∈ T := by rw [et]; simp
    have sT : s ∈ T := by rw [et]; simp
    simp [H,diagonal,monomial,tiltedBit,bit,a,it,jt,lT,sT]
  intro eq
  have m : T ∈ models (H + monomial F T) :=
    mem_filter.mpr ⟨mem_univ _,by simp [atT,monomial]; decide⟩
  rw [eq] at m
  exact (mem_filter.mp m).2 (by simp [atT,monomial])

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
