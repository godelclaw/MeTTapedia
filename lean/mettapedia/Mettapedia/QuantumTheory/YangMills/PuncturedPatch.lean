import Mettapedia.QuantumTheory.YangMills.PuncturedFill
import Mettapedia.Combinatorics.PolymerGas.CoverBox

/-!
# Local exterior charts and paths on rectangular tori

Use one lift around the hole if the test patch meets its cube and one
ordinary lift around the test point otherwise. Every exterior edge of
the test patch lifts as an edge, including across a periodic seam.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box mem_box)

variable {n : Axis → ℕ} {R r m : ℕ} {o x y : Box n} {a b : Site}

def shift (x : Box n) (a : Site) : Box n := fun i => x i + a i

theorem shift_step (x : Box n) (a : Site) (i : Axis) :
    shift x (a + basis i) = shift x a + unit n i := by
  funext j
  by_cases h : j = i <;> simp [shift,basis,unit,h,add_assoc]

def rim (R : ℕ) (o : Box n) (r : ℕ) (x : Box n) : Set (Box n) :=
  {y | y ∈ box r x ∧ y ∉ box R o}

def top (m : ℕ) : Site := fun _ => m

def block (m : ℕ) : Set Site := Set.Icc (-(top m)) (top m)

theorem mem_block : a ∈ block m ↔ ∀ i, |a i| ≤ (m : ℤ) := by
  simp [block,top,Pi.le_def,abs_le,forall_and]

theorem width (m : ℕ) : Width m (-(top m)) (top m) := by
  intro i
  simp [top]; omega

theorem block_mono (h : r ≤ m) : block r ⊆ block m := by
  intro x hx
  exact mem_block.mpr fun i => (mem_block.mp hx i).trans (by exact_mod_cast h)

theorem box_eq : y ∈ box m x ↔ ∃ z ∈ block m, shift x z = y := by
  simp only [mem_box,mem_block,funext_iff,shift]
  exact ⟨fun ⟨z,h,h'⟩ => ⟨z,h,fun i => (h' i).symm⟩,
    fun ⟨z,h,h'⟩ => ⟨z,h,fun i => (h' i).symm⟩⟩

theorem shift_inj (hn : ∀ i, 2*m < n i) (x : Box n) :
    Set.InjOn (shift x) (block m) := by
  intro z hz y hy he
  funext i
  have hh : (z i : ZMod (n i)) = y i := add_left_cancel (congrFun he i)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hh
  have hu := abs_le.mp (mem_block.mp hz i)
  have hv := abs_le.mp (mem_block.mp hy i)
  have := hn i
  have he' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by omega)
  omega

theorem shift_edge (hn : ∀ i, 2*m+1 < n i) (x : Box n)
    (ha : a ∈ block m) (hb : b ∈ block m) (i : Axis)
    (he : shift x a + unit n i = shift x b) : a + basis i = b := by
  funext j
  rw [← shift_step] at he
  have hh : ((a + basis i) j : ZMod (n j)) = b j := add_left_cancel (congrFun he j)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hh
  have hu := abs_le.mp (mem_block.mp ha j)
  have hv := abs_le.mp (mem_block.mp hb j)
  have := hn j
  rw [add_at] at hh ⊢
  have he' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by split <;> omega)
  omega

def radius (R r : ℕ) := R + 2*r + 1
def reach (R r : ℕ) := 2*R + 3*r + 1

/-- A lift containing the whole requested patch and lying in the
specified enlargement. -/
structure Patch (R : ℕ) (o : Box n) (r : ℕ) (x : Box n) where
  center : Box n
  side : ℕ
  zone : Set Site
  shape : zone = block side ∨
    (R < side ∧ zone = outside (-(top side)) (top side) R)
  small : side ≤ radius R r
  covers : rim R o r x ⊆ shift center '' zone
  inside : Set.MapsTo (shift center) zone (rim R o (reach R r) x)

private theorem punch (hm : R ≤ m) (hn : ∀ i, 2*m < n i) (o : Box n)
    (ha : a ∈ block m) :
    a ∈ outside (-(top m)) (top m) R ↔ shift o a ∉ box R o := by
  have hv : shift o a ∈ box R o ↔ a ∈ block R := by
    refine ⟨?_,fun h => box_eq.mpr ⟨a,h,rfl⟩⟩
    intro h
    obtain ⟨b,hb,he⟩ := box_eq.mp h
    rwa [← shift_inj hn o (block_mono hm hb) ha he]
  rw [not_congr hv]
  change (a ∈ block m ∧ ∃ i, _ ) ↔ _
  rw [and_iff_right ha,mem_block]
  simp only [abs_le,not_forall,not_and_or,not_le,or_comm]

theorem patch_exists (hn : ∀ i, 2*(radius R r) < n i) (o x : Box n) :
    Nonempty (Patch R o r x) := by
  by_cases hx : x ∈ box (R+r) o
  · have hm : R < radius R r := by unfold radius; omega
    refine ⟨⟨o,_,outside (-(top (radius R r))) (top (radius R r)) R,
      Or.inr ⟨hm,rfl⟩,le_rfl,?_,?_⟩⟩
    · intro y hy
      have hh := CoverBox.add hx hy.1
      obtain ⟨z,hz,he⟩ := box_eq.mp
        (CoverBox.mono (show R + r + r ≤ radius R r by unfold radius; omega) o hh)
      exact ⟨z, (punch hm.le hn o hz).mpr (he ▸ hy.2), he⟩
    · intro z hz
      have hu : shift o z ∈ box (radius R r) o := box_eq.mpr ⟨z,hz.1,rfl⟩
      exact ⟨by rw [show reach R r = R+r+radius R r by unfold reach radius; omega]
                exact CoverBox.add (CoverBox.symm hx) hu,
        (punch hm.le hn o hz.1).mp hz⟩
  · refine ⟨⟨x,r,block r,Or.inl rfl,by unfold radius; omega,?_,?_⟩⟩
    · intro y hy
      exact box_eq.mp hy.1
    · intro z hz
      have hy : shift x z ∈ box r x := box_eq.mpr ⟨z,hz,rfl⟩
      exact ⟨CoverBox.mono (by unfold reach; omega) x hy,
        fun h => hx (CoverBox.add h (CoverBox.symm hy))⟩

namespace Patch

variable (P : Patch R o r x)

theorem subset : P.zone ⊆ block P.side := by
  rcases P.shape with h|⟨_,h⟩
  · rw [h]
  · rw [h]
    exact fun _ hz => hz.1

theorem surrounds (h : R < m) : Surrounds (-(top m)) (top m) R := by
  constructor <;> intro i <;> simp [top,h]

theorem toward {z : Site} (hz : z ∈ P.zone) (he : z ≠ top P.side) :
    ∃ i, z + basis i ∈ P.zone := by
  rcases P.shape with h|⟨hm,h⟩
  · rw [h] at hz ⊢
    have hu : ∃ i, z i < top P.side i := by
      by_contra! hh
      exact he (le_antisymm hz.2 hh)
    obtain ⟨i,hi⟩ := hu
    refine ⟨i, hz.1.trans (le_step _ _),?_⟩
    intro j
    change (z + basis i) j ≤ top P.side j
    rw [add_at]; split
    · subst j; omega
    · rw [add_zero]; exact hz.2 j
  · rw [h] at hz ⊢
    exact upward (surrounds hm) hz he

variable {G : Type*} [Group G] {d : G → G → ℝ} {ε : ℝ}

theorem anchor (hd : Invariant d) (he : 0 ≤ ε) (f : Box n → G)
    (h : ∀ u i, u ∈ rim R o (reach R r) x → u + unit n i ∈ rim R o (reach R r) x →
      d (f u) (f (u + unit n i)) ≤ ε) (hy : y ∈ rim R o r x) :
    d (f y) (f (shift P.center (top P.side))) ≤ 8*radius R r*ε := by
  obtain ⟨z,hz,rfl⟩ := P.covers hy
  have hh (v : Site) (hv : v ∈ P.zone) :
      d (f (shift P.center v)) (f (shift P.center (top P.side))) ≤ height v (top P.side)*ε := by
    induction hn : height v (top P.side) using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hl : v = top P.side
      · subst v
        rw [hd.self]
        positivity
      obtain ⟨i,hi⟩ := P.toward hv hl
      have ha := previous i (P.subset hi).2
      rw [ha] at hn
      have hb := ih (height (v+basis i) (top P.side)) (by omega) _ hi rfl
      have hs := P.inside hi
      rw [shift_step] at hs
      have ht := h _ i (P.inside hv) hs
      rw [← shift_step] at ht
      rw [← hn,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ ε]
      exact (hd.triangle _ _ _).trans (add_le_add ht hb)
  refine (hh z hz).trans (mul_le_mul_of_nonneg_right ?_ he)
  have hw : Width P.side z (top P.side) :=
    fun i => (sub_le_sub_left ((P.subset hz).1 i) _).trans (width P.side i)
  exact (short_height hw le_rfl).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr P.small) (by norm_num))

end Patch

variable {G : Type*} [Group G] {d : G → G → ℝ} {ε : ℝ}

/-- The enlargement supplies paths of at most 16 times the lift
radius, staying entirely off the missing set. -/
theorem oscillation (hd : Invariant d) (he : 0 ≤ ε) (f : Box n → G)
    (hn : ∀ i, 2 * radius R r < n i)
    (h : ∀ u i, u ∈ rim R o (reach R r) x → u + unit n i ∈ rim R o (reach R r) x →
      d (f u) (f (u + unit n i)) ≤ ε)
    {z : Box n} (hy : y ∈ rim R o r x) (hz : z ∈ rim R o r x) :
    d (f y) (f z) ≤ 16*radius R r*ε := by
  obtain ⟨P⟩ := patch_exists hn o x
  have ht := hd.triangle (f y) (f (shift P.center (top P.side))) (f z)
  rw [hd.symm (f (shift P.center (top P.side))) (f z)] at ht
  linarith [P.anchor hd he f h hy,P.anchor hd he f h hz]

/-- Every exterior square whose vertices belong to the larger patch
is tested. Only the smaller patch is needed for the conclusion. -/
theorem align (hd : Invariant d) (he : 0 ≤ ε) (U : Field (Box n) G)
    (hn : ∀ i, 2 * radius R r + 1 < n i)
    (h : ∀ u i j, u ∈ rim R o (reach R r) x → u + unit n i ∈ rim R o (reach R r) x →
      u + unit n j ∈ rim R o (reach R r) x → u + unit n i + unit n j ∈ rim R o (reach R r) x →
      d (U (u,i) * U (u+unit n i,j)) (U (u,j) * U (u+unit n j,i)) ≤ ε) :
    ∃ g : Box n → G, ∀ u i, u ∈ rim R o r x → u + unit n i ∈ rim R o r x →
      d (g u * U (u,i)) (g (u + unit n i)) ≤ shellCost (radius R r) * ε := by
  obtain ⟨P⟩ := patch_exists (R := R) (r := r)
    (fun i => (Nat.lt_succ_self _).trans (hn i)) o x
  let V : Field Site G := fun l => U (shift P.center l.1,l.2)
  have hc : Control d V P.zone ε := by
    intro z i j hz hi hj hij
    have hu := P.inside hi
    have hv := P.inside hj
    have hw := P.inside hij
    simp only [shift_step] at hu hv hw
    simpa only [V,shift_step] using h _ i j (P.inside hz) hu hv hw
  have hg : ∃ f, Aligned d V P.zone f (shellCost P.side * ε) := by
    rcases P.shape with hs|⟨hm,hs⟩
    · rw [hs] at hc ⊢
      refine ⟨axial (-(top P.side)) V, fun z i hz hi =>
        (rectangle hd hc he (width P.side) z i hz hi).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he
    · rw [hs] at hc ⊢
      exact shell hd he (Patch.surrounds hm) (width P.side) hc
  obtain ⟨f,hf⟩ := hg
  have hm (i : Axis) : 2*P.side + 1 < n i := by
    have := P.small
    have := hn i
    omega
  let g (u : Box n) := if hu : u ∈ rim R o r x then f (P.covers hu).choose else 1
  refine ⟨g, ?_⟩
  intro u i hu hv
  obtain ⟨ha,hua⟩ := (P.covers hu).choose_spec
  obtain ⟨hb,hvb⟩ := (P.covers hv).choose_spec
  have hs := shift_edge hm P.center (P.subset ha) (P.subset hb) i (by rw [hua,hvb])
  rw [← hs] at hb
  have ht := hf _ i ha hb
  simp only [V,hua,hs] at ht
  simp only [g,dite_eq_left hu,dite_eq_left hv]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ he)
  unfold shellCost
  have := P.small
  gcongr

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
