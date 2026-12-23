import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportQuartet
import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportStretch
import Mathlib.Tactic.DeriveFintype

/-!
# Two ultrametrics attain the full loss from precommitment

On the unit square with taxicab distance, one hierarchy groups by the
first coordinate and one by the second. Ship from the even corners to
the odd corners.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


namespace Square

structure Point where
  x : Bool
  y : Bool
deriving Fintype, DecidableEq

def step (a b : Bool) : ℝ := if a = b then 0 else 1

instance : MetricSpace Point where
  dist p q := step p.x q.x + step p.y q.y
  dist_self p := by simp [step]
  dist_comm p q := by simp [step,eq_comm]
  dist_triangle p q r := by
    have h (x y z : Bool) : step x z ≤ step x y + step y z := by
      unfold step
      split_ifs <;> first | norm_num1; done | grind
    linarith [h p.x q.x r.x,h p.y q.y r.y]
  eq_of_dist_eq_zero := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    simp only [step]
    split_ifs <;> simp_all

def read (b : Bool) (x : Point) := if b then x.x else x.y

def price (k : ℝ) (b : Bool) (x y : Point) :=
  if x = y then 0 else if read b x = read b y then (1:ℝ) else 2*k-1

theorem ultra {k : ℝ} (hk : 3 ≤ 2*k) (b : Bool) : Ultra (price k b) := by
  refine ⟨fun x => by simp [price],fun x y => by simp [price,eq_comm],?_⟩
  intro x y z
  rw [le_max_iff]
  unfold price
  split_ifs <;> grind

def coin : PMF Bool := PMF.ofFintype (fun _ => 1/2) (by
  simp only [Fintype.sum_bool]
  exact ENNReal.add_halves _)

theorem coin_expect (f : Bool → ℝ) : expect coin f = (f true + f false)/2 := by
  rw [expect,tsum_fintype,Fintype.sum_bool]
  simp [coin,PMF.ofFintype_apply]
  ring

theorem dominates {k : ℝ} (hk : 3 ≤ 2*k) (b : Bool) (x y : Point) :
    dist x y ≤ price k b x y := by
  change step x.x y.x + step x.y y.y ≤ _
  rcases y with ⟨u,v⟩
  rcases x with ⟨x,y⟩
  cases b <;> by_cases hx : x = u <;> by_cases hy : y = v <;>
    simp [price,step,read,hx,hy] <;> linarith

theorem stretched (k : ℝ) (p q : Point) :
    average coin (price k) p q ≤ k * dist p q := by
  rw [average,coin_expect]
  change _ ≤ k * (step p.x q.x + step p.y q.y)
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  by_cases hx : x = u <;> by_cases hy : y = v <;>
    simp [price,step,read,hx,hy]
  linarith

def even : Point → ℝ := pair ⟨false,false⟩ ⟨true,true⟩

def odd : Point → ℝ := pair ⟨true,false⟩ ⟨false,true⟩

theorem tight {k : ℝ} (hk : 3 ≤ 2*k) :
    Law even ∧ Law odd ∧ value even odd dist = 1 ∧
    expect coin (fun b => value even odd (price k b)) = 1 ∧
    value even odd (average coin (price k)) = k := by
  refine ⟨pair_law _ _,pair_law _ _,?_,?_,?_⟩
  · rw [even,odd,value_pair]
    change min (step false true + step false false + (step true false + step true true))
      (step false false + step false true + (step true true + step true false)) / 2 = 1
    norm_num [step]
  · have hl : (1:ℝ)+1 ≤ 2*k-1+(2*k-1) := by linarith
    rw [coin_expect,even,odd,value_pair,value_pair]
    simp [price, read, min_eq_left hl,min_eq_right hl]
  rw [even,odd,value_pair]
  simp [average,coin_expect,price,read]

theorem sharp (hb : FourPointRealization) {k : ℝ} (hk : 3 ≤ 2*k) :
    ∃ ν : PMF (Tree Point), Embeds ν k ∧ value even odd dist = 1 ∧
      expect ν (fun T => value even odd T.distance) = 1 ∧
      value even odd (average ν Tree.distance) = k := by
  have hc : coin.support.Finite := Set.toFinite _
  have he (f : (Point → Point → ℝ) → ℝ) :
      expect (coin.map (price k)) f = expect coin (f ∘ price k) := expect_map hc _ _
  have hf : (coin.map (price k)).support.Finite := by
    rw [PMF.support_map]
    exact hc.image _
  obtain ⟨ν,hν,_,hg⟩ := lift_embedding hb (coin.map (price k)) k hf (by
    intro d hd
    obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hd
    exact ⟨ultra hk _,dominates hk _⟩) (by
    intro x y
    rw [he]
    exact stretched k x y)
  obtain ⟨_,_,hd,ha,hk'⟩ := tight hk
  have hh (f : (Point → Point → ℝ) → ℝ) := (hg f).trans (he f)
  refine ⟨ν,hν,hd,(hh (value even odd)).trans ha,?_⟩
  have hm : average ν Tree.distance = average coin (price k) :=
    funext fun x => funext fun y => hh (fun d => d x y)
  rwa [hm]

end Square


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
